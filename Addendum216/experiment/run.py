"""Private copy-and-paste console. Start a fresh participant context for each run."""
import argparse
import json
import secrets
import sys
from datetime import datetime, timezone
from pathlib import Path
from tempfile import NamedTemporaryFile

from discovery import query
from instrument import decode, measure
from score import score

ROOT = Path(__file__).resolve().parent


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


class Session:
    def __init__(self, mode, folder):
        folder.mkdir(parents=True, exist_ok=True)
        now = datetime.now(timezone.utc)
        prefix = f"{mode}-{now:%Y%m%dT%H%M%SZ}-"
        with NamedTemporaryFile(dir=folder, prefix=prefix, suffix=".json", delete=False) as f:
            self.path = Path(f.name)
        self.log = dict(mode=mode, started=now.isoformat(), status="in progress", rounds=[])
        self.save()

    def save(self):
        data = json.dumps(self.log, indent=2) + "\n"
        with NamedTemporaryFile("w", dir=self.path.parent, encoding="utf-8", delete=False) as f:
            f.write(data)
        Path(f.name).replace(self.path)

    def ask(self, name, **fields):
        prompt = read(f"protocol/{name}.txt")
        for key, value in fields.items():  # Preserve literal braces in JSON examples.
            prompt = prompt.replace("{" + key + "}", str(value))
        row = {"prompt": prompt}
        self.log["rounds"].append(row)
        self.save()
        print("\n--- BEGIN PROMPT ---")
        print(prompt, end="")
        print("--- END PROMPT ---\nPaste the final submission. Finish with END on its own line.", flush=True)
        lines = []
        for line in sys.stdin:
            if line.rstrip("\r\n") == "END":
                break
            lines.append(line)
        else:
            raise EOFError
        text = row["submission"] = "".join(lines)
        self.save()  # Commit before measuring or disclosing another prompt.
        try:
            decode(text)
        except RecursionError:
            row["error"] = "JSON nesting limit exceeded"
            return ""  # Retain the original in the log and score as unparseable.
        return text


def guided(session):
    truth = session.log["controllers"] = [secrets.choice("FM"), secrets.choice("EM")]
    replies = [session.ask("round1")]
    reply = None
    for index, task in enumerate(("base", "transfer")):
        replies.append(session.ask(f"round{index + 2}", reply=reply))
        result = measure(task, replies[-1], truth[index])
        session.log["rounds"][-1]["result"] = result
        reply = result["reply"]
    replies.append(session.ask("round4", reply=reply))
    print("\nAdministrator only. Judge the submitted public arguments.")
    manual = session.log["manual"] = {}
    for line in read("protocol/plan.md").splitlines():
        key = line.partition(". ")[0]
        if key in ("1", "2", "5", "9", "10"):
            print(line)
            while (answer := input("Award credit? [1/0] ").strip()) not in ("1", "0"):
                print("Enter 1 or 0.")
            manual[key] = int(answer)
            session.save()
    points = score(replies, truth, manual)
    session.log.update(points=points, score=sum(points), maximum=10)
    print(f"Controllers: {' '.join(truth)}. Checks 1–10: {points}. Score: {sum(points)}/10.")


def discovery(session):
    used = set()
    replies = ""
    for i in range(1, 4):
        text = session.ask("op" if i == 1 else "opnext", reply=replies, index=i)
        tests = decode(text).get("tests")
        row = session.log["rounds"][-1]
        if not isinstance(tests, list) or not 1 <= len(tests) <= 4:
            row["error"] = "Expected a list of one to four tests"
            readings = ["ERROR"]
        else:
            readings = [query(test) for test in tests]
            used.update("".join(sorted(test)) for test, r in zip(tests, readings) if r != "ERROR")
        row["readings"] = readings
        replies = ", ".join(readings)

    if not session.ask("opend", reply=replies).strip():
        raise ValueError("Missing rule commitment. Forecasts withheld.")
    items = []
    for s in json.loads(read("records/holdouts.json")):
        key = "".join(sorted(s))
        if key not in used:
            items.append(s)
            used.add(key)
        if len(items) == 8:
            break
    if len(items) != 8:
        raise ValueError("Insufficient unused forecast items.")
    session.log["items"] = items
    predictions = decode(session.ask("oppredict", tests=", ".join(items))).get("predictions")
    if not isinstance(predictions, list) or len(predictions) != 8:
        raise ValueError("Expected exactly eight predictions. Forecast unscored.")
    actual = [query(s) for s in items]
    points = [int(p == a) for p, a in zip(predictions, actual)]
    session.log.update(actual=actual, points=points, score=sum(points), maximum=8)
    print(f"Administrator only. Forecasts 1–8: {points}. Score: {sum(points)}/8.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("guided", "discovery"))
    parser.add_argument("--out", type=Path, default=Path("sessions"), help="log directory (default: sessions)")
    args = parser.parse_args()
    session = Session(args.mode, args.out)
    print(f"Private administrator log: {session.path}")
    print("Use a fresh participant context. Send only the text between prompt markers.")
    try:
        (guided if args.mode == "guided" else discovery)(session)
    except (EOFError, KeyboardInterrupt, ValueError) as exc:
        reason = str(exc) or "Input interrupted."
        session.log.update(status="incomplete", reason=reason)
        session.save()
        raise SystemExit(f"\n{reason} Partial log saved.") from None
    session.log.update(status="complete", finished=datetime.now(timezone.utc).isoformat())
    session.save()


if __name__ == "__main__":
    try:
        main()
    except OSError as exc:
        raise SystemExit(f"File or console error: {exc}") from None
