"""Record committed responses and measure the pilot. Run from kit directory."""
import sys,json,hashlib
from pathlib import Path
from instrument import measure
def readout(stage):
    settings=json.loads(Path("records/assignments.json").read_text())
    saved={}
    for name,boxes in settings.items():
        path=Path(f'transcripts/{name}{stage}.md')
        result=measure({2:"base",3:"transfer"}[stage],path.read_text(),boxes[stage-2])
        saved[name]=dict(result,submission_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    path=Path(f"records/round{stage}.json")
    data=json.dumps(saved,indent=2)+"\n"
    if path.exists():
        if path.read_text()!=data: raise ValueError("Recorded submission or result changed")
    else: path.write_text(data)
    return saved
if __name__=="__main__":
    print(json.dumps(readout(int(sys.argv[1])),indent=1))
