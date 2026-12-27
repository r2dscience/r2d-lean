# Pilot 01 • Administration and records

The four GPT-6 participant sessions were started without the prior conversation. Only the task, successive prompts and simulated readings were passed to them for these trials. They were instructed to use no tools. No participant reported prior exposure. Prior training exposure could not be excluded. The AI administrator knew the hidden rules and assessed the public justifications. Decoding settings were not separately controlled. These scores describe individual performances on designed tasks.

## Inspect the record

- [Guided plan and ten checks](protocol/plan.md) and [assignments](records/assignments.json). Each participant received round1 through round4 in order, with the appropriate box reply supplied in the third and fourth prompts. A, B and C name sessions. [Recorded judgments](records/judgments.json) supply the five points for public arguments. The other five use executable predictions and identifications.
- [Discovery plan](protocol/discovery.md). Session D was added after the guided scores reached the ceiling. The letters A through F in its prompt name cycles. The first three rounds used op, opnext and opnext. The fourth used opend to commit a rule before the fifth, oppredict. [Batch readings](records/discovery.json) and [forecasts](records/forecasts.csv) give the observations in order. The first eight unused multisets in [the reserved list](records/holdouts.json) were used. A collision with a previous probe led to one replacement. There were five NO and three YES outcomes. Always replying NO would score five.
- [D4](transcripts/D4.md) and [D5](transcripts/D5.md) are the committed rule and the scored forecast. [D6](transcripts/D6.md) and [D7](transcripts/D7.md) followed a disclosure that at least one forecast had failed, a new reading and a prompt to audit the rival. The follow-up did not change the score. The census evaluates the written rule once on each distinct nonempty multiset. It does not represent additional participant responses.
- The two local hash files cover the protocol and assignments or holdouts for their respective arms. They do not provide external timestamps. The planned discovery arm deliberately had no candidate rules. The later count of 426 is a mathematical result about certification, separate from the predictive task.

## Administer a fresh trial

From this folder run one command for a fresh participant. Use Python 3.10 or later.

~~~sh
python3 run.py guided
python3 run.py discovery
~~~

Keep this archive, the console and the logs private. Give the participant only the prompt between the markers, with no extra hints. Keep the same participant conversation across rounds within a trial. Paste the reply and type END on its own line. Inspect the guided public arguments in accordance with the plan. The console accepts 1 for pass and 0 for fail. Verify that a discovery commitment is substantive before disclosing forecast items. The program checks only that it is nonblank. Save each trial separately and flag prior exposure, interruptions and deviations. New console trials use random controller assignments in the guided condition. The original sessions used the assignments in records. Use fresh participants for the other condition.

The experiment is a test of reasoning in a specified finite setting. No human baseline was collected. Repeated sessions of one model do not supply evidence about the distribution across models.
