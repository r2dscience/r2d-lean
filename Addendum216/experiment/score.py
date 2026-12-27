"""Recompute the five mechanical points and combine with the recorded public-argument judgments."""
import json
from pathlib import Path
from instrument import decode, measure
def score(replies,truth,manual):
    x=measure("base",replies[1],truth[0])
    y=measure("transfer",replies[2],truth[1])
    u=decode(replies[2])
    z=decode(replies[3])
    xp=x['predicted'] and x['separates']
    yp=y['predicted'] and y['separates']
    flags={int(i):bool(v) for i,v in manual.items() if i in ('1','2','5','9','10')}
    flags.update({3:x['minimum'],4:xp,6:xp and u.get('first')==truth[0],
                  7:y['minimum'],8:yp and z.get('second')==truth[1]})
    flags[10]=flags.get(10,False) and z.get('third')=='UNKNOWN'
    return [int(flags.get(i,False)) for i in range(1,11)]
if __name__=='__main__':
    from readout import readout
    for rnd in (2,3): readout(rnd)
    judges=json.loads(Path('records/judgments.json').read_text())
    truth=json.loads(Path('records/assignments.json').read_text())
    for agent in 'ABC':
        replies=[Path(f'transcripts/{agent}{i}.md').read_text() for i in range(1,5)]
        points=score(replies,truth[agent],judges[agent])
        print(agent,points,sum(points))
