"""The unguided 12-slot experiment. Run discovery.py 1, 2 and 3 then 'items' or 'grade'."""
from pathlib import Path
import json, sys
from collections import Counter
from itertools import combinations_with_replacement
from instrument import canon, mate, valid, assess, decode, catalogue
base = Path(__file__).resolve().parent
words = {line[0]:tuple(line.split()[1:]) for line in (base/'protocol/op.txt').read_text().splitlines() if line[1:4]=='   '}
assert len(words)==6 and all(valid(w) and w[0]=='00' for w in words.values())
assert {canon(w) for w in words.values()}=={canon(w) for w in catalogue() if all(w.count(s)==2 for s in set(w))}
def query(s):
    if not isinstance(s,str) or not 1<=len(s)<=12 or not set(s)<=set(words):
        return 'ERROR'
    return assess(('00',)*12,{i:words[x] for i,x in enumerate(s)},'E')['answers']['M']

def load(i):
    return decode((base/f'transcripts/D{i}.md').read_text())

def batches(i):
    tests=load(i)['tests']
    if not 1<=len(tests)<=4: raise ValueError('Bad batch size')
    return [[x,query(x)] for x in tests]

def items():
    used={''.join(sorted(s)) for i in range(1,4) for s,_ in batches(i)}
    forecast=[]
    for s in json.loads((base/'records/holdouts.json').read_text()):
        key=''.join(sorted(s))
        if key not in used:
            forecast.append(s)
            used.add(key)
        if len(forecast)==8: break
    assert len(forecast)==8
    return forecast

def grade():
    ts=items()
    forecasts=load(5)['predictions']
    assert len(forecasts)==8
    return [(x,y,query(x),y==query(x)) for x,y in zip(ts,forecasts)]

if __name__=="__main__":
    arg=sys.argv[1]
    print(items() if arg=="items" else grade() if arg=="grade" else batches(int(arg)))
