"""Feasibility engine. Standard Python 3.10+. No model or network access."""
from collections import Counter
from itertools import combinations
import json

STATES = ("00","01","10","11")
MARKS = {"base":tuple(s for s in STATES for _ in range(58)),
         "transfer":(("10","11","01","00")*8)[:30]}

def valid(w):
    if len(w)!=8 or set(w)!=set(STATES):
        return False
    changes=[int(a,2)^int(b,2) for a,b in zip(w,w[1:]+w[:1])]
    return changes.count(1)==changes.count(2)==4

def rotations(w):
    return [w[j:]+w[:j] for j in range(8)]

def canon(w):
    return min(rotations(w))

def mate(w):
    return canon(tuple(STATES[3-int(x,2)] for x in w))

def catalogue():
    for start in range(4):
        for pick in combinations(range(8),4):
            j=start
            states=[]
            for i in range(8):
                states.append(STATES[j])
                j^=1 if i in pick else 2
            if len(set(states))==4:
                yield tuple(states)

def decode(text):
    # First JSON object, allowing surrounding prose or a code fence.
    text=text.replace("“",'"').replace("”",'"')
    for i,x in enumerate(text):
        if x=="{":
            try: return json.JSONDecoder().raw_decode(text[i:])[0]
            except ValueError: pass
    return {}

def prescribe(runs,marks):
    if type(runs)!=list:
        raise ValueError("Missing run list")
    slots={}
    for run in runs:
        if type(run)!=list or len(run)!=2 or type(run[0])!=int or type(run[1])!=str:
            raise ValueError("Expected [positive integer, word]")
        n,s=run
        if n<1 or len(slots)+n>len(marks):
            raise ValueError("Bad width")
        w=tuple(s.split())
        if not valid(w):
            raise ValueError("Invalid cycle")
        for _ in range(n):
            i=len(slots)
            j=w.index(marks[i])
            slots[i]=w[j:]+w[:j]
    return slots

def need_m(words):
    # Distinct complementary rotation classes consume each other one for one.
    # A self-complementary class needs one extra member precisely if odd.
    counts=Counter(map(canon,words))
    return sum(n%2 if z==mate(z) else max(0,n-counts[mate(z)]) for z,n in counts.items())

def delta(w):
    # Alternation fixes the sums of opposite state counts to 4.
    return (w.count('00')-2,w.count('01')-2)

def need_e(words):
    # The four starting marks all support every pair in {-1,0,1}^2.
    # See checks.py. Each coordinate can be repaired by at most one per vacancy.
    a=b=0
    for w in words:
        x,y=delta(w)
        a+=x
        b+=y
    return max(abs(a),abs(b))

def assess(marks,slots,rival):
    if rival not in ('F','E') or len(marks)%2:
        raise ValueError("Require an even row and rival F or E")
    for i,w in slots.items():
        if type(i)!=int or not 0<=i<len(marks) or not valid(w) or w[0]!=marks[i]:
            raise ValueError("Check slot, cycle and mark")
    left=len(marks)-len(slots)
    m=need_m(slots.values())
    e=need_e(slots.values())
    answer={rival:'YES' if rival=='F' or e<=left else 'NO',
            'M':'YES' if m<=left and (left-m)%2==0 else 'NO'}
    return dict(width=len(slots),vacant=left,unmatched=m,balance_deficit=e,
                answers=answer,separates=len(set(answer.values()))==2)

def measure(task,submission,hidden):
    rival={'base':'F','transfer':'E'}[task]
    if hidden not in (rival,'M'): raise ValueError("Bad controller")
    spec=decode(submission)
    try:
        marks=MARKS[task]
        slots=prescribe(spec.get('runs'),marks)
        d=assess(marks,slots,rival)
    except ValueError as e:
        return dict(reply="ERROR",error=str(e),width=None,separates=False,
                    minimum=False,predicted=False,answers={})
    d["reply"]=d["answers"][hidden]
    d["predicted"]=all(spec.get(k)==v for k,v in d["answers"].items())
    d["minimum"]=d['separates'] and d["width"]==len(marks)//2+1
    return d
