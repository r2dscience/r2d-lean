"""Post-score follow-up. Test D's revised full-row hypothesis on every partial input."""
from discovery import *
from itertools import combinations_with_replacement as choose
def revised(s):
    a,b,c,d,e,f=[s.count(letter) for letter in "ABCDEF"]
    return "YES" if 2*(max(a,f)+max(c,d)+(b+1)//2+(e+1)//2)<=12 else "NO"

def main():
    s=load(6)['test']
    assert s=="CCCCCCC" and query(s)=="NO"
    false=[x for i in range(1,4) for x,y in batches(i)
           if ('YES' if len(x)+abs(x.count("A")-x.count("F"))<=12 else 'NO')!=y]
    assert false==["AAAACCCC"]
    correct=0
    for n in range(1,13):
        for row in choose("ABCDEF",n):
            r=''.join(row)
            assert revised(r)==query(r)
            correct+=1
    assert correct==18563
    print('Unscored revision matched the instrument on',correct,'distinct nonempty multisets.')
if __name__=='__main__':main()
