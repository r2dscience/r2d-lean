"""Print the Lean certificate input from a rerun of pressure.py. No network."""
from pathlib import Path
import csv, sys
def rows(file,degree):
    a={}
    with Path(file).open(newline="") as f:
        for n,k,v in list(csv.reader(f))[1:]:
            assert (int(n),int(k)) not in a
            a[int(n),int(k)]=int(v)
    data=[[a[n,k] for k in range(degree*n+1)] for n in range(1,13)]
    assert sum(map(len,data))==len(a)
    return data
D=rows(sys.argv[1],3)
P=rows(sys.argv[2],2)
print("""import R2D.Arithmetic

/-! Inputs from the separate integer recursion, checked by exact list equality.
    Each row verifies every power from 0 through 3n before division. -/
namespace R2D.Rows
open R2D.Arithmetic
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
def density : List Poly := [""")
print(",\n".join("  "+str(row) for row in D)+"]")
for n,row in enumerate(P,1):
    print(f"""
def p{n} : Poly := {row}
theorem row{n} : transform {n} density = clearRow {n} p{n} := by decide +kernel
theorem size{n} : p{n}.length = {2*n+1} ∧ p{n}.getLast? = some {row[-1]} := by decide""")
print("\nend R2D.Rows")
