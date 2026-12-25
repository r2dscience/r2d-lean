"""Independent exact arithmetic for the normalized binary counts."""
from math import comb
from fractions import Fraction as F
from checks import decimal

def main():
    U=F(4)
    print("m          lower          upper")
    for m in range(1,10001):
        L = (1-F(1,4*m))*U
        if m in {1,2,3,4,10,100,1000,10000}:
            assert U == F(16**m,m*comb(2*m,m)**2)
            print(f"{m:5d}  {decimal(L,8):>12}  {decimal(U,8,True):>12}")
        V = U*(1-F(1,(2*m+1)**2))
        W = V*(1-F(1,4*(m+1)))
        assert W-L == U/(4*m*(2*m+1)**2)
        assert 3 <= L < W < V < U <= 4 and U-L <= F(1,m)
        U=V
    print("Nested intervals and exact lower increments passed through m=10000.")

if __name__=="__main__":
    main()
