"""Additional traces for the single large odd-sign twist, via PARI on one core."""
from cypari2 import Pari
from array import array
import time
p=Pari()
p.allocatemem(64000000,silent=True)
p('e=ellinit([0,0,1,-7,6])')
t=time.monotonic()
with open('extra.bin','wb') as out:
    for lo in range(10000001,112000000,500000):
        v=p(f'vector(1,i,my(v=List());forprime(q={lo},{lo+499999},listput(v,ellap(e,q)));Vecsmall(v))[1]')
        array('h',v.python()).tofile(out)
        if (lo-1)%20000000==0: print(lo,round(time.monotonic()-t,2),flush=True)
