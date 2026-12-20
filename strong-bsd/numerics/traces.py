"""From gens.txt generate temporary native-endian prime and trace arrays up to 10^7."""
from array import array
from pathlib import Path
from time import monotonic
from cypari2 import Pari
p = Pari()
p.allocatemem(64000000, silent=True)
limit = 10**7
def dump(name, code, expr):
    start = monotonic()
    with open(name, 'wb') as out:
        for lo in range(1, limit, 200000):
            v = p(f'vector(1,i,my(v=List());forprime(q={lo},{lo+199999},listput(v,{expr}));Vecsmall(v))[1]')
            array(code, v.python()).tofile(out)
    print(name, Path(name).stat().st_size, round(monotonic()-start,2), flush=True)
dump('primes.bin', 'I', 'q')
for line in Path('gens.txt').read_text().splitlines():
    n, a, k, coeff, *_ = line.split()
    p(f'e=ellinit({coeff})')
    dump(n+a+k+'.bin', 'h', 'ellap(e,q)')
