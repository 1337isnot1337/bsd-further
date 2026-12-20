"""Third column selects s=L sqrt(C)/2 in the prime run, without sampled zeros."""
from upper import budget, curves, gam, math, pi
for key,v in curves.items():
    a=gam+math.log(2*pi/math.sqrt(v['N']))
    print(key,v['N'],1/math.sqrt(budget(key,v,a)))
