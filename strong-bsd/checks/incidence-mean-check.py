"""Floating checks of the fixed-prime limits in incidence-spectral-mean.md.

Run with Python 3 and NumPy. Finite truncations are diagnostics, not proofs.
"""
import numpy as np


def target(p, count):
    l, ap = 1 / p, p + 1 - count
    F = lambda x: 1-l*ap*x+l*x*x
    left, right = 0.0, 1.0
    for _ in range(55):
        x = (left+right)/2
        if l*(1+x)*(1-l*x)*F(x*x) > (1-x)*(1+l*x)*F(l*x*x):
            right = x
        else:
            left = x
    u = np.sqrt((1-x*x)*(1-l*l*x*x))
    g = (1-x)*(1-l*x)/u
    v = u/(1+l*x*x)
    return np.array([(1-l)**-2, 1.0, v*g, g*g])


def compute(p, count, r, width):
    N = int(width/r)
    l, ap = 1/p, p+1-count
    q = np.exp(-r)
    F = lambda x: 1-l*ap*x+l*x*x
    i = np.arange(N+1)
    x = q**i
    b = 1-l*l*x*x
    logden = np.r_[0.0, np.cumsum(np.log1p(-x[1:]))]
    logh = np.r_[0.0, np.cumsum(np.log1p(-l*x[:-1]))]-logden
    logA = i*(np.log(l)-r/2)+logden+np.log(b/b[0])
    logA[1:] += np.cumsum(np.log(F(x[:-1])/((1-l*l*x[:-1])*F(l*x[1:]))))

    # Remove common positive factors from the symmetric and radial kernels.
    a = i*np.log(l)-logden
    a = np.exp(a-a.max())
    w = np.correlate(a*x, a*x, mode="full")
    radial = np.correlate(a, a*x, mode="full")
    shift = (logA/2 + logh[i//2] + logh[(i+1)//2]).max()
    e2, odd2, b2, vg, g2 = 0, 0, 0, 0, 0
    for n in range(N+1):
        offsets = N + i[:n+1] - n//2
        h = np.exp(logA[n]/2-shift+logh[:n+1]+logh[n::-1])
        e = h @ w[offsets]
        if n % 2:
            odd2 += e*e
        else:
            e2 += e*e
            b2 += (h @ radial[offsets])**2
            if n:
                u = np.sqrt((1-x[n])*(1-l*l*x[n]))
                G = h*((1+l*x[n])-(1+l)*x[:n+1])/u
                g = G @ w[offsets]
                vg += e*g*u/(1+l*x[n])
                g2 += g*g
    return np.array([b2, odd2, vg, g2])/e2


if __name__ == "__main__":
    for p, count in ((3, 1), (3, 7), (5, 8), (13, 11)):
        limit = target(p, count)
        print("p", p, "point count", count, "limit", np.round(limit, 7))
        for r in (0.04, 0.01, 0.004):
            got = compute(p, count, r, 7)
            print("r", r, "computed", np.round(got, 7))
        extra = compute(p, count, r, 9)
        assert np.max(np.abs(got - extra)) < 1e-9
        assert np.max(np.abs(got - limit)) < 0.02
