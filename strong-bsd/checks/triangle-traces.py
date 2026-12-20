"""Stream prime coefficients for the three-twist test. Needs cypari2."""
from array import array
from sys import byteorder, stderr, stdout
from cypari2 import Pari

LIMIT = 300_000_000
BLOCK = 1_000_000


def main():
    pari = Pari()
    pari.allocatemem(128_000_000, silent=True)
    pari("default(nbthreads,1)")
    curve = pari.ellinit([0, -1, 1, 220, 380])
    if curve.disc() != -767228811:
        raise ArithmeticError("unexpected model")
    traces = pari("(E,V)->apply(t->ellap(E,t),V)")
    count = 0
    for upper in range(BLOCK, LIMIT + 1, BLOCK):
        primes = pari.primes([upper - BLOCK + 1, upper])
        ap = array("i", traces(curve, primes).python())
        if len(ap) != len(primes) or ap.itemsize != 4:
            raise ArithmeticError("expected one signed 32-bit trace per prime")
        if byteorder != "little":
            ap.byteswap()
        stdout.buffer.write(ap.tobytes())
        stdout.buffer.flush()
        count += len(ap)
        if upper == BLOCK or not upper % (10 * BLOCK):
            print(f"Through {upper}, {count} primes", file=stderr, flush=True)


if __name__ == "__main__":
    main()
