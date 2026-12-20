# Reproducing the calculations

Run the commands in this directory. The main checks use Python 3, a C++20 compiler named `g++`, FLINT with Arb, and GMP with its C++ bindings. The recorded run used GCC 16.2.1, FLINT 3.6.0 and GMP 6.3.0.

## Finite congruences

```sh
python3 verify.py
```

The [verifier](verify.py) compiles [the single-prime program](moment-check.cc) and [the two-prime program](mixed-check.cc) in a temporary directory with the undefined-behavior sanitizer. It compares the outputs with all 108 rows of [finite-tests.tsv](finite-tests.tsv) and 528 rows of [mixed-tests.tsv](mixed-tests.tsv). A discrepancy or a failing program gives a nonzero exit status.

For a single prime, the columns after the order are the relation matrix in column order, the integer translates and the residue matrix in row order. For a pair, compare the last two entries modulo the third. See the [single-prime argument](../notes/finite-tests.md) and the [mixed terms](../notes/mixed-tests.md) for the normalizations. The underlying [Manin paths](fricke-check.cc) and [rational point arithmetic](rational-check.cc) are included directly by the C++ programs.

## Quadratic characters and two-Selmer groups

```sh
(
  set -eu
  tmp=$(mktemp -d)
  trap 'rm -f "$tmp/quadratic-check" && rmdir "$tmp"' EXIT
  g++ -O2 -std=c++20 -fsanitize=undefined -fno-sanitize-recover=all \
      quadratic-check.cc -lflint -lgmpxx -lgmp -o "$tmp/quadratic-check"
  "$tmp/quadratic-check"
)
python3 -B selmer-recovery-check.py
```

[The curve computation](quadratic-check.cc) uses the same interval-certified Manin edges as the [earlier check](moment-check.cc). It computes quadratic character sums and checks the predicted parity against finite-field halves and rational point denominators. The [results table](../notes/shifted-moments.md) gives the counts by curve and number of prime factors.

[The Python check](selmer-recovery-check.py) requires Python 3.10 or later with assertions enabled. It exhausts ambient dimensions one through four for the [binary reconstruction and distance bounds](../notes/selmer-recovery.md) and tests larger examples with a fixed seed. It uses a finite linear algebra model. Constructing the governing fields and finding primes with the prescribed Frobenius elements are separate steps in the proposed arithmetic argument.

## Interval estimates

```sh
(
  set -eu
  work=$(mktemp -d)
  trap 'rm -f "$work/radii" && rmdir "$work"' EXIT
  g++ -std=c++20 -O2 -fsanitize=undefined -fno-sanitize-recover=all \
    descent-radii.cc -lflint -lgmpxx -lgmp -o "$work/radii"
  "$work/radii"
)
```

[The calculation](descent-radii.cc) prints enclosures for the periods, regulators, leading coefficients and both ratios. For 389 and 5077 it reports `both absolute errors below 10^-90`. The interpretation requires the point bases and bounds discussed in [the descent note](../notes/descent-radii.md).

## Incidence weights

Use Python 3 with assertions enabled. The four-coordinate and spectral mean tests also need NumPy. The table distinguishes exact checks from numerical diagnostics. The [complex boundary argument](../notes/incidence-boundary.md) uses the local diagonal formula as a hypothesis. Its finite certificate checks a zero of the limiting series.

| Calculation | Program | Test |
| --- | --- | --- |
| [Four](../notes/incidence-four.md) | [`incidence-four-check.py`](incidence-four-check.py) | The braid identity and both ramified examples modulo 3 |
| [Zero](../notes/incidence-zero.md) | [`incidence-zero-check.py`](incidence-zero-check.py) | The Taylor logarithm through degree 70, with integer arithmetic |
| [Diagonal](../notes/incidence-diagonal.md) | [`incidence-diagonal-check.py`](incidence-diagonal-check.py) | Two rational coefficient recurrences through degree eight |
| [Boundary](../notes/incidence-boundary.md) | [`incidence-boundary-check.py`](incidence-boundary-check.py) | The simple zero test with rational Taylor bounds |
| [Lifted form](../notes/incidence-lifted-form.md) | [`incidence-lifted-check.py`](incidence-lifted-check.py) | Laurent coefficients of the positive form |
| [Spectral mean](../notes/incidence-spectral-mean.md) | [`incidence-mean-check.py`](incidence-mean-check.py) | Floating point diagnostics at two cutoffs |
| [Rational mean](../notes/incidence-rational-mean.md) | [`incidence-rational-check.py`](incidence-rational-check.py) | The two split fibers and their divisor weights |
| [Mean poles](../notes/incidence-mean-poles.md) | [`incidence-mean-poles-check.py`](incidence-mean-poles-check.py) | Separation of the four local zeros by rational inequalities |

```sh
(
  set -eu
  for test in four zero diagonal boundary lifted mean rational mean-poles
  do
    python3 -B "incidence-$test-check.py"
  done
)
```

## Other programs

| Argument | Programs and inputs |
| --- | --- |
| [Twists, prime sums and heights](../notes/numerics.md) | Section 9 gives commands for rebuilding the CSV files from the [retained numerical inputs](../numerics/). Use a working copy of that directory since these programs overwrite their tables. The run used Python 3.14, cypari2 2.2.9, PARI 2.19.1 and mpmath 1.4.1. Regenerating the prime arrays is optional. |
| [Pfaffian valuations](../notes/leading-unit.md) | [Matching costs and finite kernel projections](determinant-check.py). These checks concern the finite algebra used in section 8. |
| [Prescribed Selmer pairings](../notes/cassels-signs.md) | [Finite models](cassels-signs-check.cc) for conjugation, alternating matrices and the [transfer argument](../notes/cassels-transfer.md). |
| [Local normalization](../notes/incidence-verification.md) | [Exact coefficient test](incidence-check.py) for an unramified family, through bidegree (6, 6). |
| [Local incidence](../notes/incidence-audit.md) | [Coefficient checks](../numerics/incidence-audit/coeff.py) and [sample values](../numerics/incidence-audit/nums.py) for comparison with [the recorded output](../numerics/incidence-audit/numbers). |
| [Moving Kummer condition](../notes/selmer-sign-trace.md) | [Finite algebra](selmer-sign-check.cc) and [critical scale](kummer-critical-check.cc). Both use Boost headers. The Gaussian test uses a rounded Gram matrix. |
| [Spectral modes](../notes/modes-audit.md) | [Polynomial identities](modes_alg.py), [spectral checks](modes_check.py) and [prime sums](p2check.py). Some scripts use NumPy. |
| [Heights](../notes/heights-lattice.md) and [finite groups](../notes/lattice-audit.md) | [Height estimate](check61.py), [smoothed prime product](check11.py), [Frobenius calculation](frobplane.py) and [group structures](lattice-check.cc). Run the first two from this directory so they can read [curves.json](../numerics/curves.json). |
| [Cross-checks](../notes/LEDGER.md) | [Prime sums](chk1.py), [heat kernel](chk2.py) and [local constants](chk3.py). The last script omits a discarded test labeled (c) in the original review. |
| Other numerical experiments | [Periods](period-check.cc), [split quartics](quartic-check.cc), [saturation](saturated-check.cc) and [the trace](trace-check.cc). The trace program uses MPFR and GMP. The [character experiments](characters/) include two programs that use GSL and one that uses GMP. |

The numerical experiments have different purposes. Integer comparisons can test identities at individual primes. Floating-point convergence tests describe the examined range. Neither decides the leading-term formula in general.
