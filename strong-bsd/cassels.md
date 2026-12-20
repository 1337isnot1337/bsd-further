# Three quadratic fields above a rational curve of rank two

Consider the curve of conductor 19040

```math
E:\quad y^2=x(x-10)(x-17)
```

and write $`K=\mathbb Q(\sqrt D)`$ for each field in the table. The proposed descent arguments and the period calculation give the following comparisons. They require independent review.

| $`D`$ | $`\sqrt D L(E_D,1)/\Omega_E`$ | $`B_K/B_{\mathbb Q}`$ | Two-primary part of $`\mathrm{Ш}(E/K)`$ | Descent |
|---:|---:|---:|---|---|
| 4822161 | 1024 | 16 | $`(\mathbb Z/4)^2`$ | [Pairing on two classes](notes/cassels-full-pair.md) |
| 86367369 | 16384 | 256 | $`(\mathbb Z/2)^4\oplus(\mathbb Z/4)^2`$ | [Additional factors of order two](notes/cassels-period-field.md) |
| 15121 | 576 | 9 | Trivial | [A nonsingular four-dimensional pairing](notes/cassels-odd.md) |

Here $`E_D`$ denotes the quadratic twist and $`B_F`$ denotes the normalized leading term in rank two,

```math
 B_F=\frac{L''(E/F,1)\,\#E(F)_{\rm tors}^2}
 {2\,\Omega_F\,R_F\prod_v c_v}.
```

The period includes the field discriminant and all real components. The height is the full logarithmic $`x`$-height summed over the field. In these cases the original bad primes split, the rational points generate the free lattice over the field and the torsion order stays four. The regulator is multiplied by four. With the rational finite Tamagawa product 16 this gives

```math
 \frac{B_K}{B_{\mathbb Q}}=\frac{\sqrt D L(E_D,1)}{64\Omega_E}.
```

## What is exact

The [period argument](notes/cassels-period-proof.md) starts from interval enclosures of 13,824 edge integrals. It constructs an integral character on a tree of cusps and checks Hecke identities using the error bounds on a finite set of generators. The passage from proportionality to equality uses the optimal quotient, integrality of its differential multiplier and the bound on cyclic isogenies in §4. The [integer paths](checks/cassels-period-path.cc) use that argument and the [rounded table](checks/cassels-period-table.txt). This is how the argument would certify the three central values and hence their ratios in the table.

The [two-descent](notes/cassels-full-two.md) and the [calculation over a quadratic extension](notes/cassels-tower.md) supply the arithmetic side. For $`D=15121`$ there is also a [three-descent](notes/cassels-three.md) producing two independent classes in the minus eigenspace. This accounts for a subgroup of order nine. It gives no upper bound on its own.

## What remains

The [real interval calculation](notes/cassels-full-analytic.md) gives $`|B_{\mathbb Q}-1|<10^{-49}`$. Its integrality is unknown. Every equation in the table remains unchanged if all four leading terms are scaled by the same positive number. Certifying the central twist values therefore leaves an absolute comparison with the rational regulator and the odd part of the rational Tate–Shafarevich group.

The [reproduction guide](checks/README.md#pairings-descents-and-periods) includes the integer paths, the interval computations and the local arithmetic tests. The [index](INDEX.md#higher-pairings-and-quadratic-signs) also lists the more general proposals for higher pairings, quadratic signs and averages.
