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

## A proposed upper bound and a second rank-two curve

The [odd-prime bound](notes/three-bound.md) uses Kato's integral Euler system inequality to bound the order on each rational twist by the odd part of its central value ratio, prime by prime away from two. If this argument and the descents above hold, the full orders on the rational twists are 4, 4 and 144. Over each field the additional group beyond the rational base then has exactly the order in the ratio column. This uses the two-primary field computation and the splitting of the odd parts under the quadratic isogeny.

For $`D=15121`$ write $`A=E_D`$ and $`B=E_{-3D}`$. The [rational points on the companion](notes/cassels-companion.md) give two independent classes. The [conductor-27 calculation](notes/companion-three.md) seeks the matching upper bound on the three-Selmer dimension. Its finite check is an odd modular symbol sum of valuation four. Two powers come from a local norm calculation and one from the finite local image of every residual global class. The remaining power bounds the size of a matrix for global cohomology. If the comparison holds, $`\mathrm{Ш}(B)[3^\infty]=0`$.

The [strict three-descent](notes/cassels-lines.md), [unit calculation](notes/cassels-units.md), [explicit ideal classes](notes/cassels-incidence.md) and [order-nine decomposition](notes/cassels-nine.md) relate these two bounds to the three-primary class groups of two octic fields. The proposed groups are $`(\mathbb Z/3)^2`$ and $`\mathbb Z/3\oplus\mathbb Z/9`$. The implication from the Selmer bounds is independent of the conditional outputs of the two large class group computations. A [smaller field calculation](notes/cassels-base-three.md) gives a separate three-descent on the base.

Over $`K=\mathbb Q(\sqrt{-45363})`$ the [rank-four comparison](notes/cassels-four.md) gives two interpretations of the same six-dimensional two-Selmer space. On $`E/K`$ the rank is four. On $`A/K`$ it is zero and the proposed two-primary group is $`(\mathbb Z/4)^4`$. The odd-prime bound would give a full order of 2304 on $`A/K`$ and a relative factor of 144 for $`E`$ on passing from $`K`$ to $`K(\sqrt{15121})`$.

## What remains

The [real interval calculation](notes/cassels-full-analytic.md) gives $`|B_{\mathbb Q}-1|<10^{-49}`$. Its integrality is unknown. Every equation in the table remains unchanged if all four leading terms are scaled by the same positive number. Certifying the central twist values therefore leaves an absolute comparison with the rational regulator and the odd part of the rational Tate–Shafarevich group.

The [reproduction guide](checks/README.md#pairings-descents-and-periods) includes the integer paths, the interval computations and the local arithmetic tests. The [index](INDEX.md#higher-pairings-and-quadratic-signs) also lists the more general proposals for higher pairings, quadratic signs and averages.
