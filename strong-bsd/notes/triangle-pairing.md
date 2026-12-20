# The original Cassels–Tate pairing by additive reduction

Continue [`triangle-descent.md`](triangle-descent.md), with $`D=4897`$, $`A=E^{(D)}`$ and points $`U,V'`$ on $`A`$. The comparison in [`selmer-triangle.md`](selmer-triangle.md) §2 reads the pairing from rank-zero twist valuations. Here is a direct calculation instead. It uses the classical cochain description of the Cassels–Tate pairing, the Poincaré biextension and the cubic descent. No leading term or finiteness assertion is assumed.

**Claim.** Under the common identification $`A[2]=E[2]`$, the Kummer classes $`u,v`$ of $`U,V'`$ span a plane in $`\operatorname{Sel}_2(E)`$ with
```math
\langle u,v\rangle_{\mathrm{CT},E}=1/2 .
```
Consequently
```math
\operatorname{rank}E(\mathbb Q)=2,\qquad
                  \mathrm{Ш}(E)[2^\infty]\simeq(\mathbb Z/2)^2.          \tag{1}
```
The finite check is [`triangle-pairing.py`](../checks/triangle-pairing.py).

## 1. The change at two additive places

We use $`A`$ as the starting curve and twist by $`D`$ to obtain $`E`$. Both points lie in the identity component at every finite place. In the completed-square coordinates of the descent note, write $`w=Y/2`$. The equation is
```math
w^2=X^3-DX^2+220D^2X+1521D^3/4 .
```
It comes from the integral equation with $`w=y-D/2`$, where the constant on the right after completing the square is obtained by adding $`D^2/4`$. The model is minimal. Its discriminant is $`-ND^6`$, with valuations below twelve at every prime. The only bad fibers besides the two of type $`I_1`$ are those at $`q=59,83`$. At these two primes both points reduce to smooth points of $`w^2=X^3`$, as the table below also checks. This smooth group is additive with parameter $`t=X/w`$ and identity $`t=0`$. In particular the two points have rational local halves in the identity component, by Hensel lifting or divisibility by two of the formal kernel.

Take the rigidified extension $`G_U`$ of $`A`$ by $`\mathbb G_m`$ corresponding to $`U`$, and a rational lift $`W\in G_U(\mathbb Q)`$ of $`V'`$ integral on identity components. Denote by $`w_q(W)`$ the torus coordinate in the unique split reduction of this extension over the additive group at $`q\mid D`$. We claim the pairing bit, with $`\iota(0)=0,\ \iota(1/2)=1`$, is
```math
\iota(\langle u,v\rangle_{\mathrm{CT},E})
        =\sum_{q=59,83}\lambda_q(w_q(W)) \quad\text{in }\mathbb F_2 ,
                                                                    \tag{2}
```
where $`0,1/2`$ are read as $`0,1`$, and $`\lambda_q`$ is the quadratic residue bit.

Here are details of the local comparison, since it is the **starting** curve that has additive reduction. In the notation of [`shifted-moments.md`](shifted-moments.md) §4 choose Kummer cocycles $`x,y`$ of $`U,V'`$, and the scalar cochain $`k`$ in (9) from a half of $`U`$ and a half of $`W`$. Thus $`dk=x\cup y`$ via the Weil pairing. On the underlying four-torsion, the obstruction of a lift of $`x`$ coming from a quarter of $`U`$ changes from zero to $`\eta_D\cup x`$, where $`\eta_D`$ is the quadratic bit. For the scalar degree-three cocycle the corresponding change of trivialization is $`\eta_D\cup k`$. The original pairing of the two rational points on $`A`$ vanishes. The new pairing is therefore the sum of local invariants of $`L\cup y+\eta_D\cup k`$, where $`L`$ is the difference of the two local corrections in (10) of that note. Changes to convenient local halves are allowed by (11), a cochain identity independent of reduction type.

One can check the splitting used for $`dk=x\cup y`$ directly. Over the algebraic closure, quotienting $`G_U`$ by the lift of $`A[2]`$ in a splitting gives an extension over $`A/A[2]\simeq A`$ pulling back by doubling to $`G_U`$. Conversely a half of the extension class gives the splitting by this pullback. The pullback identification is unique since $`\operatorname{Hom}(A,\mathbb G_m)=0`$. Changing the splitting by a character of $`A[2]`$ changes the quotient by the pushout of the doubling isogeny along that character. The dual isogeny identifies this action with changing the half by the corresponding two-torsion point under the Weil pairing. The resulting off-diagonal Galois action on the split extension is therefore precisely pairing with $`x`$.

At two and infinity the twist splits. Away from $`2D`$ at finite places the starting curve has good or $`I_1`$ reduction. The identity-component argument of that note applies. More explicitly one may take halves of the points and of $`W`$ over the maximal unramified extension in the smooth connected models, since doubling is étale and surjective on the geometric special fibers. A local primitive on the twist exists by the Selmer condition. It is fixed by inertia since its coboundary is the unramified cocycle. The special fiber is geometrically connected, so this primitive can again be halved over the maximal unramified extension. The local scalar cocycle is unramified, of invariant zero.

At $`q=59,83`$, take local rational halves of the two points. Now $`x=y=0`$ locally as cochains and $`k`$ is the quadratic Kummer character of $`W-2Z_q`$, where $`Z_q`$ is any integral rational lift in $`G_U`$ of the chosen half of $`V'`$. Such a lift exists since the fiber is a multiplicative torsor over $`\mathbb Z_q`$. This difference lies in the torus and is a unit. The Hilbert invariant against the ramified character is its quadratic bit. Over the additive special fiber the extension splits uniquely. Indeed the underlying line bundle on the affine line is trivial, a rigidified trivialization has no choice of nonconstant unit, and its multiplication cocycle on the affine plane is a unit equal to one along the axes. Hence reduction of $`2Z_q`$ has square torus coordinate and we obtain (2).

## 2. The split torus coordinate

Take $`S=2U`$ and the rational section of $`G_U`$ whose divisor is $`(S-U)-(S)`$, normalized at the origin. Using the inverse extension convention just inverts the resulting coordinate, with the same quadratic bit. If $`X(R)=a_R/d_R^2`$ in lowest terms, the absolute value of the rational multiplier giving $`W`$ from the section at $`V'`$ is
```math
c=\frac{d_{V'-S}\,d_{U-S}}{d_{V'+U-S}\,d_S}
                      =\frac{82071413}{11809982637}.
```
This follows by the identity-component calculation of [`rational.md`](rational.md) (5). At each prime the section order at $`V'`$ is the intersection with $`S-U`$ minus the intersection with $`S`$, less the same two intersections at the origin. Each is the denominator order of the difference point. This argument works on the connected Néron model, including at these two additive primes. The rational multiplier is fixed up to simultaneous sign. The sum of the two bits is insensitive to the sign since $`D\equiv1\bmod4`$.

On the additive special fiber put $`a=t(U), b=t(V'), z=t(S)=2a`$. Here $`z,z-a`$ are nonzero and distinct, and $`b`$ avoids both. There is no vertical order on the identity component since the section is normalized at the origin and both horizontal supports avoid it. In the split coordinate the section is the unique regular unit off its divisor with that divisor and value one at zero. Its value at $`b`$ is
```math
F_q=\frac{(b-z+a)z}{(b-z)(z-a)} .
```
Indeed this function has a simple zero at $`z-a`$, a simple pole at $`z`$, and the quotient by any other such function is a unit on the affine line.

| $`q`$ | $`a`$ | $`b`$ | $`z`$ | $`c\bmod q`$ | $`F_q`$ | $`c F_q`$ | Bit |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 59 | 34 | 27 | 9 | 8 | 32 | 20 | 0 |
| 83 | 25 | 35 | 50 | 12 | 54 | 67 | 1 |

The sum is one. The program checks both orders of the arguments and the diagonal, using fourteen translated sections in total. The individual bits can depend on the convention for sign, while the sum is fixed.

By the descent calculation the two original point classes complement this plane. They are in the radical of the pairing. The computed nonsingularity on the plane forces the radical to be exactly that complement. This gives rank two and identifies the plane with $`\mathrm{Ш}(E)[2]`$. An element of order four in Sha would have nonzero double pairing trivially with this entire two-torsion group. That contradicts nonsingularity, proving (1).

Only vanishing on doubles is needed here. It follows immediately by bilinearity of the Cassels–Tate pairing, without any finiteness assumption. Equivalently in the cochain construction, a class lifting to the four-Selmer group admits a global four-torsion cocycle as cochain lift. Its scalar obstruction is zero. Each local difference from the coboundary of a halved primitive is a two-torsion cocycle trivial in the local curve, hence a local Kummer class. Its cup with the second Selmer class vanishes by local self-duality. A change of global scalar primitive by a two-cocycle has zero total invariant by reciprocity.

## 3. The other two twists from the same sections

The same calculation even distinguishes the forms for $`2537`$ and $`3569`$ before the two central sums are used. Retain $`A`$ as starting curve. For $`q=43`$ we have good reduction, and in $`(X,w)`$ coordinates
```math
\bar U=\overline{V'}=(42,14),\qquad
   2(6,1)=2(37,41)=\bar U.
```
Thus both classes are strictly trivial at all three primes. In twisting from $`A`$ at a pair of primes, the remaining prime contributes zero even if additive. There we may take local rational halves, and the resulting unit Kummer character pairs trivially with an unramified character.

At 43 use the good-reduction computation in [`shifted-moments.md`](shifted-moments.md) §§3 and 6. To make the calculation explicit, take $`S=3U`$ and $`H=(6,1)`$, a half of $`\bar U`$. Then $`\bar S=(27,39)`$, $`\bar S-H=(41,6)`$, and the multiplier $`c`$ for this new section reduces to 6. Take both lines with coefficient one on $`w`$. Evaluated at $`\overline{V'}`$, the tangent at $`\bar S-H`$ has value 9, and the chord through $`\bar S,\bar S-\bar U`$ has value 32. The ratio has divisor
```math
2(\bar S-H)-(\bar S)-(\bar S-\bar U)
```
and value one at the origin. It compares the section pushed by doubling in the row with the section for $`U`$. The former at $`\overline{V'}`$ differs from twice a lift of a half of $`\overline{V'}`$ by a torus square, since doubling the row squares the torus coordinate and commutes with doubling the column. Thus the local bit is the quadratic bit of $`6\cdot9/32`$, equally of $`6\cdot32/9`$, which is one.

The common translates give the following results, also checked with $`H=(37,41)`$.

| $`S`$ | Bit at 43 | Bit at 59 | Bit at 83 |
| --- | --- | --- | --- |
| $`3U`$ | 1 | 1 | 0 |
| $`4U`$ | 0 | 0 | 1 |
| $`5U`$ | 1 | 1 | 0 |

Twisting $`A`$ by $`43\cdot83`$ gives the $`2537`$-twist of $`E`$, while twisting it by $`43\cdot59`$ gives the $`3569`$-twist. Thus the forms on the strict plane are nonsingular for $`2537`$ and zero for $`3569`$. In particular the $`2537`$-twist has rank zero and two-primary group $`(\mathbb Z/2)^2`$ by the same radical argument as before. The zero pairing on the other twist by itself does not determine the group.
