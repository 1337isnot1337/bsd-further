# The third height range and higher rational secants

> [Counterexamples in the secant review](secants-audit.md). The proposed extrapolation of the relative density to shorter radii fails. At the fifth layer, nonsplit supports can contribute on the same scale as rational tuples.

Calculations continuing [`secants.md`](secants.md). The new count concerns spans of degree-three divisors. A separate estimate works for divisors of any fixed admissible degree and keeps track of their Galois orbits. Neither estimate compares the counts with the large-ball residue.

## 1. Statement

Use the data of §§1–2 of [`secants.md`](secants.md), with $`2\le j\le l-2`$, $`m=3l`$, and line bundles $`B`$ of degree $`l`$, $`C=B^2`$, $`L=B^3`$ on each torsor $`X_\alpha`$ represented in $`\mathrm{Ш}(E)[l]`$. In particular all the models and bases agree integrally at every prime of good reduction. Put
```math
X=e^t,\qquad e_p=\lfloor t/\log p\rfloor,\qquad
 M=\prod_{p\le X,\ p\nmid N_E}p^{e_p},\qquad
 w\longrightarrow\infty,\quad w=o(t).
```
Call a primitive integer coordinate vector $`y`$ admissible if at every $`p\mid M`$ its projective reduction modulo $`p^{e_p}`$ belongs to the given embedded curve. Consider only vectors with
```math
\|y\|\le M^{1-1/j}e^w,\qquad
  \operatorname{rank} A_y=j,\qquad
  A_y(b,c)=y(bc),\quad b\in H^0(B),\quad c\in H^0(C).             \tag{1}
```
The rank condition removes the earlier ranges. Every vector in the indicated ball satisfying the congruences has rank at most $`j`$ for large $`t`$.

Each vector in (1) determines a unique divisor of degree $`j`$ spanning it. This divisor is reduced for large $`t`$. **For $`j=3`$ all three points are rational**, so only the trivial torsor occurs. For general $`j`$, count only spans of $`j`$ distinct rational points. If the free rank $`r>0`$, the number of distinct such spans detected by (1) is asymptotic to
```math
\boxed{\displaystyle
 \frac{d^j\pi^{jr/2}(jw)^{jr/2}}
 {j!\,\Gamma(1+jr/2) R_E^{j/2}
       \big((m/2)(m/2-j)^{j-1}\big)^{r/2}} .}                    \tag{2}
```
Here $`d=\#E(\mathbb Q)_{\rm tors}`$, $`H`$ is canonical logarithmic $`x`$-height and $`R_E`$ is the determinant of the height form in a free integral basis for this convention. When $`r=0`$, the rational count is eventually $`\binom d j`$. Section 5 specifies the prime input needed in the mixed cubic case. The rank and leading coefficient conjectures for $`E`$ play no role in these assertions.

## 2. Recovering the support and bounding its height

At $`p\mid M`$, $`A_y`$ is a rank-one outer product modulo $`p^{e_p}`$ with a unit entry. Row operations leave all but one row divisible by $`p^{e_p}`$. Thus minors of size $`k`$ carry $`M^{k-1}`$ after clearing fixed denominators. At $`k=j+1`$ their absolute sizes are $`O(M^{j-1/j}e^{(j+1)w})=o(M^j)`$. This gives the rank bound. At $`k=j`$ the nonzero minors divided by $`M^{j-1}`$ have size $`O(e^{jw})`$.

Let $`W`$ be the left kernel when the rank equals $`j`$. Its dimension $`l-j\ge2`$ implies that its fixed divisor $`D`$ has degree at most $`j`$ by Riemann–Roch. A base point free pencil in the moving part, over an algebraic closure, multiplies $`H^0(C)`$ onto $`H^0(L(-D))`$, by $`H^1(CB^{-1}(D))=0`$. Hence $`y`$ factors through restriction to $`D`$, giving rank at most $`\deg D`$. Thus $`\deg D=j`$ and $`W=H^0(B(-D))`$. Any other support of length $`j`$ has the same vanishing space and therefore the same fixed divisor. The construction is over $`\mathbb Q`$. A vector supported on a divisor of smaller length would have smaller rank.

The Plücker height of $`W`$ is at most $`jw+O(1)`$ by a nonzero column of the $`j`$-th compound matrix and coordinate annihilation. The map from $`\operatorname{Sym}^j X_\alpha`$ to the Grassmannian taking $`D`$ to $`H^0(B(-D))`$ is a morphism by base change. It is injective on geometric points since the moving bundle has degree at least two. Properness and quasi-finiteness imply finiteness onto its image. The Plücker bundle therefore pulls back to an ample bundle, still ample after pullback to $`X_\alpha^j`$. By comparison of ample heights each geometric support point has absolute logarithmic height $`O(w+1)`$.

Let $`K`$ be the splitting field of the support. Its degree is at most $`j!`$ and $`\log|\Delta_K|=O(w+1)`$. Indeed the finitely many affine coordinate ratios have bounded degree and height $`O(w+1)`$. Clearing their leading minimal-polynomial coefficients produces integral generators of the same height order. A bounded integral linear combination separates the embeddings, by avoiding a bounded number of proper hyperplanes in a sufficiently large fixed grid. The polynomial discriminant of this primitive element bounds the field discriminant and has the stated size. We can also take integral coordinate vectors $`u_i`$ for the distinct geometric points, with all conjugate coordinates of size $`\exp(O(w+1))`$.

At every $`p\mid M`$ the closure of $`D`$ is a relative effective Cartier divisor of degree $`j`$, finite flat on the smooth model. The saturated integral left kernel equals the sections of $`B`$ vanishing on this closure by agreement on the generic fiber and flatness. It generates $`B(-D)`$ on the model by base change and the degree bound. Lift the point in the congruence to $`P_p\in X_\alpha(\mathbb Z_p)`$ by smoothness. All the kernel sections vanish there modulo $`p^{e_p}`$, by evaluating against a section of $`C`$ that is a unit there. Thus the ideal of $`D`$ at $`P_p`$ pulls back inside $`p^{e_p}\mathbb Z_p`$.

Suppose the distinct support has size $`k<j`$. Some coordinate of $`y\wedge u_1\wedge\cdots\wedge u_k`$ is nonzero by the rank condition. At every unramified $`p\mid M`$ it vanishes at every prime above $`p`$, since the reduction of $`P_p`$ lies on the support, and a column reducing to zero also makes the wedge vanish. Its absolute norm is therefore at least
```math
\left(\prod_{p\mid M,\ p\nmid\Delta_K}p\right)^{[K:\mathbb Q]}
      = M^{[K:\mathbb Q](1-o(1))}
```
by the prime number theorem and the discriminant bound. The upper bound $`(M^{1-1/j}\exp(O(w+1)))^{[K:\mathbb Q]}`$ contradicts this. Henceforth $`D=P_1+\cdots+P_j`$ with distinct geometric points.

## 3. A lower bound over the splitting field

Use the standard absolute values on $`K`$ extending those on $`\mathbb Q`$, with weights $`n_v=[K_v:\mathbb Q_v]/[K:\mathbb Q]`$, where the denominator field in the local degree is the completion below $`v`$. Use Euclidean or Hermitian exterior norms at infinity and maximum coordinate norms at finite places. For any subset $`I`$ put
```math
\delta_{I,v}=\frac{\|\bigwedge_{i\in I}u_i\|_v}{\prod_{i\in I}\|u_i\|_v},
 \qquad d_{ik,v}=-\log\delta_{\{i,k\},v},\qquad
 r_{i,v}=\sum_{k\ne i} d_{ik,v}.
```
For a singleton the normalized volume is one. The following identities have errors bounded independently of the points, with $`O_v(1)=0`$ at every good finite place and uniformly bounded over extensions at the remaining places.
```math
-\log\delta_{I,v}=\sum_{i<k,\ i,k\in I} d_{ik,v}+O_v(1),
 \qquad
 \sum_v n_v d_{ik,v}=\tfrac12 H(P_i-P_k)+O(1).                   \tag{3}
```

Indeed alternating evaluation minors for the columns in $`I`$ vanish on every pair diagonal. After removing their product these sections have no common zero. In a local parameter at each cluster of coinciding points, dividing by the Vandermonde product and specializing gives the evaluation matrix on jets, using coefficients of power series without factorial denominators. The jets are independent since the embedding bundle has degree greater than $`|I|`$. The same argument applies to $`B,C`$ and works in all residue characteristics on the good models. Thus at a good finite place the normalized wedge equals the product of the local diagonal distances, the same for all three embeddings. At the other places the systems obtained from the full wedge and the product of pair wedges, after removing their fixed diagonals, are base point free systems of possibly different bundles. Their normalized values compare to the same product of distances after accounting for the point column norms. More explicitly the quotient of the normalized wedge by the product of normalized pair wedges is the ratio of norms of two generating systems of the same bundle, after tensoring the first system with $`|I|-2`$ copies of the evaluation coordinates at each point for $`|I|\ge2`$. The ratio is bounded above and below on the proper variety, using extension to a proper integral model and clearing a fixed power of the residue characteristic at each bad finite place. This proves the first identity. The pair wedge after removing its diagonal has bundle $`L\boxtimes L(-\Delta)`$, and $`\Delta`$ is the pullback of $`O`$ under subtraction to $`E`$. Height functoriality gives the second identity, as in §4 of [`secants.md`](secants.md).

Write $`y=\sum_i A_i u_i`$ over $`K`$. Every $`A_i\ne0`$. Set
```math
b_{i,v}=\log(|A_i|_v\|u_i\|_v),\qquad
 h_i=\sum_v n_v\log\|u_i\|_v .
```
Wedging with all columns other than $`i`$ and applying (3) gives
```math
b_{i,v}\le \log\|y\|_v+r_{i,v}+O_v(1).                        \tag{4}
```
At $`v\mid p\mid M`$ the maximum absolute value of a $`j`$-minor of $`A_y`$ equals
$`\exp(\sum_i b_{i,v}-2\sum_{i<k}d_{ik,v})`$. To see this, normalize each point column to have unit maximum norm. Its multiplication matrix is an outer product of primitive evaluation columns for $`B,C`$ times a unit. The $`j`$-minors factor into the product of the normalized coefficients and two independent evaluation minors, and (3) applies to each. Divisibility now improves the sum of (4) by $`(j-1)e_p\log p`$ at this place, since $`y`$ is primitive.

Sum over all places and use the product formula for each $`A_i`$. Choose a geometric point $`P_*`$ with $`L\simeq\mathcal O(mP_*)`$, fixed on each component. Then $`h_i=(m/2)H(P_i-P_*)+O(1)`$. We obtain
```math
j\log\|y\|-(j-1)\log M\ \ge\
 q_j(D)-O(1),\qquad
 q_j(D)=\tfrac m2\sum_i H(P_i-P_*)-\sum_{i<k}H(P_i-P_k).        \tag{5}
```
The proof of (5) works without the height cutoff for any admissible vector of rank $`j`$ with reduced support. The form is positive definite modulo torsion since, writing $`Z_i=P_i-P_*`$, it equals
$`(m/2-j)\sum_i H(Z_i)+H(\sum_i Z_i)`$.

## 4. Prime masses assigned to Galois orbits

For each $`p\mid M`$ fix a place of $`K`$ over $`p`$ and write $`d_p`$ for minus the logarithm of the projective distance there. Put $`L_p=e_p\log p`$. From §2 and the local equation of $`D`$ as a product of the $`j`$ section ideals after base change,
```math
\sum_i d_p(P_p,P_i)\ge L_p.                         \tag{6}
```
Allow infinite distance exponent for coincident points. By (3) and bounded field degree every $`d_{ik,p}=O(w+1)`$ for $`i\ne k`$. Since $`L_p\ge t/2`$, for sufficiently large $`t`$ exactly one endpoint, say $`P_a`$, has $`d_p(P_p,P_a)\ge L_p/j`$. This follows from the ultrametric inequality and (6). The endpoint is fixed by local Galois, hence belongs to $`X_\alpha(\mathbb Q_p)`$ in the local embedding. In the rest of this section $`a=a(p)`$ indexes the chosen endpoint. For $`i\ne a`$, $`d_p(P_p,P_i)=d_{ai,p}`$. The orbit of the chosen label is independent of the place over $`p`$, and changing the lift of the prescribed point does not change the selection.

For a union $`S`$ of Galois orbits let $`s=|S|`$ and
```math
M_S=\prod_{p\mid M,\ a(p)\in S}p^{e_p},\qquad
 \kappa_S=\sum_{p\mid M}
 \left(
 {\bf1}_{a\in S}\sum_{i\notin S}d_{ai,p}
 -{\bf1}_{a\notin S}\sum_{i\in S}d_{ai,p}
 \right),                                                       \tag{7}
```
where a term with zero indicator is omitted. The sums are independent of the choices of places. There is a componentwise refinement of (5),
```math
s\log\|y\|\ \ge\
 s\log M-\log M_S+\sum_{i\in S}\left(h_i-
                  \tfrac12\sum_{k\ne i}H(P_i-P_k)\right)
          +\kappa_S-O(1).                                        \tag{8}
```
In particular, in the short ball,
```math
\log M_S=\frac{s}{j}\log M+O(w+1),\qquad
 \sum_{\substack{p\mid M\\ S\text{ has a }\mathbb Q_p\text{-point}}}
                  e_p\log p\ \ge\ \frac{s}{j}\log M-O(w+1).       \tag{9}
```
Here a local point of $`S`$ means a geometric point of that union defined over $`\mathbb Q_p`$. All the bounds are uniform over the varying supports.

To prove (8), wedge $`y`$ with all columns except $`i`$ at $`p\mid M`$, taking those columns primitive locally. The normalized $`y`$ agrees with a unit multiple of the lift $`P_p`$ up to an error of norm at most $`e^{-L_p}`$. Relative to the norm of the wedge of the other columns, the lift contributes $`\exp(-\sum_{k\ne i}d_p(P_p,P_k))`$ by (3), and the error contributes at most $`e^{-L_p}`$. Thus for $`i\ne a`$,
```math
b_{i,v}\le r_{i,v}-L_p+d_{ai,v}.
```
For $`i=a`$ the lift contribution is exactly $`\exp(-r_{a,v})`$, larger than the error, so $`b_{a,v}=0`$. Summing over $`i\in S`$ improves (4) by $`sL_p-{\bf1}_{a\in S}L_p`$ plus the summand of $`\kappa_S`$. Summing over places proves (8). The total of all pair exponents over $`p\mid M`$ is $`O(w+1)`$ by (3), since the sum over all labels is Galois invariant. Consequently $`\kappa_S=O(w+1)`$. Apply (8) to $`S`$ and its complement to prove (9).

## 5. Excluding the two nonsplit cubic types

**One orbit of length three.** In the splitting field $`K`$ the group is $`C_3`$ or $`S_3`$. Let $`F=\mathbb Q`$ or the quadratic resolvent, respectively. Then $`K/F`$ is cyclic cubic. There is a good rational prime $`p\le\exp(O(w+1))`$, unramified in $`K`$, whose Frobenius acts as a three-cycle. This contradicts §4, since $`p\mid M`$ for large $`t`$.

Here is a proof of the prime assertion using ray class reciprocity. Take $`H_0=2N_E|\Delta_K|`$. The relative conductor divides $`H_0\mathcal O_F`$ by the conductor-discriminant formula, and there is no infinite ramification in the odd cyclic extension. Choose an integral ideal $`I`$ prime to $`H_0`$ with nontrivial Artin image. Such ideals exist by surjectivity of the ray class Artin map with this enlarged modulus. Write $`f=[F:\mathbb Q]\le2`$. In the Minkowski lattice of $`I^{-1}`$ the first minimum is $`\gg (NI)^{-1/f}`$, since $`\alpha I`$ is integral for $`\alpha\in I^{-1}`$. Its covolume is $`\asymp |\Delta_F|^{1/2}/NI`$. The second theorem of Minkowski gives last minimum $`\ll |\Delta_F|^{1/2}(NI)^{-1/f}`$, which also bounds the covering radius up to a fixed factor, by rounding in the sublattice spanned by independent short vectors. There is therefore
```math
\alpha\in 1+H_0 I^{-1},\qquad
 \|\alpha\|\ll H_0 |\Delta_F|^{1/2}(NI)^{-1/f}.
```
This element is nonzero by the congruence at primes above $`2`$. The integral ideal $`J=\alpha I`$ is coprime to $`H_0`$, has the same Artin image and satisfies $`NJ\ll H_0^f|\Delta_F|^{f/2}=\exp(O(w+1))`$. Some prime of $`F`$ dividing $`J`$ has nontrivial Artin image in $`K/F`$. The rational Frobenius below it therefore has a power of order three, proving the assertion.

**One rational point and one quadratic orbit.** The quadratic orbit requires a split prime mass at least $`(2/3)\log M-O(w+1)`$ by (9). Indeed a point of degree two is defined over $`\mathbb Q_p`$ exactly when the corresponding quadratic field splits there. Its primitive quadratic character $`\chi`$ has conductor $`q`$ with $`\log q=O(w+1)`$. We need only the following one-sided estimate for real nonprincipal primitive characters, uniformly along sequences with $`\log q=o(\log X)`$,
```math
\sum_{p\le X}\chi(p)\log p\le o(X).           \tag{10}
```
Together with the prime number theorem this gives split mass at most $`(1/2+o(1))X`$, since the contribution of exponents beyond one is $`O(\sqrt X\log X)`$. This contradicts the required mass. Removing a fixed set of bad primes does not affect the estimate.

For precision the standard analytic inputs for (10) are the classical zero-free region for primitive Dirichlet functions with at most one exceptional simple real zero, the explicit formula with a smooth compactly supported weight, the ordinary zero count $`N(T,\chi)\ll (T+2)\log(q(T+2))`$, and the following weak form of the classical log-free zero-density theorem of Gallagher. With $`N(\sigma,T,\chi)`$ counting nontrivial zeros of real part at least $`\sigma`$ and imaginary part of absolute value at most $`T`$, the input is
```math
N(1-u,T,\chi)\ll (qT)^{Cu},\qquad 0\le u\le u_0,\quad T\ge2,    \tag{11}
```
for some fixed $`C>0,\ 0<u_0<1/2`$, with absolute implicit constant. The aggregate log-free theorem for primitive characters implies (11) by taking the conductor and height cutoffs both at least $`\max(q,T)`$.

To see the implication, take a nonnegative smooth $`g`$ compactly supported in $`(0,\infty)`$ with Mellin transform $`\widehat g`$. Shift the Mellin integral for $`-L'/L`$ to real part $`-1/2`$, using the functional equation there. This gives
```math
\sum_n\Lambda(n)\chi(n)g(n/X)
    =-\sum_\rho X^\rho\widehat g(\rho)
       +O_g(1+X^{-1/2}\log(2q)).
```
The error includes the possible trivial zero at zero. Put $`T=\exp(\sqrt t)`$. Rapid decay and the zero count make the zeros above this height negligible after division by $`X`$, as are those up to this height with real part below $`1-u_0`$. A real exceptional zero has nonpositive contribution to the displayed weighted sum. All other zeros up to height $`T`$ have $`1-\Re\rho\ge\eta=c/\log(q(T+2))`$. By (11) and partial summation their normalized absolute contribution in the remaining strip is at most
```math
O_g\left(
   e^{-u_0(t-C\log(qT))}
    +t\int_\eta^{u_0}\exp(-u(t-C\log(qT)))\,du\right)=o(1),
```
since $`\eta t\to\infty`$. Approximate the indicator of $`(0,1]`$ by nonnegative smooth cutoffs equal to one on $`[\epsilon,1-\epsilon]`$ and supported in $`(0,1+\epsilon)`$, bounded by one. The absolute discrepancy is $`O(\epsilon X)+o(X)`$ by the ordinary prime number theorem. Letting $`\epsilon`$ tend to zero and removing prime powers gives (10). For the narrower range $`w=O(\sqrt t)`$, the log-free input can be dropped by summing the rapidly decaying Mellin weights with the ordinary zero count and the same zero-free region.

## 6. Constructing vectors for rational tuples

From now on use $`X_0=E`$ and $`P_*=O`$. Let $`P_1,\ldots,P_j`$ be distinct rational points with $`\sum_i H(P_i)\le C_0w`$, where $`C_0`$ is fixed. Choose primitive integer representatives $`u_i`$ with $`U_i=\|u_i\|`$. For $`i<k`$ let
```math
g_{ik}=\gcd\big(\text{coordinates of }u_i\wedge u_k\big)>0,\qquad
 s_{ik,p}=v_p(g_{ik}),\qquad s_p=\max_{i<k}s_{ik,p}.
```
Then $`d_{ik,p}=s_{ik,p}\log p`$ at finite places and $`d_{ik,\infty}=\log(1/\sin\theta_{ik})`$ in the real Euclidean metric. By (3),
```math
\sum_{i<k}\sum_v d_{ik,v}=\tfrac12\sum_{i<k}H(P_i-P_k)+O(1)=O(w+1).
```
Thus for large $`t`$, every good prime with $`s_p>0`$ divides $`M`$, with $`e_p>2s_p`$. Define a nonnegative error
```math
\mathcal E(D)=
 \sum_{i<k}\left(d_{ik,\infty}+\sum_{p\mid N_E}d_{ik,p}\right)
 +\sum_{p\mid M}\left(\sum_{i<k}s_{ik,p}-s_p\right)\log p.        \tag{12}
```
If $`\lambda_j(D)`$ denotes the shortest admissible primitive length of rank $`j`$ on this span, then
```math
q_j(D)-O(1)\ \le\
 j\log\lambda_j(D)-(j-1)\log M
 \ \le\ q_j(D)+2\mathcal E(D)+O(1).                              \tag{13}
```
The lower bound is (5). We prove the upper bound by assigning each $`p\mid M`$ to a single label.

When $`s_p>0`$, choose an ordered pair $`(i,k)`$ attaining $`s_p`$ and assign $`p`$ to $`i`$. Include $`p^{s_p}`$ in the factor $`G_k`$ of the second label, taking the empty product as one. For each label let $`F_i`$ be the product of the full powers $`p^{e_p}`$ assigned to it after all primes are assigned. We want the coefficients
```math
A_i=\frac{M}{F_iG_i^2}
```
to give comparable lengths $`A_i U_i`$. They are positive integers by $`e_p>2s_p`$ at the collision primes. Put
```math
B_*=\frac{(j-1)\log M+\sum_i\log U_i-2\sum_i\log G_i}{j},\qquad
 T_i=\log M+\log U_i-2\log G_i-B_* .
```
Then $`\sum T_i=\log M`$ and $`T_i=(\log M)/j+O(w+1)`$.

The prescribed powers have total logarithm $`O(t(w+1))`$. For each $`i<j`$ reserve $`\lceil t^2\rceil`$ pairs of as yet unassigned primes, one in $`[X/4,X/3]`$, the other in $`[2X/3,X]`$, all disjoint. The prime number theorem supplies these primes and all have exponent one. Initially assign the smaller in each pair to $`i`$, the larger to $`j`$. Swapping a pair increases $`\log F_i`$ by a value between $`\log 2`$ and $`\log 4`$, changing only the last label besides $`i`$. The total reserved logarithm is $`O_j(t^3)=o(\log M)`$. For $`i=1,\ldots,j-1`$ in turn, fill from the unused unreserved powers up to target $`T_i`$, stopping before an overshoot. Until the last label there is enough remaining weight because its target still has an unfilled part $`\gg\log M`$. Every remaining gap for $`i<j`$ is at most $`t`$. Give the unused powers to the last label and close the gaps by swaps to bounded error. The sum of targets gives $`\log F_i=T_i+O_j(1)`$ also for $`i=j`$.

Now $`y=\sum_i A_i u_i`$ has $`\log\|y\|\le B_*+O(1)`$. At $`p\mid M`$ assigned to $`i`$ only $`A_i`$ is a unit. All other coefficients vanish modulo $`p^{e_p}`$, except possibly the single partner $`k`$ at a collision prime, with valuation $`e_p-2s_p`$. In the latter case use an affine chart in which both $`u_i,u_k`$ have unit denominator. Their affine coordinates $`x,x'`$ agree modulo $`p^{s_p}`$, and modulo $`p^{e_p}`$ the sum is represented by $`x+\gamma(x'-x)`$ with $`v_p(\gamma)\ge e_p-2s_p`$. For every integral polynomial equation $`f`$ of the curve, the difference
```math
f(x+\gamma(x'-x))-(1-\gamma)f(x)-\gamma f(x')
```
belongs to $`\gamma(\gamma-1)p^{2s_p}\mathbb Z_p`$ by polynomial expansion. This proves the required congruences even on the full powers. The vector is primitive at all primes of $`M`$. Divide out the remaining content, which only decreases length. The rank is $`j`$ because the $`j`$ evaluation columns in each of $`B,C`$ are independent and each coefficient is nonzero. Finally $`\sum\log G_i=\sum_{p\mid M}s_p\log p`$ and $`\log U_i=(m/2)H(P_i)+O(1)`$. Substituting in $`B_*`$ and using (3) gives the upper bound in (13).

## 7. Overlapping prime divisors and the asymptotic

For $`r>0`$, in the ordered tuple range $`\sum H(P_i)\le C_0w`$ with all points distinct, for each fixed $`\epsilon>0`$,
```math
\#\{(P_i):\mathcal E(D)>\epsilon w\}=o(w^{jr/2}).           \tag{14}
```
At infinity and the finitely many bad primes this follows from the translate argument of §5 of [`secants.md`](secants.md). Indeed large $`d_{ik,v}`$ forces the difference into any prescribed neighborhood of $`O`$ by compactness and injectivity. For a fixed infinite order rational point $`P_0`$, take a neighborhood with disjoint translates by $`P_0,\ldots,JP_0`$. Translating $`P_i`$ gives $`J`$ disjoint sets in a height range enlarged to $`(C_0+1)w`$ once $`w`$ is large depending on $`J`$. Thus the exceptional count divided by $`w^{jr/2}`$ has limsup $`O(1/J)`$. Take $`J`$ arbitrarily large.

For the good primes, at a fixed prime the sum of the pair valuations minus the maximum is bounded by the sum of their pairwise minima, by comparing each other pair to a maximizing pair. Take any two distinct unordered edges $`(i,k),(b,c)`$ and set $`Z=P_i-P_k,\ Z'=P_b-P_c`$. These two differences can be completed to integral unimodular coordinates on $`E(\mathbb Q)^j`$. The two edges form a forest and adjoining one root vertex in each connected component, isolated vertices included, gives such coordinates. Each new coordinate has height $`O(w)`$, with constants independent of the tuple. Write $`s_p(Z)`$ for the largest depth of reduction to $`O`$, with value zero if the reduction is away from $`O`$. This is $`s_{ik,p}`$ by the good closed immersion and the group law. For any fixed nonzero $`Z`$ in range,
```math
\sum_{p\ \mathrm{good}}s_p(Z)\log p\ll w+1
```
by (3) applied to $`Z,O`$.

For all good prime powers $`p^a`$ outside a finite set depending on $`J`$, the $`J`$ multiples of $`P_0`$ are distinct modulo $`p^a`$. Each of their nonzero differences can reduce to $`O`$ at only finitely many powers by the preceding bound. Thus the number of possible $`Z'`$ of height $`O(w)`$ reducing to $`O`$ modulo $`p^a`$ is $`O(w^{r/2}/J)`$ uniformly outside that set, by the same disjoint translation argument. For fixed $`J`$ this holds for all sufficiently large $`w`$ with a constant independent of $`J`$. Sum this estimate with weight $`\log p`$ over the powers $`p^a`$ with $`a\le s_p(Z)`$, using the trivial bound for the finite exceptional set. The total over $`Z'`$ of
$`\sum_{p\ \mathrm{good}}\min(s_p(Z),s_p(Z'))\log p`$
is
```math
O(w^{r/2}(w+1)/J)+O_J(w^{r/2}).
```
Multiplying by $`O(w^{(j-1)r/2})`$ choices of the other coordinates, including $`Z`$, gives $`o(w^{jr/2+1})`$ after taking $`J`$ arbitrarily large. There are a bounded number of pairs of edges. Markov's inequality and the earlier bounds at the fixed places give (14).

Finally (5) confines the counted tuples to the stated height range for some fixed $`C_0`$, with $`q_j(D)\le jw+O(1)`$. By (13)–(14), for every fixed $`0<\epsilon<j`$ the distinct tuples with $`q_j(D)\le(j-\epsilon)w`$ contribute apart from $`o(w^{jr/2})`$ exceptions. In each orthonormal free direction the matrix of $`q_j`$ is
```math
(m/2-j)I_j+\mathbf1\mathbf1^{\mathsf T},
```
with determinant $`(m/2)(m/2-j)^{j-1}`$. The free lattice on the $`j`$ factors has covolume $`R_E^{j/2}`$, with $`d^j`$ torsion choices. Coincident tuples contribute $`O(w^{(j-1)r/2})`$. Count the ellipsoids in dimension $`jr`$, let $`\epsilon`$ tend to zero, and divide by $`j!`$. A span determines its support, by uniqueness applied to its detected rank-$`j`$ vector. This proves (2). In rank zero the finitely many distinct rational tuples all satisfy the upper bound in (13) with bounded error, which proves the stated eventual count.

For $`j\ge4`$ the local restrictions in (9) need not force every orbit to be a singleton. For example, when a quadratic pair accompanies two rational points the mass required for that pair is one half of the total up to $`O(w+1)`$, compatible with the upper bound used in §5. The rational contribution in (2) alone gives no upper bound for those further contributions.

## 8. Exponentially many nonsplit spans for $`j\ge5`$

Take $`r>0`$, $`5\le j\le l-2`$. On the trivial component the number of spans in (1) containing a quadratic pair and $`j-2`$ rational endpoints is at least
```math
\gg_E \exp(w/m)                       \tag{15}
```
for fixed $`m,j`$, whereas the total number of all detected spans over all components is at most $`\exp(O(w+1))`$. The latter follows from §2 by counting the bounded-degree coordinate ratios via their primitive minimal polynomials. For the lower bound use a global minimal integral Weierstrass model, with the standard basis of $`mO`$ given by $`1,x^a,x^b y_{\rm W}`$ of pole order at most $`m`$, where $`y_{\rm W}`$ is the Weierstrass ordinate, $`a\ge1,\ b\ge0`$. These monomials give an integral basis at all good primes by their distinct pole orders and Riemann–Roch on every good fiber. Any fixed change between allowed bases acts projectively by a rational matrix that can be scaled to be integral and invertible at every good prime. Indeed the two extensions of $`mO`$ differ locally by a multiple of the irreducible special fiber, and only finitely many local scalings are needed. Fixed remaining denominators and the real operator norm cost bounded factors.

### A construction with one quadratic pair

Fix $`j-2\ge2`$ distinct rational endpoints and their primitive integer columns $`u_1,\ldots,u_{j-2}`$. Let $`Q,\overline Q`$ be conjugate over an imaginary quadratic field $`K`$, with $`x(Q)`$ integral, and use the monomial column $`u_Q`$ above. Its entries are algebraic integers and include $`1`$. Write $`h_K`$ for the ideal class number, assume $`\log h_K=o(t)`$, and put
```math
S_K=\sum_{\substack{p\mid M\\p\ {\rm split\ in}\ K}} e_p\log p.
```
Suppose the following conditions hold along the cutoffs considered.

* The split and inert primes of $`K`$ each have $`\gg X/t`$ members in each of the fixed intervals $`[X/4,X/3]`$, $`[X/2,X]`$, $`[2X/3,X]`$, with uniform constants.
* The surplus $`S_K-(2/j)\log M`$ divided by $`t^6(h_K+1)`$ tends to positive infinity.

We will realize an admissible vector with all $`j`$ coefficients nonzero in this span of length at most
```math
O\left(M^{1-1/j}(1+\|u_Q\|)\right).                  \tag{16}
```
Here the constant is independent of $`K,Q`$. Only the above prime conditions and the fixed rational endpoints enter it.

For a split prime one may select either prime ideal over it. Its two ideal classes are inverses. Group split primes by their exponent $`e_p`$ and their unordered pair of inverse ideal classes. If two primes in a group are paired, orient their ideals oppositely in class and take both to the full common exponent. This produces a principal ideal of norm $`(p_1p_2)^{e_p}`$.

First reserve choices that will allow adjustment to bounded logarithmic error. Among the split primes of $`[X/2,X]`$, all of exponent one, one unordered class pair occurs at least $`cX/(t h_K)`$ times. Sort these primes. Each prime of the top quarter differs from any in the bottom quarter by $`\gg X/(t h_K)`$, simply by distinctness and integrality. Reserve $`\lceil t^4(h_K+1)\rceil`$ disjoint groups of four, with two from the bottom and two from the top, possible since $`\log h_K=o(t)`$. Each group offers the choice of the lower pair or the upper pair. Switching to the upper increases log norm by at least $`c'/(t h_K)`$ and at most $`2\log 2`$.

Pair the remaining split primes within the groups of common exponent and unordered class pair, dropping at most $`O(t h_K)`$ unpaired primes. Their lost logarithmic weight is $`O(t^2 h_K)`$. The entire reserved weight is $`O(t^5(h_K+1))`$. Start with the lower pairs from the reserves, then fill by unreserved pairs until the next would overshoot $`(2/j)\log M`$. We cannot run out of pairs by the surplus hypothesis. The gap is at most $`2t`$, and switching reserved groups closes it to bounded error. The resulting principal ideal $`J=(\xi)`$ uses one ideal over each selected prime to the full exponent $`e_p`$ and satisfies
```math
\log NJ=(2/j)\log M+O(1),\qquad
        \beta=M/\xi\in\mathcal O_K,\qquad
        |\beta|\asymp M^{1-1/j}.
```
Indeed $`J`$ divides $`(M)`$, and the norm of $`\xi`$ is its squared complex absolute value. Thus neither a choice of principal generators of individual primes nor a bound on a fundamental unit is needed.

Distribute all unselected rational prime powers among $`j-2`$ factors $`F_i`$, with $`\log F_i=(\log M)/j+O(1)`$. Their total weight is $`((j-2)/j)\log M+O(1)`$. Use the balancing argument of §6 with inert primes for the reserved pairs. All inert primes were left unselected. Set
```math
y=\operatorname{Tr}_{K/\mathbb Q}(\beta u_Q)
                  +\sum_{i=1}^{j-2}(M/F_i)u_i.                   \tag{17}
```
This integral vector satisfies (16). At any prime assigned to a rational endpoint, the trace vanishes modulo $`p^{e_p}`$, since $`\beta\in p^{e_p}(\mathcal O_K\otimes\mathbb Z_p)`$ there. The rational coefficient for this endpoint is a unit and the other rational terms vanish. At each prime selected in $`J`$, the two split coordinates of $`\beta`$ are a unit and an element divisible by $`p^{e_p}`$, respectively, in the appropriate order. The rational terms vanish, so the trace reduces to a unit times the column of a $`\mathbb Q_p`$-point. The coordinate $`1`$ ensures primitivity there. These congruences hold for all the prime powers in $`M`$, including the small ones. Remove any content away from $`M`$. Every geometric coefficient is nonzero, hence the rank is $`j`$ when $`B,C`$ are as in §1.

### Producing the varying fields

Take negative integers $`x`$ with
```math
e^{w/m}/2\le |x|\le e^{w/m}.
```
On completing the square the Weierstrass ordinate generates
$`K_x=\mathbb Q(\sqrt{F(x)})`$, with $`F`$ an integral cubic of leading coefficient $`4`$ and nonzero discriminant. For these $`x`$ and large $`t`$, $`F(x)<0`$. Thus $`Q_x,\overline Q_x`$ give one conjugate pair with
```math
|\Delta_{K_x}|\ll_E e^{3w/m},\quad
 \log h_{K_x}=O(w+1),\qquad
 \|u_{Q_x}\|\ll_E e^{w/2}.
```
The class number bound follows already by counting ideals up to the Minkowski bound. The column bound follows from $`|y_{\rm W}|\ll_E |x|^{3/2}`$ and the pole orders.

Use in addition to §5 the Landau–Page theorem in its usual form that among primitive real characters of conductor at most $`Q_0\ge3`$ at most one has a real zero above $`1-c/\log Q_0`$, for an absolute sufficiently small $`c>0`$. Take $`Q_0`$ to cover the displayed discriminant bound with $`\log Q_0=O(w+1)`$. Outside this one possible character the zero-free region in the argument for (10) holds for **all** zeros up to $`T=\exp(\sqrt t)`$, with $`\eta=c'/\log(Q_0(T+2))`$. Thus the same proof gives a two-sided $`o(X)`$ bound uniformly, including on the fixed proportional intervals. The ordinary prime number theorem gives each split and inert interval count required above and $`S_K=(1/2+o(1))\log M`$. The ramified primes have total power weight $`O(t\log Q_0)=o(X)`$. For $`j\ge5`$ the surplus condition follows since $`2/j<1/2`$.

To avoid the single possible exceptional field, fix a sufficiently large odd good prime $`p_0`$ and two residue classes of $`x`$ for which $`F(x)`$ is respectively a nonzero square and a nonsquare modulo $`p_0`$. They exist by the Hasse bound for the fixed cubic. The corresponding fields split and remain inert at $`p_0`$, respectively. At least one entire progression avoids the exceptional field, leaving $`\gg_E e^{w/m}`$ choices. Estimate (16) places (17) in the required ball for large $`t`$. Distinct $`x`$'s give distinct supports and hence distinct spans. This proves (15).

## 9. A degree-four prime race, including a fixed support in degree eight

The full powers in the congruence test permit actual changes of occurrence along subsequences for a fixed support. Take
```math
E:\ y_{\rm W}^2=x^3-25x,\qquad
 D=O+(-4,6)+(4,6i)+(4,-6i).
```
The rational point $`(-4,6)`$ has infinite order by Nagell–Lutz since its double has $`x=1681/144`$. Take $`j=4`$ and $`K=\mathbb Q(i)`$. For any $`w\to\infty,\ w=o(t)`$ and the embeddings in §1, there are arbitrarily large $`t`$ for which $`D`$ gives a span in (1) and arbitrarily large $`t`$ for which it does not.

The same assertion holds for the embedding by $`8O`$ if occurrence means that the fixed span contains an admissible vector of length at most $`M^{3/4}e^w`$ with all four coefficients nonzero. In that embedding there is no claim of uniqueness among supports of length four. A support of length at most three is impossible for such a vector, since the union of the two supports has length at most seven and imposes independent conditions.

### An oscillation estimate

For a fixed real primitive nonprincipal Dirichlet character $`\chi`$ with no real zero in $`1/2<s<1`$, put
```math
F_\chi(X)=\sum_{p\le X}\left\lfloor\frac{\log X}{\log p}\right\rfloor
                       \chi(p)\log p .
```
Then
```math
\limsup_{X\to\infty}F_\chi(X)/\sqrt X=+\infty,\qquad
 \liminf_{X\to\infty}F_\chi(X)/\sqrt X=-\infty.                   \tag{18}
```
In the application $`\chi=\chi_{-4}`$ satisfies the real-zero condition by the alternating series for the Dirichlet beta function at positive real arguments.

First, for fixed $`\chi`$, the prime number theorem in progressions gives
```math
F_\chi(X)=\psi(X,\chi)-\sqrt X+o(\sqrt X),
       \qquad \psi(X,\chi)=\sum_{n\le X}\chi(n)\Lambda(n).         \tag{19}
```
Indeed the correction at squares is minus twice the inert-prime sum up to $`\sqrt X`$, and all higher powers contribute $`O(X^{1/3}\log^2 X)`$. If $`L(s,\chi)`$ has a nonreal zero with real part greater than $`1/2`$, Landau's sign theorem applied to $`C\sqrt X\pm\psi(X,\chi)`$ proves both unbounded excursions for $`\psi(X,\chi)/\sqrt X`$. For clarity, an eventual one-sided bound would make one of these two functions eventually nonnegative. Its Mellin transform on $`[1,\infty)`$ is
```math
\frac{C}{s-1/2}\ \mp\ \frac{L'(s,\chi)}{s L(s,\chi)}
```
for $`\Re s>1`$. Its abscissa of convergence must be at least the real part of the nonreal pole. Eventual nonnegativity forces a singularity at that real abscissa, impossible by the real-zero hypothesis. Equation (19) gives (18).

In the remaining case all nontrivial zeros lie on the critical line by the functional equation. Fix a real even nonnegative smooth function $`\phi`$ supported in $`[-1,1]`$ of integral one. Write $`\widehat\phi(v)=\int\phi(x)e^{-ivx}dx`$ and $`\phi_T(v)=T\phi(Tv)`$. For fixed $`T>1`$ the explicit formula gives, as $`u\to+\infty`$,
```math
\int \phi_T(v)e^{-(u+v)/2}\psi(e^{u+v},\chi)\,dv
   =-\sum_{\rho=1/2+i\gamma}
         \frac{\widehat\phi(\gamma/T)e^{i\gamma u}}{1/2+i\gamma}
          +o_T(1).                                              \tag{20}
```
Indeed the test function $`g(x)=\int_{v\ge\log x} e^{-v/2}\phi_T(v)dv`$ is constant near zero and vanishes near infinity. Its Mellin transform is $`s^{-1}\int\phi_T(v)e^{(s-1/2)v}dv`$. The shift used in §5 applies with a possible pole of order at most two in the integrand at zero contributing $`O_T((1+u)e^{-u/2})`$ after normalization. The zero sum is absolutely convergent for fixed $`T`$ by rapid decay.

Fix $`c>1`$. For each $`T`$, at arbitrarily large $`u`$ the zero sum with its displayed minus sign in (20) is arbitrarily close to its value at $`u=-c/T`$, and likewise at $`u=c/T`$. Indeed truncate the absolutely convergent series and use simultaneous recurrence of finitely many phases by Dirichlet approximation, then bound both tails. At $`-c/T`$ pairing the positive and negative ordinates gives
```math
2\sum_{\gamma>0}\frac{\widehat\phi(\gamma/T)\sin(c\gamma/T)}{\gamma}
          +O_\chi(1)
    =\frac{\log T}{\pi}
         \int_0^\infty\widehat\phi(v)\frac{\sin(cv)}v\,dv
          +O_{\chi,\phi,c}(1)
    =\tfrac12\log T+O_{\chi,\phi,c}(1).
```
The first error, with $`\phi`$ fixed, includes central zeros and the convergent sum of reciprocal squared ordinates away from zero. For the second equality use the ordinary positive zero count
$`N_+(V)=(V/(2\pi))\log V+O_\chi(V+1)`$
and partial summation with the smooth rapidly decreasing function $`\widehat\phi(v)\sin(cv)/v`$. The last integral equals $`\pi/2`$ by Fourier inversion, integrating $`\pi\phi(x)`$ over $`0\le x\le c`$. At $`c/T`$ the leading term has the opposite sign. The kernel in (20) is nonnegative of integral one. Taking $`T`$ arbitrarily large and then recurrent $`u`$ arbitrarily late proves both excursions for the unsmoothed function, hence (18) by (19).

### Application to the fixed span

For $`K=\mathbb Q(i)`$,
```math
2 S_K-\log M=F_{\chi_{-4}}(X)+O_E(t),
```
by deleting finitely many primes. Along excursions with $`F_{\chi_{-4}}(X)>\sqrt X`$, §8 applies with $`j=4`$, a fixed field and the fixed column $`u_Q`$, because $`\sqrt X`$ exceeds all fixed powers of $`t`$. It gives an admissible vector of length $`O_E(M^{3/4})`$ with full support. Along excursions with $`F_{\chi_{-4}}(X)<-\sqrt X`$, (9) rules out the span in the short ball.

For $`8O`$ the construction (17) uses only the monomial basis, so the existence direction remains unchanged. For the exclusion, a direct norm argument suffices and also works in the larger embeddings. Wedge $`y`$ with the two rational columns and one of the conjugate columns. Some coordinate is a nonzero Gaussian integer by independence and full support. At every $`p\mid M`$ the curve lift satisfies (6), since $`y`$ annihilates $`H^0(L(-D))`$ integrally and $`L(-D)`$ is generated on the good model by its degree four in the degree-eight case. The closest endpoint is unique for large $`t`$, as in §4. At an inert prime it is rational. Outside a fixed finite set of collision primes the lift is congruent to that endpoint modulo $`p^{e_p}`$. Hence the wedge norm down to $`\mathbb Q`$ gains $`p^{2e_p}`$ at inert primes and at least $`p^{e_p}`$ at split primes, since at one of the two places the selected endpoint occurs among the wedged columns. Omitting the fixed exceptional primes costs $`O_E(t)`$ in logarithms. Consequently
```math
2\log M-S_K-O_E(t)
       \le 2\log\|y\|+O_E(1)
       \le \tfrac32\log M+2w+O_E(1).
```
This contradicts the negative excursions. The example concerns this fixed span and allows other spans to contribute at the same cutoff.

## 10. The other support in the middle degree

Let $`j\ge2`$ and embed a genus-one curve by a line bundle $`L`$ of degree $`2j`$, with the same integral hypotheses at good primes. Fix a reduced rational effective divisor $`D=\sum_{i=1}^j P_i`$ and suppose $`L\not\simeq\mathcal O(2D)`$ geometrically. Take $`y`$ primitive and admissible, in the span of $`D`$ with all coefficients nonzero. Then there is exactly one other effective degree-$`j`$ divisor $`D'`$ spanning $`y`$. It is rational, disjoint from $`D`$ and in $`|L(-D)|`$. Its logarithmic projective height in any fixed basis of that linear system satisfies
```math
\log M-\log\|y\|-O_D(1)\ \le\ h(D')\
   \le (j-1)\log\|y\|-(j-2)\log M+O_D(1).                         \tag{21}
```
In the short ball of §1 this gives $`h(D')=(\log M)/j+O_D(w+1)`$. In particular this applies to the $`8O`$ example of §9, since the sum of the four points in $`D`$ is the infinite order point $`(-4,6)`$.

Work over a splitting field, write $`y=\sum A_i u_i`$ in fixed evaluation columns, and choose compatible trivializations on the geometric points. Put $`B'=\mathcal O(D)`$, $`C'=L(-D)`$. The restriction of $`H^0(C')`$ to $`D`$ is an isomorphism since $`L(-2D)`$ has degree zero and is nontrivial. The image of $`H^0(B')`$ on $`D`$ is a hyperplane $`\sum_i c_i x_i=0`$ with every coefficient nonzero, since restriction to any $`j-1`$ points is onto. The right kernel of the pairing $`(b,c)\mapsto y(bc)`$ is thus generated by the section of $`C'`$ with values $`c_i/A_i`$. Its zero divisor $`D'`$ is disjoint from $`D`$, is rational by uniqueness of the kernel line, and spans $`y`$ because that section times $`H^0(B')`$ gives $`H^0(L(-D'))`$. Any other degree-$`j`$ support different from $`D`$ must be disjoint from it. Otherwise their union imposes independent conditions, forcing $`y`$ into the smaller span of the intersection. For disjoint supports independence of the union must fail, so Riemann–Roch forces their sum to be linearly equivalent to $`L`$. The kernel calculation then forces the same $`D'`$.

At each place of the splitting field put
```math
m_v=\max_i\log|A_i|_v,\quad
     \Delta_{i,v}=m_v-\log|A_i|_v,\quad
     \Delta_v=\max_i\Delta_{i,v}.
```
The two fixed injective coordinate maps, for $`y`$ and the kernel section, give
```math
\begin{aligned}
 \log\|y\|+h(D')&=\sum_v n_v\Delta_v+O_D(1),\\
 j\log\|y\|&=\sum_v n_v\sum_i\Delta_{i,v}+O_D(1)
 \end{aligned}
```
by primitive normalization and the product formula. At every $`p\mid M`$, the lift satisfies (6) because $`H^0(L(-D))`$ generates $`L(-D)`$ over the good model and is annihilated by $`y`$. All arguments for this assertion use only the fixed support, and $`\deg L(-D)=j\ge2`$. By §4 the closest endpoint is unique for large $`t`$. Its coefficient after local column normalization is a unit, and every other coefficient has absolute value at most $`\exp(-L_p+O_{D,v}(1))`$. The local errors are zero outside a fixed finite set and sum to $`O_D(1)`$, including the change back to the original fixed columns. Hence $`\Delta_v\ge L_p-O_{D,v}(1)`$ and $`\sum_i\Delta_{i,v}-\Delta_v\ge(j-2)L_p-O_{D,v}(1)`$. Sum the first inequality and then the second, using nonnegativity outside $`M`$. This yields (21).
