# Divisibility and orders in the relaxed torsor group

Research note. The finite identities below use Poitou–Tate duality and finiteness of the Tate–Shafarevich group. The uniform estimates also assume the extended Riemann hypothesis for number fields. The proposed comparison of volumes in §2 of [`volume.md`](volume.md) remains open.

## 1. What a finite torsion level detects

Let $`E/\mathbb Q`$ have conductor $`N`$, rational point group $`M`$, rank $`r`$, and finite Tate–Shafarevich group $`A`$. Let $`S`$ be a finite set of good primes. Put
```math
B=\prod_{p\in S}E(\mathbb F_p),\qquad I=\operatorname{im}(M\to B).
```
Write $`J=J_S\subset H^1(\mathbb Q,E)`$ for the group locally zero outside $`S`$, including at infinity, whose local characters at $`S`$ factor through reduction. With $`\vee=\operatorname{Hom}(-,\mathbb Q/\mathbb Z)`$, finite duality gives
```math
0\longrightarrow A\longrightarrow J\longrightarrow (B/I)^\vee\longrightarrow 0 .
```
For $`n\ge1`$ set $`d_n=\#M[n]`$, and let
```math
K_n(S)=\ker\left(\operatorname{Sel}_n(E)\to B/nB\right),
 \qquad \pi_n:\operatorname{Sel}_n(E)\to A[n].
```
Here the first map uses the local Kummer representatives followed by reduction. Then
```math
\boxed{\frac{\#J[n]}{\#B[n]}=\frac{\#K_n(S)}{n^r d_n}},
 \qquad
 \boxed{[A:A\cap nJ]=\#\pi_n K_n(S)}. \tag{1}
```

Indeed, Poitou–Tate with Kummer conditions and the principal polarization gives the exact segment
```math
H^1(\mathbb Q,E[n])\longrightarrow
 \bigoplus_v H^1(\mathbb Q_v,E)[n]\longrightarrow
 \operatorname{Sel}_n(E)^\vee .
```
Use modified cohomology at the real place. Inside the middle term, take the subgroup $`(B/nB)^\vee`$ supported on $`S`$. The last arrow on it is dual to the defining map of $`K_n(S)`$. Local Tate duality and the surjection $`E(\mathbb Q_p)/n\to E(\mathbb F_p)/n`$ justify this even at good $`p\mid n`$. The surjection is by smooth reduction and passage to quotients. No assertion of injectivity there is needed. By global Kummer exactness, the kernel on this subgroup is the localization of $`J[n]`$, with each fiber of size $`\#A[n]`$. Now
$`\#\operatorname{Sel}_n=n^r d_n\#A[n]`$, and $`\#(B/nB)=\#B[n]`$. This proves the first identity. The displayed short exact sequence for $`J`$ can also be recovered by taking level $`n=\exp(B)\exp(A)`$ in the segment. Multiplication by $`\exp(A)`$ on coefficients sends the Selmer classes to rational Kummer classes at level $`\exp(B)`$, preserving the local representatives modulo that level, so the only restriction on the characters is annihilation of $`I`$.

For the second identity let $`C=J/A`$, and $`i_n=\#\operatorname{im}(M\to B/nB)`$. Then
```math
\#C[n]=\#B[n]/i_n,\qquad
 \#K_n(S)=\#\pi_nK_n(S)\,n^r d_n/i_n .
```
Multiplication by $`n`$ gives $`\#(A\cap nJ)=\#A\cdot\#C[n]/\#J[n]`$, by counting the preimage of $`C[n]`$ in $`J`$. This proves (1). In particular, if $`K_n(S)=0`$ then every class in $`A`$ is an $`n`$-multiple in $`J`$, even if $`n`$ annihilates $`A`$.

## 2. Uniform range

Take $`X`$ large and
```math
S_X=\{p\le X:p\nmid N\},\qquad
 Y=X^{1/4}/(\log X)^2,\qquad D_Y=\operatorname{lcm}(1,\dots,\lfloor Y\rfloor).
```
In §§2–4 allow any $`S\subseteq S_X`$ omitting at most $`L\sqrt X`$ primes of $`S_X`$, for fixed $`L`$. There exists a fixed positive integer $`b=b(E)`$ such that for all sufficiently large $`X`$ and every **divisor** $`n`$ of $`D_Y`$,
```math
b K_n(S)=0,\qquad \#K_n(S)\ll_E1,\qquad bA\subseteq nJ_S. \tag{2}
```
In particular, for $`(n,b)=1`$ the normalized count in (1) is exactly $`1/(n^r d_n)`$. If $`S`$ retains all good primes dividing $`b`$, the actual subgroups $`K_n(S)`$ are identical to $`K_n(S_X)`$ throughout the range. The prime number theorem gives $`\log D_Y\sim Y`$.

Here and below we use the following consequence of the prime ideal theorem under Dedekind ERH. Let $`U`$ be a finite Galois set of size $`d`$ unramified outside primes dividing $`mN`$, with $`\nu(U)`$ orbits. Assume its Galois image has order $`g\le (2md)^6`$. Then
```math
\sum_{p\le X,\ p\nmid mN}\#U^{\mathrm{Frob}_p}\log p
 = \nu(U)X + O_E\big(d\sqrt X\log^2(2Xmd)\big). \tag{3}
```
For each orbit apply the usual GRH bound
$`\psi_F(X)=X+O(\sqrt X\log(2X)(\log |\Delta_F|+[F:\mathbb Q]\log(2X)))`$
to its point field $`F`$, which need not be Galois. In the common Galois splitting field of degree $`g`$, each ramification index divides $`g`$. The local different bound $`v_{\mathfrak p}(\mathfrak D)\le e_{\mathfrak p}-1+e_{\mathfrak p}v_p(e_{\mathfrak p})`$ therefore bounds the logarithm of its root discriminant by $`\log(mN)+\log g`$. By the tower formula the same bound holds for each point field. Over unramified primes the degree-one primes of $`F`$ count fixed points on this orbit. The terms of higher residue degree or higher power are $`O([F:\mathbb Q]\sqrt X\log(2X))`$ in total, by summing over $`p\le\sqrt X`$. Omitting primes over $`mN`$ from the degree-one sum costs at most $`[F:\mathbb Q]\log(mN)`$. Summing over orbits proves (3).

### Detecting a nonzero restriction

Fix a prime power $`q=\ell^a\le Y`$ and $`c\in\operatorname{Sel}_q(E)`$. Besides the linear Galois set $`E[q]`$, consider the affine set $`T_c`$ on the same module with $`g`$ acting as $`v\mapsto gv+c(g)`$ for a cocycle representative. Both have degree $`q^2`$, and the joint image has order at most $`q^6`$. Both are unramified away from $`qN`$. Indeed at a good $`p\ne\ell`$ the Kummer class comes from a local point whose division fiber is finite étale over $`\mathbb Z_p`$. The kernel of reduction is uniquely $`q`$-divisible there.

For every element $`g`$ of the joint image,
```math
\#E[q]^g-\#T_c^g\ge0.
```
The affine fixed points are empty or form a translate of the linear fixed subgroup. Their absence is equivalent to nontrivial restriction of the cocycle to the cyclic subgroup generated by $`g`$. If this occurs for any $`g`$, Burnside's lemma gives an **integer** difference in orbit counts of at least one. By (3) the weighted difference over all good $`p\le X`$, $`p\ne\ell`$, is then at least
```math
X-O_E(q^2\sqrt X\log^2(2X)) .
```
Deleting the allowed primes costs at most $`Lq^2\sqrt X\log X`$. The result is positive uniformly for $`q\le Y`$. This contradicts $`c\in K_q(S)`$, since at every retained good $`p\ne\ell`$ the Kummer representative then vanishes modulo $`q`$.

Consequently $`K_q(S)`$ consists exactly of the Selmer classes with affine fixed points for every $`g`$, subject also to zero reduction modulo $`q`$ at $`\ell`$ if $`\ell\in S`$. The converse follows since an unramified cocycle trivial on Frobenius is locally trivial. In particular the cocycle vanishes on the kernel of the linear action, where the affine action is by translations. It inflates from $`H^1(\operatorname{Gal}(\mathbb Q(E[q])/\mathbb Q),E[q])`$.

### A fixed annihilator

For all but finitely many $`\ell`$ the Tate image contains scalar $`2`$. For a non-CM curve use Serre's open image theorem. In the CM case the image over the CM field is open in the adelic units of the CM order by complex multiplication, so the same conclusion holds away from finitely many primes. At each exceptional $`\ell`$, Bogomolov's homothety theorem gives a scalar $`u_\ell\in\mathbb Z_\ell^\times`$ different from 1 in the Tate image. For the other primes take $`u_\ell=2`$. Put $`b_0=\prod_\ell\ell^{v_\ell(u_\ell-1)}`$. A central scalar $`u`$ in the finite image kills cohomology by $`u-1`$, since commutation with $`g`$ gives $`(u-1)c(g)=(g-1)c(u)`$. Thus $`b_0`$ kills each prime-power kernel.

Take the primary decomposition of the Selmer group and of the target of reduction. Under the map on coefficients $`[n/q]:E[n]\to E[q]`$ for a full prime power $`q=\ell^{v_\ell(n)}`$ dividing $`n`$, Kummer representatives reduce modulo $`q`$. Thus the kernels split as well. The Kummer sequence bounds the size of $`\operatorname{Sel}_n(E)[b_0]`$ by $`b_0^r\#M_{\rm tors}\cdot\#A[b_0]`$. By (1), $`[A:A\cap nJ_S]`$ divides $`\#A[b_0]`$, since $`\pi_n K_n(S)\subset A[b_0]`$. Taking $`b=b_0\#A[b_0]`$ gives (2). Finally the additional reduction conditions at $`\ell`$ matter only for $`\ell\mid b_0`$, which proves the assertion about retaining good primes dividing $`b`$.

## 3. How large are the orders?

Choose $`j`$ uniformly in $`J_S`$. With the same $`Y`$ and all sufficiently large $`X`$, for positive constants depending only on the indicated data,
```math
\Pr(D_Y\nmid\operatorname{ord}(j))\le
 \exp(-c_E X^{3/4}\log X). \tag{4}
```
There is a stronger estimate for smaller cutoffs. For every fixed $`0<\delta<1/4`$,
```math
\Pr(\operatorname{ord}(j)\le \exp(X^\delta))\le
 \exp(-c_{E,\delta} X). \tag{5}
```
These statements concern the full relaxed group. No lower bound on the order of a random element of $`A`$ is asserted.

### Many distinct primes supplying each prime power

For each prime power $`q=\ell^a\le Y`$ we claim
```math
k_q:=\#\{p\in S:q\mid\exp E(\mathbb F_p)\}
 \gg_E \frac{X}{q\log X}. \tag{6}
```
The deletion of $`L\sqrt X`$ primes is harmless in (6), so first use $`S_X`$.

For a non-CM curve let $`I_0`$ be the index of the adelic image in $`\mathrm{GL}_2(\widehat{\mathbb Z})`$, finite by Serre. For each $`\ell`$, let $`s\ge1`$ be least with
$`H=\ell^{2s}-\ell^{2s-1}>4I_0`$.
Thus $`s=1`$ for all sufficiently large $`\ell`$, and $`\ell^{s-1}\ll_E1`$ uniformly. Apply (3) to the set $`U`$ of points of exact order $`q`$ in $`E[q]`$, omitting $`p\mid qN`$. Its weighted count is at least $`X-o(X)`$ uniformly. When $`a<s`$, at most $`q^2\ll_E q`$ points occur per prime and (6) follows.

For $`a\ge s`$ use also the set $`W`$ of pairs
```math
P\in U,\quad Q\in E[\ell^s],\qquad
 (\ell^{a-s}P,Q)\text{ a basis of }E[\ell^s].
```
There are exactly $`H`$ choices of $`Q`$ per $`P`$. The full linear group acts transitively on $`W`$, since after fixing a primitive first vector, a complementary vector modulo $`\ell^s`$ lifts to a complementary vector modulo $`\ell^a`$. Hence the number of Galois orbits on $`W`$ is at most $`I_0`$. Both actions factor through the linear image of order $`\le q^4`$, and $`\#W\le q^2 H\le q^4`$. At each prime where all of $`E[\ell^s]`$ is rational after reduction, every fixed $`P`$ contributes $`H`$ fixed pairs. By (3) the total weighted count of fixed $`P`$'s at these primes is at most
```math
\frac{I_0}{H} X+O_E(q^2\sqrt X\log^2(2X))
 \le X/4+o(X).
```
At the remaining primes the smaller cyclic factor of $`E(\mathbb F_p)[q]`$ has order at most $`\ell^{s-1}`$. Thus at most $`\ell^{s-1}q\ll_E q`$ fixed points occur per prime. Dividing the remaining weighted count by this bound times $`\log X`$ proves (6).

For a CM curve with CM field of discriminant $`\Delta`$, take primes $`p\equiv-1\bmod 2|\Delta|q`$ away from $`N`$. They are inert by the odd quadratic character of the imaginary quadratic field. Deuring's theorem gives $`a_p=0`$ for these good primes $`p>3`$. The group of order $`p+1`$ has smaller invariant factor dividing both $`p-1`$ and $`p+1`$, hence dividing 2. Its exponent is a multiple of $`q`$. The prime number theorem in arithmetic progressions under Dirichlet GRH gives total log weight
```math
X/\varphi(2|\Delta|q)+O_E(\sqrt X\log^2(2Xq))
 \gg_E X/q.
```
Dirichlet GRH follows here from ERH for cyclotomic fields by factorization. The same proof works through $`Y_{\rm CM}=\sqrt X/\log^3 X`$ for (6), even after the allowed deletions.

### Passing to the torsor group

Write $`G=B/I`$, and let $`g_0`$ be a fixed number of generators for $`M`$. The dimension of $`\ell^{a-1}B/\ell^a B`$ over $`\mathbb F_\ell`$ is at least $`k_q`$. Passing to $`G`$ loses at most $`g_0`$, since the kernel is contained in the subgroup killed by $`\ell`$ of the image of $`I`$ in $`B/\ell^a B`$. Thus $`G^\vee`$ has at least $`k_q-g_0`$ cyclic primary summands of order divisible by $`q`$. A uniform element of $`J`$ maps to a uniform element of $`G^\vee`$. Failure of $`q`$ to divide its order upstairs implies the same failure downstairs, of probability at most $`\ell^{-(k_q-g_0)}`$. Summing over $`q\le Y`$ proves (4), since $`X/(Y\log X)=X^{3/4}\log X`$.

For (5) fix $`m\le\exp(X^\delta)`$ and $`\delta<\eta<1/4`$. Independence of the primary components downstairs gives
```math
\Pr(mj=0)
 \le\exp\left(-\sum_{\substack{X^\eta<\ell\le Y\\\ell\nmid m}}
 (k_\ell-g_0)\log\ell\right).
```
By the prime number theorem the sum of $`(\log\ell)/\ell`$ on this interval is $`(1/4-\eta+o(1))\log X`$. The omitted part costs at most $`X^{-\eta}\log m=o(1)`$. By (6) the exponent in absolute value is at least $`c_{E,\eta}X`$ for large $`X`$. A union bound over $`m`$ gives (5). In the CM case this part works for $`\delta<1/2`$ by using $`Y_{\rm CM}`$, independently of the smaller range for (2).

## 4. A limitation of normalized counts

Put $`v_p=\#E(\mathbb F_p)/p`$ at good primes. For each fixed $`u>0`$ one can retain every good prime dividing $`b`$, delete $`O_{E,u}(\sqrt X)`$ other primes from $`S_X`$, and obtain
```math
\frac{\prod_{p\in S}v_p}{\prod_{p\in S_X}v_p}=u+O_{E,u}(X^{-1/2}).
```
Indeed the Sato–Tate theorem, including its CM version, gives $`\gg_E X/\log X`$ primes in $`(X/2,X]`$ of each sign of $`a_p`$ with $`|a_p|>\sqrt p`$. For either sign the corresponding $`-\log v_p`$ have that sign and magnitudes bounded above and below by positive constants times $`X^{-1/2}`$. Stop deleting primes of the appropriate sign as soon as their sum reaches or passes $`\log u`$ in that direction. For $`u=1`$ no deletion is needed.

Throughout the entire range $`n\mid D_Y`$, equation (1) and §2 give **the same normalized counts** $`\#J_S[n]/\#B[n]`$ and the same indices $`[A:A\cap nJ_S]`$ before and after these deletions. Even the subgroups $`A\cap nJ_S`$ are unchanged, by inclusion and equality of indices. The kernel on $`M/nM`$ is also unchanged, by intersection with $`K_n(S)`$. Thus these data alone cannot give a uniform determination of the local volume to relative error tending to zero over such sets. This leaves open an estimate for the specific unmodified prime cutoff using further information, and the higher-rank leading coefficient comparison over $`\mathbb Q`$.

## Inputs and checks

The two additional hypotheses used here are the main finiteness theorem and the extended Riemann hypothesis theorem in the following local sources at commit da599f2cecbc41da346df8a6f7af76ef37f27771.

- [sha-finite / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex), introduction, theorem labelled thm:main.
- [The / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex), introduction, theorem labelled r:main.

The argument also uses the classical theorems identified in the text. Direct enumeration of invertible two-by-two matrices modulo $`q`$ checked the count $`\#W=\#U\cdot H`$ and transitivity in §3 for $`q=2,4,8,3,9,5,7`$ and every $`1\le s\le a`$, eleven cases. These checks concern only the finite linear calculation. The deductions are self-checked and have no independent or formal verification here.
