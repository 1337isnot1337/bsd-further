# A fixed Selmer test in the finite two-column Fourier formula

> [Check of the period calculation](pair-period-audit.md). The cutoff differences in the numerical examples give no rigorous error bounds.

Note continuing [`finite-pairs.md`](finite-pairs.md). A single auxiliary squarefree modulus, fixed before any limits, detects the desired Kummer labels among rational split directions. At all other ordinary primes the dual test still uses only common nonsplit directions and the zero pair. An ordinary mean over integers removes the reciprocal nonsplit counts from these dual coefficients. The argument gives the arithmetic coefficient with $`\#\mathrm{Ш}(E)[k]`$ in its denominator. It does not give the analytic evaluation of that coefficient.

## 1. Finite witnesses

Use a minimal integral Weierstrass model of $`E/\mathbb Q`$, its map $`x:E\to\mathbb P^1`$, and the associated integral binary quartic $`F`$. A split primitive direction is one where $`F`$ is a rational square, including zero. In particular the rational branch points are allowed. Put
```math
\mathcal S_k=\operatorname{Sel}_k(E/\mathbb Q),\qquad
 \mathcal A_k=\kappa_k(E(\mathbb Q)),\qquad k\ge2,
```
with $`\kappa_k`$ the Kummer map. Let $`S`$ contain the primes dividing $`2kN_E`$, the bad primes of the form and all the small primes excluded in §1 of [`finite-pairs.md`](finite-pairs.md).

Choose $`L_0`$ as in §8 of [`kummer-reflections.md`](kummer-reflections.md), supported on the primes of $`k`$. Set $`n=k^2L_0`$ and write $`q:\mathcal S_n\to\mathcal S_k`$ for multiplication by $`n/k`$ on the coefficient modules. Take one finite Galois extension defining the module $`E[n]`$ and representatives of all the finitely many cocycles in $`\mathcal S_n`$. By Chebotarev choose a finite set $`\Sigma`$ of unramified primes outside $`S`$ meeting every conjugacy class of this Galois group, and put $`W=\prod_{p\in\Sigma}p`$. One can avoid any additional fixed finite set of primes. For $`\eta\in\mathcal S_n`$ let $`c_{\eta,p}`$ denote its localized Kummer coset in $`E(\mathbb F_p)/nE(\mathbb F_p)`$, identified with $`E(\mathbb Q_p)/nE(\mathbb Q_p)`$ since $`p\nmid nN_E`$.

For every $`\xi\in\mathcal S_k`$ and every $`P\in E(\mathbb Q)`$ we have
```math
\boxed{\quad
 \kappa_k(P)\in\{\xi,-\xi\}
 \ \Longleftrightarrow\
 \exists\,\eta\in\mathcal S_n,\ q\eta=\xi,\quad
  [P]_p\in\{c_{\eta,p},-c_{\eta,p}\}\quad(p\in\Sigma).
 \quad}                                                          \tag{1}
```
In fact the forward direction uses $`\eta=\pm\kappa_n(P)`$. Conversely the classes $`\eta\pm\kappa_n(P)`$ are already defined on the chosen finite Galois group since they lie in $`\mathcal S_n`$. At every witness Frobenius at least one of the two cocycles $`u`$ satisfies $`u(g)\in(g-1)E[n]`$. This condition depends only on the conjugacy class and the cohomology class, so it holds for every group element with the choice of sign allowed to depend on the element. The finite argument of (20) of the Kummer note now gives (1).

For clarity, this last argument uses the two central scalars $`1+kL_0`$ and $`1+L_0`$ in the torsion image. On the kernel of the torsion action the two cocycles are homomorphisms whose kernels cover the group. One therefore vanishes there and descends to the torsion image. If its projection to $`k`$ does not vanish it must fail the cyclic test at both scalars. Otherwise subtract a coboundary at that scalar and use commutation to annihilate the cocycle by either $`kL_0`$ or $`L_0`$. The other cocycle must then pass at **every lift** of both scalars. At lifts of the first this makes its restriction to the action kernel take values in $`kL_0 E[n]`$, so after multiplication by $`k`$ it descends with values in $`E[kL_0]`$. At the second scalar this descended cocycle passes the cyclic test. Commutation after subtracting a coboundary now kills it by $`L_0`$, exactly the remaining projection to $`k`$.

Let $`\mathcal U_\xi\subset\prod_{p\mid W}\mathbb P^1(\mathbb F_p)`$ consist of tuples $`y=(y_p)`$ for which every $`y_p`$ is the $`x`$-direction of some $`\bar P_p\in E(\mathbb F_p)`$ and one common $`\eta`$ over $`\xi`$ satisfies the right-hand coset tests of (1) on these points. The choice of lift in each fiber makes no difference, including at the branch values. Define $`f_\xi`$ on $`(\mathbb Z/W)^2`$ by requiring the column to be nonzero modulo every $`p\mid W`$ and its tuple of directions to lie in $`\mathcal U_\xi`$. It is an indicator function. For a primitive split integer column of direction $`x(P)`$ its value is exactly the left-hand indicator in (1). This uses the good integral $`x`$-map, also when a point reduces to $`O`$.

One may shrink the witness set. The same proof with $`\kappa_n(P)`$ replaced by any $`\theta\in\mathcal S_n`$ shows that equality up to sign of all the witness cosets for $`\eta,\theta`$ forces $`q\eta=\pm q\theta`$. Starting with the indiscrete partition of $`\mathcal S_n/\{\pm1\}`$, whenever one cell contains two labels with distinct projected sign classes, retain a prime separating their local sign classes and refine the partition by that prime. Each step increases the number of cells. At most $`|\mathcal S_n/\{\pm1\}|-1`$ such primes suffice for (1).

The normalized finite symplectic Fourier transform of the mask is
```math
\widehat f_\xi(h)
        = W^{-2}\sum_{y\in\mathcal U_\xi}
             \prod_{p\mid W}
                  \big(p{\bf1}_{[h,y_p]=0\bmod p}-1\big),         \tag{2}
```
since the character sum over the nonzero vectors of a line equals the displayed local factor. Here $`[h,y_p]`$ is the determinant with any nonzero representative. All CRT unit scalings preserve these tests. There is no assumption that the allowed tuples form a product over the witness primes.

## 2. An ordinary mean over integer moduli

At $`p\notin S\cup\Sigma`$ write
```math
\mathcal N_p=\{x\in\mathbb P^1(\mathbb F_p):(F(x)/p)=-1\},\quad
 N_p=|\mathcal N_p|,\qquad c_x(u)=p{\bf1}_{[u,x]=0\bmod p}-1 .
```
Use the following positive semidefinite kernel, with no division by $`N_p`$,
```math
A_p(u,v)=1-\frac{N_p}{2p}
                    +\frac1{2p}\sum_{x\in\mathcal N_p}c_x(u)c_x(v).
                                                                    \tag{3}
```
At a prime not dividing $`[u,v]`$ it is
```math
1-\frac{{\bf1}_{[u]\in\mathcal N_p}
                             +{\bf1}_{[v]\in\mathcal N_p}}{2}
                               \in\{0,1/2,1\}.
```
At a determinant prime the entry can be negative, but $`|A_p|\le p^2`$ by (3) and $`N_p\le p+1`$. For any $`m\ge1`$ put
```math
q_m=\prod_{\substack{p\mid m\\p\notin S\cup\Sigma}}p,\qquad
       A_m(u,v)=\prod_{p\mid q_m}A_p(u,v).
```
Thus $`|A_m(u,v)|\le |[u,v]|^2`$ whenever the determinant is nonzero. The normalizing average will be over **all** positive integers $`m\le T`$, using this radical in the congruences.

For nonzero columns write $`u=a u_0,\ v=b v_0`$ with $`a,b>0`$ and primitive columns retaining the signs. Define
```math
C_W(a,b)={\bf1}_{(ab,W)=1}
   \prod_{\substack{p\mid ab\\p\notin S\cup\Sigma}}
     \begin{cases}
       1-N_p/(2p),&p\text{ divides exactly one of }a,b,\\
       1+(p-2)N_p/(2p),&p\text{ divides both}.
     \end{cases}
```
For $`[u,v]\ne0`$ the ordinary mean of $`f_\xi(u)f_\xi(v) A_m(u,v)`$ is
```math
C_W(a,b)\,
    {\bf1}_{u_0,v_0\ {\rm split}}\,f_\xi(u_0)f_\xi(v_0).          \tag{4}
```
To prove this, a prime of $`W`$ dividing either content gives zero identically. Otherwise the masks are unchanged by the contents. If both primitive columns split, then at primes outside the contents both $`c_x`$'s equal $`-1`$ for all $`x\in\mathcal N_p`$, even if the columns coincide projectively. At a prime dividing just one content the two values are $`p-1,-1`$, giving $`A_p=1-N_p/2`$. At a prime dividing both they are $`p-1,p-1`$, giving $`A_p=1+(p-2)N_p/2`$. Averaging the finitely many nontrivial factors by the Chinese remainder theorem uses divisibility probability $`1/p`$ and gives exactly $`C_W`$.

If a primitive column fails to split, infinitely many primes away from $`S,\Sigma`$ and the determinant have that direction in $`\mathcal N_p`$, with divergent reciprocal sum by the nontrivial quadratic character. On any finite set $`P`$ of such primes the absolute value is bounded by
```math
|[u,v]|^2\prod_{p\in P,\ p\mid m}\tfrac12 .
```
Its mean has limsup bounded by $`|[u,v]|^2\prod_{p\in P}(1-1/(2p))`$, which can be made arbitrarily small. This proves (4).

## 3. Exact Fourier formula

Use a Schwartz test $`\Phi`$ on two real columns with symplectic transform as in §2 of [`finite-pairs.md`](finite-pairs.md). Assume $`\Phi`$ and $`\widehat\Phi`$ both vanish on determinant zero. For $`Y,Z>0`$ let
```math
T_{\xi,m}(Y,Z)=
       \sum_{u,v\in\mathbb Z^2} f_\xi(u)f_\xi(v) A_m(u,v)
                                      \Phi(u/Y,v/Z).
```
Write $`\mathcal B_p(h,j)`$ for the test that $`h,j`$ are both nonzero modulo $`p`$ and determine the same projective direction in $`\mathcal N_p`$. The normalized Fourier transform of (3) is
```math
\widehat A_p(h,j)=
        (1-N_p/(2p)){\bf1}_{h=j=0\bmod p}
                           +\frac1{2p}{\bf1}_{\mathcal B_p(h,j)} .
```
Indeed the normalized transform of $`c_x`$ is the indicator of the nonzero vectors of the line $`x`$. Put $`Q_m=W q_m`$. By (2), CRT and Poisson summation,
```math
\boxed{\displaystyle
 T_{\xi,m}(Y,Z)=(YZ)^2
      \sum_{h,j\in\mathbb Z^2}\widehat f_\xi(h)\widehat f_\xi(j)
       \prod_{p\mid q_m}\widehat A_p(h,j)\,
            \widehat\Phi(Yh/Q_m,Zj/Q_m).}                        \tag{5}
```
All residue weights used in (5) are unchanged under independent scalar unit multiples of their columns, so neither character signs nor the local CRT units affect the formula. Every surviving dual determinant is nonzero and divisible by $`q_m`$, and even by $`q_m\prod_{p\mid q_m,\ h=j=0\bmod p}p`$. There is no common-direction requirement at $`p\mid W`$. The signs at these fixed primes are those of (2). For compactly supported $`\widehat\Phi`$ each dual sum is finite.

Let $`D_W`$ be the inverse of $`C_W`$ for two-variable divisor convolution. Define
```math
\mathcal R_\xi(Y,Z)=
          \sum_{\substack{u,v\ {\rm primitive,\ split}}}
                      f_\xi(u)f_\xi(v)\Phi(u/Y,v/Z).
```
For integral $`T\to\infty`$ one obtains
```math
\boxed{\displaystyle
 \mathcal R_\xi(Y,Z)=\lim_{T\to\infty}\frac1T
           \sum_{m\le T}\ \sum_{a,b\ge1}
                    D_W(a,b)\,T_{\xi,m}(Y/a,Z/b).}                \tag{6}
```
In fact (4) and the absolute determinant bound give by dominated convergence the mean of $`T_{\xi,m}(Y,Z)`$ as the divisor convolution of $`C_W`$ with $`\mathcal R_\xi`$. We have $`C_W(1,1)=1`$ and $`0\le C_W(a,b)\le ab`$. For a sufficiently large exponent $`L`$ the weighted absolute sum of $`C_W`$ off the identity with weights $`(ab)^{-L}`$ is less than one, so the inverse has finite weighted norm by geometric expansion. By (3) and the vanishing on determinant zero, $`T_{\xi,m}(Y/a,Z/b)=O_{\Phi,Y,Z,L}((ab)^{-L})`$ uniformly in $`m`$ by Schwartz decay. This proves (6). When using (5) take each Fourier sum as a whole before the inverse coefficients and the ordinary mean.

## 4. Leading coefficients on the real cosets

Assume the algebraic rank $`r>0`$, and use the regulator $`R_E`$ in the full canonical logarithmic $`x`$-height, with $`d=\#E(\mathbb Q)_{\rm tors}`$. Let $`H`$ be the closure of $`E(\mathbb Q)`$ in $`E(\mathbb R)`$. Its identity component is the full circle $`E(\mathbb R)^0`$, since it is infinite and the real group has at most two components. For odd $`k`$ take $`\mu_\xi`$ to be the $`x`$-pushforward of Haar probability on $`H`$. For even $`k`$ use the coset of $`E(\mathbb R)^0`$ specified by the real localization of $`\xi`$, since $`kE(\mathbb R)=E(\mathbb R)^0`$. These choices make sense even when $`\xi`$ has no global rational representative. When $`\xi=\kappa_k(P)`$, they are exactly the pushforwards from $`P+kH`$, and using $`-P`$ gives the same measure.

These measures are nonatomic. For each $`\xi`$ choose $`L_\xi\in\operatorname{SL}_2(\mathbb R)`$ as in §3 of [`finite-pairs.md`](finite-pairs.md), so the first projective angular moment after applying $`L_\xi`$ vanishes. Use its test $`\Phi(u,v)=\Phi_0(L_\xi u,L_\xi v)`$ in (5)–(6). For angles $`\theta,\phi`$ the integrated test from that note is
```math
J(\theta,\phi)=\frac{1-3\cos(2(\theta-\phi))
                +3\cos(4(\theta-\phi))-\cos(6(\theta-\phi))}
                         {8\pi^2},\qquad
       I_\xi=\int J\,d((L_\xi)_*\mu_\xi)^{\otimes2}>0 .
```
In detail if $`m_j`$ denotes the $`2j`$-th angular Fourier coefficient of the transformed measure, then $`8\pi^2 I_\xi=1+3|m_2|^2-|m_3|^2`$. The strict inequality follows because $`|m_3|=1`$ would force finite support. Define
```math
\begin{split}
    B_\xi(w)&=\int_0^\infty\!\int_0^\infty
             (YZ)^{-w}\mathcal R_\xi(Y,Z)\,\frac{dY}{Y}\frac{dZ}{Z},
                                     \qquad w>0,\\
    e_\xi&=|\{\xi,-\xi\}|,\qquad
    a_k=|\mathcal A_k|=k^r\#E[k](\mathbb Q).
 \end{split}
```
Then
```math
\boxed{\displaystyle
     \lim_{w\downarrow0} w^r B_\xi(w)
            ={\bf1}_{\xi\in\mathcal A_k}
                  \frac{e_\xi^2}{a_k^2}\, I_\xi\,\pi^r
                                    \frac{d^2}{R_E}.}            \tag{7}
```
If $`\xi\notin\mathcal A_k`$ there are no selected split directions by (1). Otherwise the signed primitive columns counted here correspond to $`e_\xi`$ cosets of $`kE(\mathbb Q)`$, up to bounded multiplicity differences at the finitely many branch values. Indeed a nonbranch split direction has two signed primitive columns and two rational lifts, and selection is symmetric under negation. On each coset the Gaussian sum of $`\exp(-w h(P))`$ for the full canonical height $`h`$ has leading term $`d(\pi/w)^{r/2}/(a_k\sqrt{R_E})`$. This follows by scaling the free lattice by $`k`$ and retaining $`d/\#E[k](\mathbb Q)`$ torsion translates per free coordinate. The normalized measures converge to Haar probability on the corresponding coset of $`kH`$, by translation invariance in the limit under the dense subgroup $`kE(\mathbb Q)`$. The two signs have the same pushforward.

In the Mellin integral, replacing $`\log\|L_\xi u\|`$ by $`h(P)`$ changes the exponential weight by a factor $`1+O_{E,L_\xi}(w)`$ uniformly. The radial integrations against the Schwartz test converge absolutely on the two columns, with uniform boundedness at $`w=0`$ and uniform convergence of the angular test to $`J`$ as in (10) of the finite pairs note. The Gaussian sums justify absolute interchange for $`w>0`$. Terms from the finitely many branch directions contribute at most $`O(w^{-r/2})`$ to the pair sum and disappear after scaling. This proves (7).

Finally the Kummer exact sequence gives the normalized average
```math
\boxed{\displaystyle
   \lim_{w\downarrow0}\frac{w^r}{|\mathcal S_k|}
             \sum_{\xi\in\mathcal S_k}
                    \frac{a_k^2}{e_\xi^2 I_\xi}\, B_\xi(w)
          =\frac{\pi^r d^2}{R_E\,\#\mathrm{Ш}(E)[k]}.}                  \tag{8}
```
Neither finiteness of the full Sha nor rank equality enters (8). This is an arithmetic formula. An independent evaluation as $`\pi^r\Omega_E\prod_p c_p/C_E`$ for all sufficiently divisible $`k`$ would require a new argument.

The distinction from [`kummer-pairs.md`](kummer-pairs.md) is the order of operations. The masks at $`W`$ are a fixed locally constant test. The ordinary $`m`$-average is justified on Schwartz functions by an absolute determinant bound, and the content inverse is taken at fixed $`Y,Z`$. Mellin integration comes only after (6). No restriction of a limiting singular adelic distribution to a rational comb has been used. In particular (8) gives no justification for commuting the Mellin integral with the individual Fourier terms of (5).

## 5. A power estimate for parity weights

There is a second finite version using the parity weights of §§5–6 of [`finite-pairs.md`](finite-pairs.md). It retains $`1/N_p`$ and avoids the zero pair on the dual side at every prime of $`q_m`$. We give the quantitative bound including the fixed witnesses. In this section set
```math
\begin{split}
   B_p(u,v)&=N_p^{-1}\sum_{x\in\mathcal N_p} c_x(u)c_x(v)
                            \quad(p\notin S\cup\Sigma),\\
   b_m(u,v)&=\prod_{p\mid q_m}B_p(u,v),\qquad
   e_T(m)=\lfloor T/m\rfloor-2\lfloor T/(2m)\rfloor\in\{0,1\}.
 \end{split}
```
For $`a,b>0`$ define $`C_W^\circ(a,b)`$ to be zero unless $`(ab,W)=1`$ and $`a,b`$ have the same set of prime divisors outside $`S\cup\Sigma`$. Otherwise put $`C_W^\circ(a,b)=\prod_{p\mid a,\ p\notin S\cup\Sigma}(p-1)`$. Write $`D_W^\circ`$ for its divisor convolution inverse. Define
```math
V_{\xi,T}(Y,Z)=\frac{(YZ)^2}{T\log 2}
 \sum_{m\le T}\frac{e_T(m)}{\prod_{p\mid q_m}N_p}
    \sum_{\substack{h,j\in\mathbb Z^2\\
                    \mathcal B_p(h,j)\ (p\mid q_m)}}
       \widehat f_\xi(h)\widehat f_\xi(j)
                  \widehat\Phi(Yh/Q_m,Zj/Q_m).                   \tag{9}
```
Use the test of §4 for each $`\xi`$, so the sums are finite and $`q_m\ge YZ/(4W^2)`$ for any nonzero term. The latter follows by applying the dual determinant support bound $`4`$ and $`q_m\mid[h,j]\ne0`$. For any fixed $`0<\epsilon<1/4`$, uniformly in $`Y,Z>0,\ T\ge2`$, we have
```math
\begin{split}
 \mathcal R_\xi(Y,Z)&=
     \sum_{a,b\le T}D_W^\circ(a,b)V_{\xi,T}(Y/a,Z/b)\\
 &\quad+ O_\epsilon\left(
 T^{-1/2+\epsilon}
       (Y^{9/2+2\epsilon}Z^{5/2+\epsilon}
            +Z^{9/2+2\epsilon}Y^{5/2+\epsilon})
                 +T^{-1}(YZ)^3\right),                          \tag{10}
 \end{split}
```
where constants may also depend on the fixed data. The modulus bound on each term after substitution is $`q_m\ge YZ/(4abW^2)`$.

### Convolution estimate for a pair

For $`[u,v]\ne0`$ let $`U=\|u\|,\ V=\|v\|`$ be Euclidean norms and $`g=\gcd(\operatorname{cont}(u),\operatorname{cont}(v))`$. Use the primitive quadratic characters $`\chi_u,\chi_v`$ of the two squareclasses, with the identically one function for a square or zero. As in (16) of the finite pairs note,
```math
\sum_m b_m(u,v)m^{-z}
        = L(z,\chi_u)L(z,\chi_v)\zeta(z)^{-1}H(z),\quad
       H_p(z)=\frac{(1+(B_p-1)x)(1-\chi_u(p)x)(1-\chi_v(p)x)}
                         {(1-x)^2},\quad x=p^{-z},
```
where $`B_p=1`$ on $`S\cup\Sigma`$. For $`\sigma=1/2+\epsilon`$, the coefficients $`h(a)`$ of $`H`$ satisfy the stronger bound
```math
\sum_a |h(a)|a^{-\sigma}
                 \ll_\epsilon (UV)^{1/2+\epsilon}g^{1/2}.         \tag{11}
```
To see this, at primes outside the fixed ones, the determinant and the nonzero quartic values, the linear coefficient is $`O(p^{-1/2})`$ by Hasse and the formula for $`B_p`$ on distinct directions. Higher coefficients have size $`O(j+1)`$ in degree $`j\ge2`$, giving a convergent product of absolute local norms. At primes of a nonzero quartic value away from the determinant, $`|B_p|\ll1`$ gives local norm $`1+O(p^{-\sigma})`$. For large primes this is at most $`p^{\epsilon/4}`$, so these factors cost $`O_\epsilon((UV)^\epsilon)`$.

At a determinant prime with at least one column nonzero modulo $`p`$, there is at most one line where that column has $`c_x=p-1`$. Since $`N_p\gg p`$, we have $`|B_p|\ll p`$ even when the other column is zero modulo $`p`$. The local norm is $`O(p^{1-\sigma})\le p^{1/2}`$ for large $`p`$. When both columns vanish modulo $`p`$ use $`|B_p|\le p^2`$ and the norm $`O(p^{2-\sigma})\le p^{3/2}`$ for large $`p`$. In this case $`p^2\mid[u,v]`$ and $`p\mid g`$. The determinant-prime product is therefore $`\ll_\epsilon |[u,v]|^{1/2}g^{1/2}`$, proving (11).

Put $`A(y)=\sum_{ij\le y}\chi_u(i)\chi_v(j)`$. The hyperbola estimate with the two conductors kept separate gives
```math
A(y)-2A(y/2)
       = y(\log2){\bf1}_{u,v\ {\rm split}}
                   +O_\epsilon((U^{2+\epsilon}+V^{2+\epsilon})y^\sigma)
                          \quad(y>0).                            \tag{12}
```
Indeed for a primitive nonprincipal character of conductor $`q`$, partial sums are $`\ll \sqrt q\log(2q)`$ by Pólya–Vinogradov. For primitive characters this follows directly by finite Fourier inversion, since nonzero Gauss sums have magnitude $`\sqrt q`$, the zero frequency vanishes, and the interval transform has absolute sum $`O(q\log(2q))`$ before division by $`q`$. Here the conductors are $`O_E(U^4),O_E(V^4)`$. With two nonprincipal characters sum each half of the hyperbola by bounded partial sums, bounding the overlap by one bounded partial sum times $`\sqrt y`$. With just one, the main term $`yL(1,\chi)`$ disappears in the difference and the reciprocal tail has the same bound by partial summation. With two trivial characters use the elementary divisor estimate with remainder $`O(\sqrt y)`$. For $`0<y<2`$ the stated inequality follows by inspection.

Convolution with the constant one cancels the zeta denominator, and subtraction at $`T,T/2`$ inserts the weight $`e_T`$. Thus (11)–(12) show that
```math
\frac{f_\xi(u)f_\xi(v)}{T\log2}\sum_{m\le T} e_T(m)b_m(u,v)
```
equals the main term of (4) with $`C_W^\circ`$ in place of $`C_W`$, up to
```math
O_\epsilon\left(T^{-1/2+\epsilon}
            (U^{2+\epsilon}+V^{2+\epsilon})
                        (UV)^{1/2+\epsilon}g^{1/2}\right).        \tag{13}
```
In the split case $`H_p(1)=1+(B_p-1)/p`$, giving the stated content factor by direct substitution. At $`p\mid W`$ the mask removes nonprimitive columns there.

### Summation and the inverse

Fourier inversion at each $`m`$ as in (5) identifies the sum of the last weighted expression against $`\Phi(u/Y,v/Z)`$ with (9). To sum (13) bound $`g^{1/2}\le\sum_{l\mid g}l^{1/2}`$. For each $`a\ge0`$, any $`l\ge1`$ and sufficiently large $`B`$, elementary lattice counting gives
```math
\sum_{u\ne0,\ l\mid u} \|u\|^a(1+\|u\|/Y)^{-B}
                           \ll_a Y^{a+2}/l^2
```
by scaling $`u=l u'`$, also when $`Y/l<1`$. Since $`\sum_l l^{1/2-4}<\infty`$, we obtain the two $`T^{-1/2+\epsilon}`$ terms of (10) for the difference of $`V_{\xi,T}`$ from $`C_W^\circ*\mathcal R_\xi`$.

We have $`\sum |D_W^\circ(a,b)|(ab)^{-2}<\infty`$. At a prime outside $`S\cup\Sigma`$ the local series of $`C_W^\circ`$ is $`1+(p-1)xy/((1-x)(1-y))`$. At $`x=y=p^{-2}`$ its nonconstant part has absolute norm $`(p-1)/(p^2-1)^2<1`$, summable over primes, so geometric inversion suffices. At the finitely many other primes the inverse is either 1 or $`(1-x)(1-y)`$. Consequently convolution against the inverse preserves the stated error bounds. The main series $`C_W^\circ*\mathcal R_\xi`$ itself is $`O((YZ)^3)`$, since the absolute coefficient on each nonzero determinant is at most $`|[u,v]|\le UV`$ and $`\Phi`$ is Schwartz. Truncating its inverse to $`a,b\le T`$ costs $`O(T^{-1}(YZ)^3)`$, proving (10).

## 6. A single finite scale with the Selmer coefficient

For any fixed $`\delta>0`$, let $`T=X^{14+\delta}`$ and $`v_r=\pi^{r/2}/\Gamma(1+r/2)`$. Then
```math
\boxed{\begin{aligned}
 &\lim_{X\to\infty}\frac{1}{|\mathcal S_k|(\log X)^r}
 \sum_{\xi\in\mathcal S_k}\frac{a_k^2}{e_\xi^2 I_\xi}
       \int_1^X\!\int_1^X
             \sum_{a,b\le T}D_W^\circ(a,b)V_{\xi,T}(Y/a,Z/b)
                               \frac{dY}{Y}\frac{dZ}{Z}\\
 &\hspace{50mm}=\frac{v_r^2 d^2}{R_E\,\#\mathrm{Ш}(E)[k]} .
 \end{aligned}}                                                  \tag{14}
```
In fact the integrated error of (10) is $`O_\epsilon(T^{-1/2+\epsilon}X^{7+3\epsilon}+T^{-1}X^6)=o(1)`$ for $`\epsilon>0`$ small enough in terms of $`\delta`$. The sharp height cutoff argument in §6 of [`finite-pairs.md`](finite-pairs.md) now applies separately to each of the $`e_\xi`$ rational Kummer cosets, retaining torsion multiplicities, when $`\xi\in\mathcal A_k`$. The count of the selected signed primitive columns with $`\log\|L_\xi u\|\le t`$ is asymptotic to $`(e_\xi/a_k)d v_r t^{r/2}/\sqrt{R_E}`$. The angular limit is $`(L_\xi)_*\mu_\xi`$ by translation in lattice balls. Boundary strips of width $`\sqrt{\log X}`$ have negligible relative count and the radial tails decay exponentially from the determinant square and the Schwartz bound, exactly as for the unrestricted test. Thus (7) with the sharp cutoff has $`v_r^2`$ in place of $`\pi^r`$. Summing over $`\xi`$ proves (14).
