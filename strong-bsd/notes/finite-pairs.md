# A finite two-column Fourier formula using nonsplit directions

Calculation. The dual sum below has only integral matrices of **nonzero determinant**. The congruences ask for a common nonsplit direction at every prime of the selected squarefree modulus. After averaging the moduli and taking a prime limit, the original side consists of pairs of rational split directions. The prime limit is proved on Schwartz tests by an absolute majorant. No analytic continuation, elliptic rank conjecture or GRH is required for this correspondence.

## 1. The prime kernel

Let $`F`$ be a separable integral binary quartic. A primitive rational direction is called split here if its value under $`F`$ is an integer square, **including zero**. Choose a fixed finite set $`S`$ containing 2 and all bad primes of the binary form, enlarged as follows. For $`p\notin S`$, put
```math
\mathcal N_p=\{x\in\mathbb P^1(\mathbb F_p):(F(x)/p)=-1\},
                         \qquad N_p=|\mathcal N_p|.
```
The squareclass is independent of representative. By counting on the double cover and Hasse, $`N_p=p/2+O(\sqrt p)`$. We require $`p/3\le N_p\le2p/3`$ and $`N_p\ge3`$, at the cost of finitely many exclusions.

For integral columns $`u,v`$, let $`[u,v]`$ be their determinant. Define
```math
\begin{split}
       c_x(u)&=p\mathbf1_{[u,x]=0\bmod p}-1,\\
       B_p(u,v)&=\frac1{N_p}\sum_{x\in\mathcal N_p} c_x(u)c_x(v),\\
       K_p(u,v)&=1+\frac{B_p(u,v)-1}{p},\qquad
       K_X=\prod_{p\le X,\ p\notin S}K_p .
 \end{split}                                                       \tag{1}
```
Every $`K_p`$ is positive semidefinite as a kernel on columns. Its entries are nonnegative since the smallest possible product of two $`c_x`$ is $`-(p-1)`$. If $`p\nmid[u,v]`$, then
```math
K_p(u,v)=1-\frac{\mathbf1_{[u]\in\mathcal N_p}
                     +\mathbf1_{[v]\in\mathcal N_p}}{N_p}.         \tag{2}
```
There is no ambiguity when $`p`$ divides the determinant since (1) applies without restriction.

For nonzero columns write $`u=a u_0,\ v=b v_0`$ with $`a,b>0`$ and primitive integral $`u_0,v_0`$, retaining both signs. Let
```math
C(a,b)=
      \begin{cases}
         \prod_{p\mid a,\ p\notin S}(p-1),
            &\text{if the sets of prime divisors outside }S
                              \text{ of }a,b\text{ coincide},\\
         0,&\text{otherwise}.
      \end{cases}
```
For every $`[u,v]\ne0`$ one has
```math
\boxed{\displaystyle\lim_{X\to\infty} K_X(u,v)
          = C(a,b)\,\mathbf1_{u_0,v_0\text{ both split}}.}          \tag{3}
```
Indeed, at a prime not dividing their contents, split primitive directions satisfy $`c_x=-1`$ on the entire nonsplit set, including when their reductions are branch values or coincide. When just one content is divisible by $`p`$ the local factor vanishes. When both are divisible it is $`p-1`$. If either value is nonsquare, its associated nonprincipal quadratic character takes the value $`-1`$ at a set of primes of divergent reciprocal sum, even after the finitely many exclusions. This follows from §3 of [`split-sign.md`](split-sign.md) or Dirichlet's theorem with reciprocal weights. Thus (2) forces a zero limit.

Importantly,
```math
0\le K_X(u,v)\le |[u,v]|\qquad([u,v]\ne0).       \tag{4}
```
Outside the determinant we have (2), and at each prime of the determinant the entry is at most $`1+((p-1)^2-1)/p=p-1`$. This gives a uniform summable majorant after multiplication by any fixed Schwartz test. The diagonal must be handled separately.

## 2. Fourier transform and the squarefree moduli

Let $`\Phi`$ be a Schwartz function on pairs of real columns, with
```math
\widehat\Phi(h,k)=\int_{\mathbb R^4}\Phi(u,v)
                \exp(-2\pi i([u,h]+[v,k]))\,du\,dv.
```
For positive $`Y,Z`$ and $`M=\prod_{p\le X,\ p\notin S}p`$, put
```math
\mathcal T_X(Y,Z)=
   \sum_{u,v\in\mathbb Z^2} K_X(u,v)\Phi(u/Y,v/Z).
```
For $`m\mid M`$, let $`\mathcal B_m`$ consist of pairs $`h,k\in\mathbb Z^2`$ both nonzero modulo each $`p\mid m`$, with $`[h]=[k]\in\mathcal N_p`$ in the projective line there. For $`m=1`$ there are no conditions. We have the exact formula
```math
\boxed{\displaystyle
   \mathcal T_X(Y,Z)=(YZ)^2\!
     \sum_{m\mid M}
     \left(\prod_{p\mid M/m}(1-p^{-1})\right)
     \left(\prod_{p\mid m}\frac1{pN_p}\right)
       \sum_{(h,k)\in\mathcal B_m}
                           \widehat\Phi(Yh/m,Zk/m).}              \tag{5}
```
In fact the normalized finite Fourier transform of $`c_x`$ on $`\mathbb F_p^2`$ is one on the nonzero vectors of the line $`x`$ and zero elsewhere, by the character sum on that line. The normalized finite transform of $`B_p`$ on two columns is therefore $`N_p^{-1}`$ times the indicated common-direction test. Expanding (1) by the subset of primes falling on $`B_p/p`$, applying CRT and summing each residue class by Poisson gives (5). Scalar unit twists in CRT do not affect the line test.

Suppose from now on that
```math
\Phi(u,v)=0\text{ on }[u,v]=0,\qquad
          \widehat\Phi(h,k)=0\text{ on }[h,k]=0.                  \tag{6}
```
Both sides contain only invertible rational matrices. In particular every contributing dual determinant is a nonzero multiple of $`m`$. If the dual support has $`|[h,k]|\le C_*`$, then terms in (5) with $`m<YZ/C_*`$ vanish exactly by scaling. The sum in (5) is finite for compact dual support. By (3)–(4),
```math
\lim_{X\to\infty}\mathcal T_X(Y,Z)=
                \sum_{a,b\ge1} C(a,b)\,
                          \mathcal R(Y/a,Z/b),                   \tag{7}
```
where
```math
\mathcal R(Y,Z)=\sum_{u,v\ {\rm primitive,\ split}}
                                           \Phi(u/Y,v/Z).
```
Thus every term of (7) can be recovered from the nonsplit tests (5). More explicitly let $`D`$ be the inverse of $`C`$ under two-variable divisor convolution. It exists since $`C(1,1)=1`$. Then
```math
\mathcal R(Y,Z)=\lim_{X\to\infty}
                    \sum_{a,b\ge1} D(a,b)\,\mathcal T_X(Y/a,Z/b).  \tag{8}
```
For the justification, $`C(a,b)\le ab`$, hence for sufficiently large $`L`$ the weighted absolute sum of the entries of $`C`$ except $`(1,1)`$, with weights $`(ab)^{-L}`$, is below one. Geometric expansion in the convolution algebra gives absolute summability of $`D`$ with the same weights. By (4) and (6), for fixed $`Y,Z`$ the test at $`Y/a,Z/b`$ gives decay $`O_{\Phi,Y,Z,L}((ab)^{-L})`$, uniformly in $`X`$, since both columns are nonzero. This proves (8) by dominated convergence and absolute rearrangement of (7). In (8) each inner finite Fourier sum is taken as a whole. No absolute rearrangement of all its separate dual terms with the inverse coefficients is needed.

## 3. Choosing a test with a positive averaged moment

Fix a smooth real $`\rho`$ supported in $`(1,2)`$, with $`\int_0^\infty\rho(a)\,da/a=1`$. Start with
```math
\widehat\Psi(h,k)=\rho(|h|)\rho(|k|)
                         \sin^4(\arg h-\arg k),\qquad
    \Phi_0(u,v)=[u,v]^2\Psi(u,v).                                  \tag{9}
```
Both functions are real and even in each column. The Fourier transform of $`\Phi_0`$ is $`(2\pi)^{-4}D^2\widehat\Psi`$, where $`D=\partial_{h_1}\partial_{k_2}-\partial_{h_2}\partial_{k_1}`$. For any smooth $`f`$ and $`j\ge1`$,
```math
D([h,k]^j f)=[h,k]^j Df+
     j[h,k]^{j-1}\big((j+1)f+h\cdot\nabla_h f+k\cdot\nabla_k f\big).
```
Thus the fourth power in (9) leaves at least a second power of the determinant after differentiation. Both conditions (6) hold and one can use $`C_*=4`$.

For unit directions $`U,V`$ with angular difference $`\delta`$,
```math
\begin{split}
 J(U,V)&=\int_0^\infty\!\int_0^\infty
                 \Phi_0(lU,tV)\,\frac{dl}{l}\frac{dt}{t}\\
   &=\frac{\sin^2\delta}{2\pi^2}(\cos4\delta-\cos2\delta)
      =\frac{1-3\cos2\delta+3\cos4\delta-\cos6\delta}{8\pi^2}.
 \end{split}                                                       \tag{10}
```
To check this formula expand $`\sin^4\delta=(3-4\cos2\delta+\cos4\delta)/8`$. For $`n=0,2,4`$, angular modes of frequency $`\pm n`$ in the two columns yield radial factors
```math
2\pi\int \rho(a)J_n(2\pi a l)a\,da
```
by circular Fourier inversion, where $`J_n`$ denotes the Bessel function. The rotation for the symplectic pairing affects the two opposite frequencies by canceling phases, and $`i^{2n}=1`$. Each radial integral against $`l\,dl`$ is $`n/(2\pi)`$. Indeed insert $`e^{-\epsilon l}`$, use
```math
\int_0^\infty e^{-w x}J_n(x)\,dx
        =(\sqrt{1+w^2}-w)^n/\sqrt{1+w^2}
```
and take the negative derivative at $`w=0^+`$. This transform follows by taking the $`n`$-th Fourier coefficient in the generating function of the Bessel functions after Laplace integration. The derivative has the stated limit uniformly for $`w=\epsilon/(2\pi a)`$ on the support, and on the physical side the radial functions are Schwartz. Multiplying the two values, the Fourier coefficients and $`\sin^2\delta`$ gives (10).

For any nonatomic probability measure $`\mu`$ on the real projective line there exists $`L\in\mathrm{SL}_2(\mathbb R)`$ such that the angular moments $`m_j=\int e^{2ij\theta}\,d(L_*\mu)(\theta)`$ have $`m_1=0`$. To see this, minimize $`\int\log\|LU\|\,d\mu(U)`$ on the left rotation quotient, using unit lifts $`U`$. If the largest singular value is $`A`$, the integrand is at least $`\log A+\log\eta`$ outside a strip of directions with component less than $`\eta`$ along the expanding axis in absolute value. For small fixed $`\eta`$ the strip has mass below $`1/4`$ uniformly by compactness and absence of atoms. Inside the strip use $`-\log A`$. The functional tends to infinity with $`A`$, so a minimum exists. Its derivatives under left multiplication by $`\exp(tB)`$ for symmetric trace-zero $`B`$ give $`m_1=0`$. Consequently
```math
I_L=\int J\,d(L_*\mu)^{\otimes 2}
           =\frac{1+3|m_2|^2-|m_3|^2}{8\pi^2}>0,                 \tag{11}
```
since $`|m_3|=1`$ would force finite support. Choose the test $`\Phi(u,v)=\Phi_0(Lu,Lv)`$. The dual arguments transform by the same $`L`$, preserving (6) and the dual determinant bound.

## 4. Exact extraction of the regulator

Now suppose $`F`$ is the integral quartic defining the usual $`x`$ map of a Weierstrass model of $`E/\mathbb Q`$. Let $`r>0`$ be the free rank, $`d`$ the order of the rational torsion, $`R_E`$ the determinant of the Gram matrix of the full canonical logarithmic $`x`$-height $`h`$, so $`h=2\widehat h`$ in the convention with a half. Take $`\mu`$ to be the pushforward by $`x`$ of probability Haar measure on the closure of the rational points in $`E(\mathbb R)`$. This compact group is infinite, hence its Haar measure is nonatomic. All fibers are finite, so (11) applies.

For real $`w>0`$ take
```math
B(w)=\int_0^\infty\!\int_0^\infty
            (YZ)^{-w}\mathcal R(Y,Z)\,\frac{dY}{Y}\frac{dZ}{Z}.
```
Then
```math
\boxed{\displaystyle
                    \lim_{w\downarrow0}w^r B(w)
                         = I_L\,\pi^r\,d^2/R_E .}                 \tag{12}
```
Substitution $`l=\|Lu\|/Y,\ t=\|Lv\|/Z`$ shows that each pair contributes
$`\|Lu\|^{-w}\|Lv\|^{-w}J_w(U,V)`$, where $`U,V`$ are the corresponding unit directions after applying $`L`$, and $`J_w`$ inserts $`(lt)^w`$ in (10). Absolute integrals are uniformly bounded on compact $`w`$-intervals of $`[0,\infty)`$, by the determinant square at the axes and rapid decay. One has $`J_w\to J`$ uniformly.

The signed primitive split columns counted with their projective direction correspond with multiplicity to $`x(E(\mathbb Q))`$ counted by points. Away from branch values there are two signs and two points. The finitely many branch values contribute at most bounded extra mass. For either point above a direction, $`\log\|Lu\|=h(P)+O_{E,L}(1)`$, uniformly. The lattice Gaussian sum of $`e^{-w h(P)}`$ is finite for all $`w>0`$, and asymptotic to $`d(\pi/w)^{r/2}/\sqrt{R_E}`$ by Riemann sums. This also proves absolute integrability in the formula for $`B`$. The probability measures on the real group given by these Gaussian weights converge to Haar on the specified closure. In fact translation by each fixed rational point changes the probability in total variation by $`o(1)`$, by rescaling the Gaussian or by Cauchy–Schwarz on its square roots. Every weak limit is thus invariant by a dense subgroup. The bounded height error and the branch discrepancy do not affect the limit, proving (12) by (10)–(11).

In particular (5), (8), (12) give a formula for $`d^2/R_E`$ using only dual test values, congruences from nonsplit directions, the real measure and the rank. In this order of limits the divisor inverse and the prime limit are taken at each fixed $`Y,Z`$, before Mellin integration. The signed cancellation on the dual side is important. A second evaluation of that side giving the analytic leading coefficient and the order of Sha is still missing.

## 5. A finite average with a power error

One can remove the prime limit, at a cost polynomial in the two scale parameters. The following positive weights on the moduli retain the common nonsplit condition with both dual columns nonzero modulo each selected prime.

For $`m\ge1`$, set $`q(m)=\prod_{p\mid m,\ p\notin S}p`$, $`N(q)=\prod_{p\mid q}N_p`$. Use
```math
b_m(u,v)=\prod_{p\mid q(m)} B_p(u,v),\qquad
    e_T(m)=\lfloor T/m\rfloor-2\lfloor T/(2m)\rfloor
                           \quad\in\{0,1\}.
```
For $`T\ge2`$ define the finite expression
```math
V_T(Y,Z)=\frac{(YZ)^2}{T\log2}
      \sum_{m\le T}\frac{e_T(m)}{N(q(m))}
        \sum_{(h,k)\in\mathcal B_{q(m)}}
                       \widehat\Phi(Yh/q(m),Zk/q(m)).              \tag{13}
```
In (13) take the test (9) with any fixed $`L`$. Then, uniformly for $`Y,Z>0`$,
```math
\boxed{\displaystyle
   \mathcal R(Y,Z)=\sum_{a,b\le T}D(a,b)V_T(Y/a,Z/b)
                +O_{F,S,\Phi}\big(T^{-1/4}(YZ)^8\big).}           \tag{14}
```
Only moduli $`q(m)\ge YZ/(4ab)`$ can contribute to the summand at $`a,b`$. Thus (14) uses finite sums throughout. The powers of the parameters are deliberately crude.

### The arithmetic estimate

For $`[u,v]\ne0`$ we claim
```math
\begin{split}
    \frac{1}{T\log2}\sum_{m\le T}e_T(m)b_m(u,v)
    ={}& C(\operatorname{cont}u,\operatorname{cont}v)
                    \mathbf1_{u,v\ {\rm split}}\\
       &+O_{F,S}\big(T^{-1/4}\|u\|^6\|v\|^6\big).               \tag{15}
 \end{split}
```
Let $`\chi_u`$ be identically one when $`F(u)`$ is a square including zero, and otherwise the primitive quadratic character of the squareclass of $`F(u)`$. Its conductor $`f_u`$ satisfies $`f_u\ll_F\|u\|^4`$, including the trivial case $`f_u=1`$. Make the corresponding definitions for $`v`$. In the following Euler products put $`B_p=1`$ on $`S`$. For $`x=p^{-z}`$,
```math
\sum_{m\ge1}\frac{b_m(u,v)}{m^z}
      =\frac{L(z,\chi_u)L(z,\chi_v)}{\zeta(z)}H(z),\qquad
  H_p(z)=\frac{(1+(B_p-1)x)(1-\chi_u(p)x)(1-\chi_v(p)x)}
                    {(1-x)^2}.                                  \tag{16}
```
These identities hold absolutely for $`\Re z>1`$, since at fixed $`u,v`$ the $`B_p`$ are bounded. The coefficients $`h(n)`$ of $`H`$ satisfy
```math
\sum_n\frac{|h(n)|}{n^{3/4}}\ll_{F,S}(\|u\|\|v\|)^2.      \tag{17}
```
Indeed, away from $`S`$, the determinant and the prime factors of the **nonzero** values $`F(u),F(v)`$, one has
$`B_p=\chi_u(p)+\chi_v(p)-1+O(p^{-1/2})`$ by (2) and Hasse. Thus the local absolute norm at $`3/4`$ is $`1+O(p^{-5/4}+p^{-3/2})`$. At primes away from the determinant but dividing the nonzero values it is $`1+O(p^{-3/4})`$ since $`|B_p|\le5`$. The product of these norms is $`O_F((\|u\|\|v\|)^{1/2})`$, by bounding each large-prime factor by $`p^{1/8}`$. At primes of the determinant use $`|B_p|\le p^2`$, so the norm is $`O(p^{5/4})`$, bounded by $`p^{3/2}`$ for large primes. Their product is $`O(|[u,v]|^{3/2})`$, proving (17).

Let $`A(y)=\sum_{ij\le y}\chi_u(i)\chi_v(j)`$. For all $`y>0`$,
```math
A(y)-2A(y/2)=y(\log2)\mathbf1_{\chi_u=\chi_v=1}
                  +O((f_u+f_v)y^{3/4}).                          \tag{18}
```
For $`y\ge2`$ the hyperbola method gives $`A(y)=y\log y+(2\gamma-1)y+O(\sqrt y)`$ with both characters principal. If only one character is nonprincipal it gives $`yL(1,\chi)+O(f_\chi\sqrt y)`$, using the bound $`f_\chi`$ for all partial sums and summing the reciprocal tail by parts. With both nonprincipal, summing each half using one bounded partial sum gives $`O((f_u+f_v)\sqrt y)`$, including the overlap by bounding the other sum trivially. Below 2 the estimate in (18) is immediate. The subtraction eliminates the linear terms, including the entire main term with exactly one nonprincipal character.

Convolution with the constant function one on the left of (16) cancels its zeta denominator. Taking the difference of summatory functions at $`T`$ and $`T/2`$ with multiplier two gives precisely $`\sum_m e_T(m)b_m`$, equal to $`\sum_n h(n)(A(T/n)-2A(T/(2n)))`$. Equations (17) and (18) bound the error in (15). With both characters principal, $`H_p(1)=1+(B_p-1)/p`$, giving the asserted content factor by (3).

### Fourier inversion and truncation

For each $`m`$, the same calculation as in (5) gives
```math
\sum_{u,v} b_m(u,v)\Phi(u/Y,v/Z)
    =\frac{(YZ)^2}{N(q(m))}
       \sum_{(h,k)\in\mathcal B_{q(m)}}\widehat\Phi(Yh/q(m),Zk/q(m)).
```
Consequently (15) gives $`V_T=\sum C(a,b)\mathcal R(Y/a,Z/b)+O(T^{-1/4}(YZ)^8)`$. Here the elementary two-dimensional bound
```math
\sum_{u\ne0}\|u\|^6(1+\|u\|/Y)^{-12}\ll Y^8
```
holds also for $`Y<1`$. Inserting the inverse $`D`$ is allowed since
$`\sum |D(a,b)|(ab)^{-7}<\infty`$, by the geometric argument after (8) and $`\zeta(6)^2-1<1`$. The main function $`\sum C(a,b)\mathcal R(Y/a,Z/b)`$ is $`O((YZ)^8)`$ by the same bound applied to the limiting entries in (15). Hence truncating its inverse to $`a,b\le T`$ costs $`O(T^{-1}(YZ)^8)`$. This proves (14).

## 6. A single growing scale

Let $`v_r=\pi^{r/2}/\Gamma(1+r/2)`$ be the volume of the Euclidean unit ball in dimension $`r`$. Take $`X\to\infty`$ and set $`T=X^{68}`$. With the choice of $`L`$ in §4, one has
```math
\boxed{\displaystyle
  \lim_{X\to\infty}\frac1{(\log X)^r}
     \int_1^X\!\int_1^X \sum_{a,b\le T}D(a,b)V_T(Y/a,Z/b)
                              \frac{dY}{Y}\frac{dZ}{Z}
     = I_L\,v_r^2\,\frac{d^2}{R_E}.}                             \tag{19}
```
All sums in the integral are finite, with bounds on the indices uniform in its compact integration domain. The integrated error in (14) is $`O(X^{-1})`$.

To check the limiting sharp cutoff in the two scale integrals, put $`U=\log X`$ and $`l_u=\log\|Lu\|`$. The count of signed primitive split columns with $`l_u\le t`$ is asymptotic to $`d v_r t^{r/2}/\sqrt{R_E}`$, and their directions converge in probability distribution to $`L_*\mu`$. Both assertions follow as in §4 using lattice balls instead of Gaussians. Translation by a fixed vector changes such balls by a relative $`o(1)`$ of the count. The bounded height error has the same property by squeezing between two balls.

In logarithmic radial coordinates $`x,y`$, the integrand $`\Phi_0(e^xU_1,e^yU_2)`$ on any two unit directions is bounded by $`C\exp(-|x|-|y|)`$ by (9). The two scale integrations run over $`[l_u-U,l_u]`$ and $`[l_v-U,l_v]`$. For $`\sqrt U\le l_u,l_v\le U-\sqrt U`$ their joint integral differs from (10) by $`O(e^{-\sqrt U})`$. Columns below $`\sqrt U`$ or in $`[U-\sqrt U,U+\sqrt U]`$ have count $`o(U^{r/2})`$. Above $`U+\sqrt U`$ the exponential bound summed in unit intervals gives total one-column weight $`o(U^{r/2})`$. Hence replacing the integrated kernel by (10) on $`l_u,l_v\le U`$, zero elsewhere, costs $`o(U^r)`$ in total. This proves (19).

The argument uses quadratic characters attached to each sampled value, with no assumption on zeros of their $`L`$-functions. It does not evaluate (19) through the Hasse–Weil function of $`E`$. The size of $`T`$ allows the elementary bounds on individual characters to be used even after summing over the columns.
