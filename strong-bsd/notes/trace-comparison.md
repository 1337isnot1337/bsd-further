# How far the Kummer comparison extends

> These proposed estimates use the analytic inputs of [the sign calculation](selmer-sign-trace.md). They concern the range of a limiting procedure, not an evaluation of the leading coefficient by the order of the Tate–Shafarevich group.

The normalization is that of [`selmer-sign-trace.md`](selmer-sign-trace.md). I take its hypotheses, including the uniform first moment of the twists. For the assertions about failure of convergence I also use (3) of [`kummer-critical.md`](kummer-critical.md). Section 5 below gives another way to obtain the reciprocal estimate used in that argument. The arithmetic equality in (11) of the sign note remains open.

Let $`r>0`$, and write $`h_n=|\mathrm{Ш}(E)[n]|`$ and
```math
B_E=\frac{C d^2}{\Omega^+ P_E R}.
```
Here $`d`$ counts the rational torsion, $`P_E`$ is the Tamagawa product, $`R`$ is the regulator of the full logarithmic $`x`$-height, $`\Omega^+`$ is the full real period and $`C=L^{(r)}(E,1)/r!`$. Write $`\mathcal I^l_{T,n}`$ for the sum in §4 of the sign note with
$`\kappa_n(P)=[l(m)]\kappa_n(Q)`$, where $`l`$ is any function on residue classes modulo $`n`$. The superscript $`m`$ denotes the original multiplier.

Assume that the smooth cutoff $`w`$ in that sum has compact support in $`(-1,1)`$, equals one near zero and satisfies
```math
\|w^{(j)}\|_\infty\le A^{1+j}(j!)^s,\qquad s>1.          \tag{1}
```
For fixed $`s`$ this is the Gevrey condition of order $`s`$. Then for each $`J>0`$ there is $`c_J>0`$ such that
```math
h_n\mathcal I^l_{T,n}=B_E+O_J(T^{-J})
       \quad\text{if}\quad n\le c_J\frac{\sqrt T}{(\log T)^s}.     \tag{2}
```
The constants can depend on the curve, the tests and the fixed analytic inputs. They are uniform in the scalar map, which may vary with $`n,T`$.

For each $`s>1`$ there is a single nonnegative cutoff satisfying (1) and, for every sufficiently large fixed $`D`$, a sequence $`n_i,T_i\to\infty`$ with
```math
i!\mid n_i,\qquad
 n_i\sim D\frac{\sqrt{T_i}}{(\log T_i)^s},\qquad
       h_{n_i}|\mathcal I^m_{T_i,n_i}|\ \longrightarrow\infty .     \tag{3}
```
In particular, with finite Sha the original sums diverge in magnitude on these sequences. The logarithmic exponent in (2) is sharp over this class of tests. No optimal multiplicative constant is claimed.

## 1. Contour estimate for all scalar maps

Put $`\lambda=T/n^2\ge1`$, $`\alpha=1/s`$, and
$`\widetilde w(v)=\int_{\mathbb R} w(y)e^{vy}\,dy`$.
Integration by parts $`j`$ times costs at most $`2A^{1+j}(j!)^s|v|^{-j}e^{\Re v}`$ for $`\Re v\ge0`$. Taking $`j`$ to be a small constant times $`|v|^\alpha`$, rounded down, gives
```math
|\widetilde w(v)|\ll \exp(\Re v-c|v|^\alpha).
```
Use the lattice $`\Lambda`$ of free rational points with the height norm and its Euclidean dual $`\Lambda^*`$. After the replacement (6) of the sign note and Poisson summation as in its §4, $`h_n\mathcal I^l_{T,n}`$ is
```math
\frac{Z_T M d^2 T^r}{P_E R}
 \int_{(1)}\frac{\widetilde w(v)}{v^r}
 \sum_{j\bmod n} F_{j,n}(v/T)
 \sum_{\substack{u,b\in\Lambda^*\\l(j)u+b\in n\Lambda^*}}
          \exp\left(-\frac{\pi^2\lambda(\|u\|^2+\|b\|^2)}{v}\right)
             \frac{dv}{2\pi i}                                      \tag{4}
```
up to an exponentially small error. Here $`M`$ is the model mass, $`Z_T\to\Omega^\sigma/\Omega^+`$ with error smaller than any inverse power, and $`F_{j,n}(z)`$ is the model Dirichlet series in the class $`j\bmod n`$. The replacement remains valid after multiplication by $`h_n`$ since $`h_n(a_n^\circ)^2/|\mathcal S_n|=a_n^\circ\le dn^r`$ in the notation there.

The pair $`(0,0)`$ gives $`B_E+O_J(T^{-J})`$ by summing the progressions and using the Taylor expansion of $`M F(z)/z^r`$ at zero. All positive-order terms vanish on integration since $`w`$ is constant near zero. For the rest of (4) take the path
```math
v=x(t)+it,\qquad x(t)=\min\{T,1+\delta(1+t^2)^{\alpha/2}\},
```
where $`\delta>0`$ is small. The integrand is holomorphic between the paths. On $`1\le\Re v\le T`$, (10) of the sign note bounds the progression factors by a polynomial in $`T,1+|t|`$ since $`n\le\sqrt T`$. The Gaussian sums obey a polynomial bound there as well. For fixed $`T`$, the horizontal ends go to zero by the transform estimate. On the new path $`|dv/dt|\ll1`$ and $`|\widetilde w(v)|\ll e^{-c_1(1+|t|)^\alpha}`$.

Write $`y=\Re(1/v)>0`$. The Gaussian sum off the origin is bounded by
```math
O_E\big((1+(\lambda y)^{-r})e^{-c_2\lambda y}\big).
```
This follows by reserving half the exponent for the positive minimum length and counting lattice points for the other half. On the uncapped part of the path $`y\gg(1+|t|)^{\alpha-2}`$, so
```math
(1+|t|)^\alpha+\lambda y\gg \lambda^{\alpha/2}.
```
Indeed one can split at $`1+|t|=\sqrt\lambda`$. On the capped part $`(1+|t|)^\alpha\gg T\ge\lambda`$ for large $`T`$. Half the transform decay still suffices to integrate any fixed polynomial in $`1+|t|`$. Thus for some $`B,c_3>0`$ the whole contribution off the origin is
```math
O(T^B e^{-c_3\lambda^{1/(2s)}}).
```
Choosing $`c_J`$ small enough proves (2).

## 2. The sign at small fixed ratios

Let $`W(x)=w(\|x\|^2)`$ on $`\mathbb R^{2r}`$ and write $`\widehat W(t)`$ for its radial Fourier transform with kernel $`e^{-2\pi i x\cdot y}`$. The function from the critical calculation is
```math
\mathcal H(\lambda)=\sum_{m\ge1}a(m)
            \sum_{u\in\Lambda^*\setminus\{0\}}
            \widehat W\big(\sqrt{\lambda(1+m^2)}\,\|u\|\big).
```
Here $`a(m)`$ are the coefficients of the mean polynomial $`F_p^*`$ in §2 of the sign note. The bound $`|a(m)|\ll_\epsilon m^{-1/2+\epsilon}`$ follows from those local factors. Put $`J_w=\int_{\mathbb R^r}w(\|y\|^2)\,dy`$. For $`0<\lambda\le1`$,
```math
\mathcal H(\lambda)=\sqrt R\,J_w\lambda^{-r/2}D_r
                   +O_\epsilon(\lambda^{-1/4-\epsilon}),\qquad
 D_r=\sum_{m\ge1}\frac{a(m)}{(1+m^2)^{r/2}}>0 .                    \tag{5}
```
In particular, every nonnegative test gives a strictly positive critical limit for all sufficiently small fixed $`\lambda>0`$.

The limiting constant also appears in §8 of the critical note. Here the error is useful, and the estimate in rank one avoids a finite product. To prove the expansion, sum over the first $`r`$ dual coordinates by Poisson summation. For $`x>0`$ below the minimum positive squared length of $`\Lambda`$, compact support gives exactly
```math
\sum_{u\ne0}\widehat W(\sqrt x\,\|u\|)
                 =\sqrt R\, x^{-r/2}J_w-\widehat W(0).
```
The covolume of $`\Lambda^*`$ is $`1/\sqrt R`$. The other $`r`$ coordinates in the Fourier transform are zero, giving the integral $`J_w`$ after inversion. For $`x`$ bounded away from zero the left side is $`O(x^{-r/2})`$ by rapid decay. Substitute $`x=\lambda(1+m^2)`$. The constant term summed up to $`m\asymp\lambda^{-1/2}`$ and the tail of the displayed main term each cost $`O_\epsilon(\lambda^{-1/4-\epsilon})`$.

For positivity observe that all $`m>1`$ in the support are at least 5. At primes $`p\nmid H`$, with the notation in the sign note,
```math
1\le c_p^*=\frac1{(1-1/p)(1+1/(pK_p))}\le(1-1/p)^{-1}
```
since $`K_p\ge(1+1/p)^{-1}`$. Hence $`0\le a(p^2)\le1/(p-1)`$ and
```math
|a(p)|\le \frac{2p^{-1/2}}{1-p^{-2}}
                 \le \frac{25}{12\sqrt p}<1 .
```
Thus $`|a(m)|\le1`$ and for $`r\ge2`$
```math
2^{r/2}D_r\ge 1-2\sum_{m\ge5}m^{-2}\ge\tfrac12.
```
For $`r=1`$ compare with the absolutely convergent Euler product
$`F(1)=\sum_m a(m)/m`$. For $`x_p=25p^{-3/2}/12`$, its factors are at least $`1-x_p`$. The sum of $`p^{-3/2}`$ over primes at least 5 is bounded by
```math
5^{-3/2}+7^{-3/2}+\tfrac13(5^{-1/2}+7^{-1/2})<0.420
```
by summing in the two progressions modulo 6 and integrating the tails. Since $`x_p<0.187`$, we get $`F(1)\ge\exp(-0.875/0.813)>0.34`$. Finally
```math
|D_1-F(1)|\le 1-1/\sqrt2+\tfrac12\sum_{m\ge5}m^{-3}<0.31 .
```
This finishes (5).

## 3. A uniform estimate when $`1\le\lambda\le n`$

For the genuine multiplier one has
```math
\frac{h_n}{T^r}\mathcal I^m_{T,n}=
       \frac{\Omega^\sigma M d^2}{\Omega^+\pi^r P_E R}\,
       \mathcal H(\lambda)+O_\epsilon(n^{-1/4+\epsilon}),
 \qquad T=\lambda n^2,\quad 1\le\lambda\le n.                       \tag{6}
```
This extends (1) of the critical note in the direction of increasing ratios. To check uniformity, return to (4) on $`\Re v=1`$. For $`|v|\le n^\eta`$, with $`0<\eta<1/8`$, one has $`n^{-3}\le\Re(v/T)`$ and $`|v/T|\le n^{-1}`$. This is exactly the range in (3) of the critical note. The tail in $`v`$ is negligible to all orders in $`1/n`$, since $`T\le n^3`$ and $`w`$ is smooth. At such $`v`$ truncate to $`\|u\|,\|b\|\le n^{2\eta}`$ with exponentially small error, using $`\lambda\Re(1/v)\ge |v|^{-2}`$.

The zero pair costs $`O(T^{-r})`$ after rescaling. For each remaining pair with a solution, $`u\ne0`$ and the number of residues $`j`$ is $`O_E(1+\|u\|)`$ by using one nonzero lattice coordinate. The Gaussian with this extra factor is absolutely summable with bound polynomial in $`1+|v|`$ uniformly for $`\lambda\ge1`$. The error from replacing $`F_{j,n}(v/T)`$ by $`a(j)j^{-v/T}`$ therefore has the order in (6), using representatives $`1\le j\le n`$. The representatives $`j>\sqrt n`$ cost the same by the coefficient bound. For the others $`ju+b\in n\Lambda^*`$ implies $`ju+b=0`$. Replacing $`j^{-v/T}`$ by one costs $`O(T^{-1}\log n)`$ after integration. The Gaussian permits extending the vectors and the integer slopes to their full ranges, with tails bounded uniformly by the same estimates. The Gaussian Fourier transform in dimension $`2r`$ now gives (6).

## 4. A lower bound on a sequence of ratios

Fix $`s>1`$, set $`p=1/(s-1)`$, choose $`0<a<b<1`$, and take
```math
L(x)=
       \begin{cases}\exp(-x^{-p})&x>0,\\0&x\le0,\end{cases}
       \qquad
       w(t)=\frac{L(b-|t|)}
           {L(b-|t|)+L(|t|-a)} .
```
This test satisfies (1). Indeed for $`x>0`$ use a complex disc of radius $`c_p x`$ small enough to have $`\Re z^{-p}\ge x^{-p}/2`$ there. Cauchy's bound and optimization of $`x^{-j}e^{-x^{-p}/2}`$ give the required Gevrey estimate for $`L`$. The denominator is bounded away from zero. The reciprocal preserves the estimate by the differentiated product rule, using $`{j\choose k}(k!)^s((j-k)!)^s\le(j!)^s`$ and enlarging the derivative constant to sum a geometric series. Near zero $`w`$ is constant.

There are $`A_0>0`$ and arbitrarily large $`\lambda`$ with
```math
|\mathcal H(\lambda)|\ge
                         e^{-A_0\lambda^{1/(2s)}}.                 \tag{7}
```
To prove this, write $`g(t)=\widehat W(t)`$. In $`\mathcal H(t^2)`$ the smallest multiplier of $`t`$ is $`d_0=\sqrt2\min_{u\ne0}\|u\|`$. Its coefficient $`N_0`$ is the positive number of shortest nonzero dual vectors since $`a(1)=1`$. All other multipliers exceed $`d_0`$ by a fixed gap. Grouping equal multipliers gives
```math
f(t):=N_0^{-1}\mathcal H((t/d_0)^2)
              =g(t)+\sum_\nu c_\nu g(\rho_\nu t),
   \qquad \inf_\nu\rho_\nu>1,\qquad
                \sum_\nu |c_\nu|\rho_\nu^{-B}<1
```
for sufficiently large $`B`$. The last inequality follows by absolute convergence for any sufficiently large exponent, lattice counting and then dominated convergence.

If (7) failed, $`e^{A t^{1/s}} f(t)`$ would be bounded on $`t\ge1`$ for every $`A>0`$. On a tail $`t\ge t_A`$ the operator $`K g(t)=\sum_\nu c_\nu g(\rho_\nu t)`$ has norm less than one in the supremum norm weighted by $`e^{A t^{1/s}}`$, because
```math
\sum_\nu |c_\nu|e^{-A(\rho_\nu^{1/s}-1)t_A^{1/s}}\to0
              \quad(t_A\to\infty).
```
Thus $`(1+K)^{-1}f`$ belongs to that weighted space on this tail. It must equal $`g`$ there. Both belong to the space weighted by $`t^B`$, where $`K`$ also has norm less than one and the solution is unique. Here $`g`$ is Schwartz. This proves the same decay for $`g`$ at every $`A`$.

By Fourier inversion this would give
```math
\|\partial_1^j W\|_\infty\le C_\epsilon
                                \epsilon^j(j!)^s
                       \quad\text{for every }\epsilon>0.
```
Indeed integrate $`(2\pi t)^j e^{-A t^{1/s}}`$ against the radial measure. The resulting factor is a constant times $`(2\pi)^j A^{-s(j+2r)}\Gamma(s(j+2r))`$, so Stirling and a large enough $`A`$ suffice. Since $`W`$ vanishes to infinite order at $`\sqrt b\,e_1`$, Taylor's inequality on the axis yields
```math
|W((\sqrt b-x)e_1)|\le C_\epsilon
                            (\epsilon x)^j(j!)^{s-1}
                \qquad(x>0).
```
Take $`j=\lfloor(2\epsilon x)^{-p}\rfloor`$ and use $`j!\le j^j`$. By making $`\epsilon`$ arbitrarily small the bound would be $`O_D(e^{-D x^{-p}})`$ for every $`D>0`$ as $`x\downarrow0`$. But $`b-(\sqrt b-x)^2\ge\sqrt b\,x`$ for small $`x>0`$, and the defining fraction gives a lower bound $`\tfrac12 e^{-b^{-p/2}x^{-p}}`$. This contradiction proves (7).

Finally take $`\lambda_i`$ from (7) tending to infinity so fast that $`\log(i!)=o(\lambda_i^{1/(2s)})`$. For $`L_0>4A_0`$, let $`n_i`$ be $`e^{L_0\lambda_i^{1/(2s)}}`$ rounded up to a multiple of $`i!`$, and put $`T_i=\lambda_i n_i^2`$. Then $`1\le\lambda_i\le n_i`$ eventually. Choosing $`\epsilon>0`$ with $`(1/4-\epsilon)L_0>A_0`$ makes the error in (6) negligible compared with (7). Since $`M>0`$, this proves the divergence in (3), with $`D=(2L_0)^s`$. The large terms arise from the nonzero dual vectors in (4), independently of the order of Sha.

## 5. The reciprocal estimate from Rankin–Selberg products

Only even $`\xi=\chi^2`$ are needed in (8) of the critical note. The following argument for those characters uses twists of the ordinary Rankin–Selberg product in place of the symmetric fourth power. The implied constants can be ineffective.

Here are the analytic hypotheses for this argument. For an even character $`\psi`$ put
```math
\mathscr R_\psi(s)=
        L^{H}(s,f\times f\otimes\psi)
```
in unitary normalization, with Euler factors set to one where the character is zero. At good primes the log coefficient at $`p^k`$, before the factor $`p^{-ks}`$, is
```math
\frac{(\alpha_p^k+\overline{\alpha_p}^{\,k})^2}{k}
                           \psi(p)^k,\qquad |\alpha_p|=1 .
```
We use the following Rankin–Selberg inputs for the fixed form $`f`$.

* For primitive even characters the product is holomorphic on $`\Re s>0`$ apart from a simple pole with positive residue at 1 for the trivial character. In the usual pole criterion a nontrivial twist giving a pole would have to be a self-twist. The possible nontrivial self-twist of a holomorphic weight-two newform is the odd quadratic character of its imaginary quadratic CM field.
* On $`1/2\le\Re s\le2`$, after clearing the pole if present, there is polynomial growth in the modulus and $`2+|\Im s|`$, with a fixed exponent. We also use the fixed nonzero value at 1 of the symmetric square.

These are inputs, as are modularity and the local parameter bounds. Extra omissions for an imprimitive character of modulus dividing $`n`$ preserve these hypotheses. On $`\Re s\ge1`$ they and their inverses cost powers of $`\log(2n)`$ by comparison with $`\prod_{p\le n}(1-1/p)^{-4}`$.

For any even nonprincipal character of modulus dividing $`n`$, the product and its derivative are $`O((\log(2n))^B)`$ on $`|s-1|\le 1/\log(2n)`$ for large $`n`$ and a fixed $`B`$. To see this use the strip from $`1/2`$ to $`1+2/\log(2n)`$. On the right the absolute product costs a power of $`\log(2n)`$, and on the left the assumed polynomial bound suffices. Divide by a large fixed power of $`2+s`$, then apply the three-lines theorem. At bounded height and distance $`O(1/\log(2n))`$ from the right edge the polynomial factor costs $`O(1)`$ after interpolation. Cauchy's estimate on discs of radius $`1/(2\log(2n))`$ gives the derivative bound.

For nonreal even $`\xi`$ of modulus $`q\mid n`$, and real $`\sigma_0>1`$,
```math
\mathscr R_1(\sigma_0)^3
       |\mathscr R_\xi(\sigma_0)|^4
       |\mathscr R_{\xi^2}(\sigma_0)|\ \ge 1 .
```
Here $`1`$ denotes the trivial character of conductor one. The assertion follows from the nonnegative log coefficients by $`3+4\cos t+\cos(2t)=2(1+\cos t)^2`$. At a prime of $`q`$ only the first product contributes. Since $`\xi^2`$ is nonprincipal, taking $`\sigma_0=1+\delta`$, $`\delta=(\log(2n))^{-A}`$, gives
```math
|\mathscr R_\xi(1+\delta)|
             \gg\delta^{3/4}(\log(2n))^{-B/4}.
```
For $`A>5B+4`$ the derivative bound permits moving to $`1+2z`$ for $`|z|\le n^{-\nu}`$ with any fixed $`\nu>0`$. Indeed $`(\delta+2n^{-\nu})(\log(2n))^B`$ is of smaller order than the lower bound.

For a nontrivial primitive even real character $`\xi`$ we next prove
```math
\mathscr R_\xi(1)\gg_\epsilon q^{-\epsilon},
                         \qquad q=\operatorname{cond}(\xi).        \tag{8}
```
First this value is positive for each fixed $`\xi`$. Otherwise the product $`\mathscr R_1\mathscr R_\xi`$ is holomorphic throughout $`\Re s>0`$, with a Dirichlet series having nonnegative coefficients. Its abscissa of convergence is at least $`1/4`$. Indeed for each good prime outside $`Hq`$, at least one of $`|\alpha_p^2+\overline\alpha_p^{\,2}|`$ and $`|\alpha_p^4+\overline\alpha_p^{\,4}|`$ is at least one by the double-angle formula. The log coefficient at $`p^2`$ or $`p^4`$ is therefore at least $`1/2`$, giving divergence at $`1/4`$. This contradicts Landau's theorem on the real singularity for nonnegative Dirichlet series. Positivity follows by taking the limit from the right.

Fix a small $`\delta_0<1/4`$. If there is no real zero of any such primitive product in $`(1-\delta_0,1)`$, take $`\beta`$ in that interval close enough to one that $`\mathscr R_1(\beta)<0`$, and use $`P=\mathscr R_1\mathscr R_\xi`$. Then $`P(\beta)<0`$. Otherwise fix one such zero $`\beta`$ of $`\mathscr R_{\xi_0}`$. For $`\xi\ne\xi_0`$ use
```math
P=\mathscr R_1\mathscr R_{\xi_0}
                         \mathscr R_\xi\mathscr R_{\xi_0\xi},
```
where the product character retains zeros at the primes of both conductors. It is nonprincipal. Now $`P(\beta)=0`$, and the one fixed character $`\xi_0`$ was already dealt with. In both cases $`P`$ has nonnegative Dirichlet coefficients $`b_m`$ with $`b_1=1`$, since the local multipliers in its logarithm are $`1+\xi(p)^k`$ or $`(1+\xi(p)^k)(1+\xi_0(p)^k)`$.

For $`X\ge2`$, Mellin inversion and a shift to $`\Re s=1/2-\beta`$ in $`P(\beta+s)\Gamma(s)X^s`$ give
```math
\tfrac12\le\sum_m b_m m^{-\beta}e^{-m/X}
      =\Gamma(1-\beta)X^{1-\beta}\operatorname{Res}_{s=1}P(s)
             +P(\beta)+O_{\xi_0}(q^{C_0} X^{1/2-\beta}).
```
The exponent $`C_0`$ can be chosen independently of $`\delta_0,\beta,\xi_0`$, by the polynomial input for at most four factors. The residue is bounded above by $`O_{\xi_0}(\mathscr R_\xi(1)(\log(2q))^B)`$. Take $`X=q^{4C_0+8}`$ and initially choose $`\delta_0<\epsilon/(8C_0+16)`$. The shifted error tends to zero and $`P(\beta)\le0`$, proving (8) for large $`q`$. The finitely many other cases follow from positivity. The possible choice of $`\xi_0`$ explains the ineffectivity.

Passing to imprimitive real characters and moving to $`1+2z`$ costs at most a smaller initial choice of $`\epsilon`$, by the local omissions and the derivative estimate. For all nonprincipal even characters the factorization
```math
\mathscr R_\xi(s)=L^{Hq}(s,\xi)\,
                   L^{Hq}(s,\operatorname{Sym}^2 f\otimes\xi)
```
now gives
```math
\left|L^{Hq}(1+2z,\operatorname{Sym}^2 f\otimes\xi)^{-1}\right|
                 \ll_{\epsilon,\nu} n^\epsilon,\qquad
     |z|\le n^{-\nu},\quad \Re z>0,
```
for sufficiently large $`n`$. The numerator $`L^{Hq}(1+2z,\xi)`$ in this reciprocal is $`O_E(\log(2n))`$ by partial summation and periodicity. For principal $`\xi`$ use the fixed nonzero symmetric-square value and bound the inverse of the omitted product as before. This supplies the needed even-character case of the critical estimate under the stated Rankin–Selberg hypotheses.

The scope of the calculation is limited by the identity $`h_n(a_n^\circ)^2/|\mathcal S_n|=a_n^\circ`$. In every displayed asymptotic for $`h_n\mathcal I^l_{T,n}`$, the order of the finite Sha subgroup has cancelled exactly. The transition of the nonzero dual vectors cannot by itself give $`B_E=\#\mathrm{Ш}(E)`$.

## 6. At one exact boundary every real limit occurs

There is a more precise version of (3) for a different, explicitly chosen cutoff. Fix $`s>1`$ and put
```math
\alpha=1/s,\quad p=1/(s-1),\quad
 \theta=\frac{\pi}{2(p+1)},\quad
 c=(p+1)p^{-\alpha}\sin\theta,\quad
 \mu=c(2\pi)^\alpha.
```
Let $`\ell`$ be the shortest positive length of $`\Lambda^*`$, let $`N_0`$ count the vectors of length $`\ell`$, and set
```math
d_0=\sqrt2\,\ell,\qquad D_0=d_0(\mu/r)^s.
```
Choose $`0<a<b<1`$ and $`B>(b/a)^p`$. For example take $`a=1/4,\ b=1/2,\ B=3^p`$. Use
```math
\varphi(y)=
 \begin{cases}\exp(-(b-y)^{-p}-B(y-a)^{-p})&a<y<b,\\
               0&\text{otherwise},\end{cases}
 \quad U=\int_a^b\varphi(y)\,dy,\qquad
 w(t)=U^{-1}\int_a^b\varphi(y)\mathbf1_{|t|\le y^2}\,dy .
```
This fixed test is nonnegative, equals one near zero and satisfies (1). The derivative bound for $`\varphi`$ follows as in §4. In each transition interval $`w`$ is a primitive composed with an analytic square root away from zero, which preserves (1) by the higher chain rule. Explicitly, for a derivative of order $`j`$ the terms with $`k`$ derivatives on the outer function are bounded in sum by $`C^{1+j}j!(k!)^{s-1}{j-1\choose k-1}`$, using Taylor coefficients of the inner function bounded by geometric powers. The sum has the asserted bound.

Consider the genuine multiplier and take $`n=i!`$. In the relation
```math
n\sim D\sqrt T/(\log T)^s                  \tag{9}
```
the following hold for this one cutoff.

* For $`0<D<D_0`$, every such sequence has $`h_n\mathcal I^m_{T,n}\to B_E`$.
* For $`D=D_0`$, every real number is a limit of $`h_n\mathcal I^m_{T,n}`$ along some such sequence.
* For $`D>D_0`$, there are such sequences with limits $`+\infty`$ and $`-\infty`$.

Under finite Sha the unscaled statistic at $`D=D_0`$ also admits every real limit since $`h_n`$ stabilizes. In particular a choice of parameters giving limit one at this boundary has no implication for the equality in (11) of the sign note.

### 6.1. Decay with the leading constant

Put $`\rho=d_0\sqrt\lambda`$. For every small $`\epsilon>0`$ and $`x\ge0`$,
```math
|\widetilde w(x+it)|\ll_\epsilon
       \exp\big(b^2 x-(c-\epsilon)(2b|t|)^\alpha\big).             \tag{10}
```
Indeed the transform is
```math
\frac1{Uv}\int_a^b \varphi(y)(e^{v y^2}-e^{-v y^2})\,dy,
                           \qquad v=x+it .
```
For $`t>0`$ deform the first integral into the upper half-plane. Use the two rays $`y=a+u e^{i\theta}`$ and $`y=b-u e^{-i\theta}`$ up to the same small length $`u_0`$, joined by a horizontal segment. In this region the powers have single-valued branches positive on the real interval. The end arcs vanish because $`\cos(p\theta)=\sin\theta>0`$. We may take $`0\le\Re(y^2)\le b^2`$ everywhere on the path. On the outer ray the real part of the exponent is bounded by
```math
b^2 x-\sin\theta\,(u^{-p}+2(b-u_0)t u).
```
The minimum of $`u^{-p}+hu`$ over positive $`u`$ is $`(p+1)p^{-\alpha}h^\alpha`$. Take $`u_0`$ sufficiently small. On the inner ray the saving is at least $`c B^{1/(p+1)}(2at)^\alpha`$, greater than $`c(2bt)^\alpha`$. The horizontal segment gives exponential decay in $`t`$. Use the reflected path for the second integral, and conjugation for $`t<0`$. For bounded $`|v|`$ use the original compact integral. This proves (10).

For any small $`\epsilon>0`$ choose a path as in §1 with
```math
\delta=\frac{\alpha c(2b)^\alpha}{2b^2}.
```
For every $`L\ge1`$, on the **uncapped** part of the path one has
```math
|\widetilde w(v) e^{-\pi^2 L^2/v}|
     \ll_\epsilon
         e^{-(\mu-\epsilon)L^\alpha-\gamma_\epsilon |t|^\alpha}
                        \quad(\gamma_\epsilon>0).                  \tag{11}
```
For bounded $`|t|`$ the Gaussian suffices. For large $`|t|`$ use $`x\sim\delta|t|^\alpha`$, $`\Re(1/v)\sim\delta|t|^{\alpha-2}`$ and (10). Up to arbitrarily small relative losses, the exponent saved is
```math
(1-\alpha/2)c(2b)^\alpha |t|^\alpha
          +\pi^2 L^2\delta |t|^{\alpha-2}.
```
It is minimized at $`|t|=\pi L/b`$, giving $`\mu L^\alpha`$. Reserve a small fraction of the first term to integrate the vertical tail. This proves (11) by starting with a sufficiently small loss in (10).

### 6.2. The shortest dual vectors

For any fixed $`D>0`$ in (9), one has $`\rho\asymp(\log T)^s`$. In this range
```math
\begin{split}
 h_n\mathcal I^m_{T,n}
   &= B_E+K_0 T^r\widehat W(\rho)+o(1)
         +o\big(T^r\rho^{-k_0}e^{-\mu\rho^\alpha}\big),\\
 K_0&=\frac{\Omega^\sigma M d^2 N_0}{\Omega^+\pi^r P_E R}>0,
                  \qquad k_0=r+\tfrac32-\tfrac\alpha2 .            \tag{12}
 \end{split}
```
Here and below $`W(x)=w(\|x\|^2)`$ uses the test of §6.

To verify (12), isolate the zero pair in (4) as before, and move the rest to the path of (11). The part $`|t|> n^\eta`$, $`0<\eta<1/8`$, costs less than any inverse power of $`n`$ by (10), even on the capped part, since $`b^2\delta<c(2b)^\alpha`$ and $`T`$ is polynomially bounded in $`n`$. On $`|t|\le n^\eta`$ there is no cap for large $`n`$. The progression estimate (3) of the critical note applies here too, since $`n^{-3}\le\Re(v/T)`$ and $`|v/T|\le n^{-1}`$.

For $`n`$ even the residue $`j=n`$ has $`F_{j,n}=0`$, since the support is odd. A pair with $`u=0`$, $`b'\ne0`$ in (4) requires $`b'\in n\Lambda^*`$, whose length is at least $`n\ell`$. Here $`b'`$ denotes the second dual vector to distinguish it from the endpoint $`b`$. If $`b'=0`$, $`u\ne0`$ and $`u`$ is primitive, the only residue is $`n`$. A nonprimitive $`u`$ has length at least $`2\ell`$. With both vectors nonzero, the shortest possible joint length is $`d_0`$, achieved only if both are shortest vectors. There are finitely many such pairs. For large $`n`$ the congruence $`ju+b'\in n\Lambda^*`$ forces each two-by-two minor of their lattice coordinates to be zero, since it is bounded and divisible by $`n`$. The vectors thus differ by a sign. By primitivity $`b'=-u`$ gives precisely $`j=1`$, while $`b'=u`$ gives $`j=n-1`$.

Consequently $`N_0`$ pairs carry the factor $`F_{1,n}=1+O_\epsilon(n^{-1/4+\epsilon})`$, and the other $`N_0`$ pairs have $`F_{n-1,n}=O_\epsilon(n^{-1/4+\epsilon})`$. Integrating the ones gives $`\pi^{-r}\widehat W(\rho)`$ per pair, by moving back and using the Gaussian Fourier transform. By (11) the errors, apart from the factor $`O(T^r)`$, cost
$`O_\epsilon(n^{-1/4+\epsilon}e^{-(\mu-\epsilon)\rho^\alpha})`$.
Every remaining joint length is at least $`d_1>d_0`$ by discreteness. For $`u\ne0`$ the number of possible residues is $`O_E(1+\|u\|)`$, and the progression factors are uniformly bounded on the truncated path. Apply (11) with $`L=\sqrt\lambda\,(\|u\|^2+\|b'\|^2)^{1/2}`$, and sum by lattice counting. These pairs cost $`O(e^{-(\mu+c_1)\rho^\alpha})`$ for some $`c_1>0`$ by taking $`\epsilon`$ small. For $`u=0`$ even the factor $`n`$ counting all residues is absorbed by the length lower bound $`n\ell`$. Finally $`\rho^\alpha=O_D(\log n)`$, so for sufficiently small fixed $`\epsilon`$ the first error also has the little-oh required in (12). This proves (12).

### 6.3. The oscillation and the choice of $`T`$

For constants $`K_1>0`$, $`\nu=\mu\cot\theta`$ and $`\gamma=\pi r/2+\pi/4+\theta+p\theta/2`$,
```math
\widehat W(\rho)=K_1 \rho^{-k_0} e^{-\mu\rho^\alpha}
        \big(\cos(2\pi b\rho-\nu\rho^\alpha-\gamma)+o(1)\big).
                                                                    \tag{13}
```
Indeed Fourier transformation of a ball in $`2r`$ dimensions gives
```math
\widehat W(\rho)=\frac{\rho^{-r}}U
         \int_a^b \varphi(y)y^r J_r(2\pi\rho y)\,dy .
```
Replace the Bessel function $`J_r`$ by the real part of the Hankel function $`H_r^{(1)}`$ on the real interval, and deform the complex integral to the same upper path as in §6.1. Use the classical large-argument expansion
```math
H_r^{(1)}(\omega y)
   =\left(\frac2{\pi\omega y}\right)^{1/2}
          e^{i(\omega y-\pi r/2-\pi/4)}(1+O(1/\omega)),
                    \qquad\omega=2\pi\rho .
```
It is uniform on the path, which lies in a closed sector of the right half-plane away from zero. The horizontal segment is exponentially small in $`\omega`$, and the inner ray costs a polynomial times $`e^{-c B^{1/(p+1)}\omega^\alpha}`$. Since $`B>1`$, both are negligible.

On the outer ray take $`y=b-u e^{-i\theta}`$, $`\zeta=e^{ip\theta}=i e^{-i\theta}`$. The rapidly varying part after $`e^{i\omega b}`$ is
```math
e^{-\zeta(u^{-p}+\omega u)} .
```
The differential with reversed integration bounds contributes $`e^{-i\theta}`$. Put $`u=u_* x`$ with $`u_*=(p/\omega)^{1/(p+1)}`$, $`V=\omega u_*`$. Then the phase in the negative exponential is $`\zeta V(x+x^{-p}/p)`$. The real function in parentheses has its unique minimum at 1 with second derivative $`p+1`$. The integral of the varying part against the remaining amplitude $`y^{r-1/2}\exp(-B(y-a)^{-p})(1+O(\omega^{-1}))`$ is
```math
b^{r-1/2} e^{-B(b-a)^{-p}}
       u_* \exp(-\zeta V(1+1/p))
             \sqrt{\frac{2\pi}{\zeta V(p+1)}}(1+o(1)).
```
The square root is the principal one. To justify the asymptotic, outside a fixed neighborhood of 1 the phase has a positive gap and the rescaled interval has polynomial length. Inside, scale $`x-1`$ by $`V^{-1/2}`$ and use the Gaussian bound from $`\Re\zeta>0`$ and Taylor's theorem. The amplitude tends to the displayed positive value there. Including $`\rho^{-r}\omega^{-1/2}`$ gives the stated power and phase. This proves (13).

Now $`\rho^\alpha\sim (d_0/D)^\alpha\log T`$ along (9). The envelope $`T^r\rho^{-k_0}e^{-\mu\rho^\alpha}`$ tends to zero for $`D<D_0`$ and to infinity for $`D>D_0`$. For the latter case take $`\rho\sim (d_0/D)(2\log n)^s`$, with $`T=(n\rho/d_0)^2`$. A bounded adjustment of $`\rho`$ sets the cosine to either sign since its phase derivative tends to $`2\pi b>0`$. This proves both divergence assertions.

At $`D=D_0`$, fix $`L>0`$. Choose $`\rho\to\infty`$ solving
```math
(n/d_0)^{2r}\rho^{2r-k_0}e^{-\mu\rho^\alpha}=L .
```
The left side decreases to zero on a fixed tail in $`\rho`$ and tends to infinity at its left endpoint as $`n\to\infty`$. The large solution satisfies $`\rho\sim (2r\log n/\mu)^s`$, giving (9) for $`D_0`$. A bounded adjustment to prescribe any fixed cosine changes the envelope by a factor $`1+o(1)`$, as its logarithmic derivative tends to zero. Equations (12) and (13) give all limits $`B_E+K_0K_1 L t`$, $`-1\le t\le1`$. Taking the union over $`L>0`$ completes the argument.
