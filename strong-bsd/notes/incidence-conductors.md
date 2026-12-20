# Two Fourier variables for the incidence kernel

Supplement to [`incidence-pair.md`](incidence-pair.md). The second incidence series admits commuting Fourier reflections when the two angular conductors are retained separately. The completion has a continuation through $`s=0`$ with a positive specialization given by local incidence measures. The original three-variable family is generically not preserved by either partial Fourier transform. The divisor reflection holds on the original specialization, with its support restriction.

The main further result is (28) in §§8–10. A squarefree sum of finite conductor cutoffs has a moving polar divisor encoding the inverse central coefficient of $`E`$. It continues jointly through the intersection with both height poles. Section 11 evaluates a small-height limit of the moving pole coefficient alone.

## 1. The angular coefficients

Use §§1, 4, 5 of the incidence note. Write $`a,b,s`$ for the original parameters, $`A,B`$ for two additional Mellin variables and $`\lambda=1/p,\ r=p^{1-s},\ z=p^{-s}`$ at $`p\notin S`$. The base parameters set $`u=a+b+s-2,\ Q=p^{1-u}`$, and the quantities $`M,M',h,e`$ in that note. The reverse parameters in $`V_{2-s}`$ use the same $`u`$. Set
```math
c=(1-z)h+e,\qquad d=(1+\lambda)(1-z)h
```
and use $`c',d'`$ for their values at $`2-s`$. Directly from (10) of that note,
```math
\begin{split}
  \mathcal V_p(k)&=\alpha_p+\beta_p\sum_{j=1}^k r^j,\\
 \alpha_p&=\frac{M'c-rM c'}{(1+\lambda)(1-r)(1-Q)},\\
 \beta_p&=\frac{M'd-M((r-1)c'+d')}{(1+\lambda)(1-r)(1-Q)}.
\end{split}                                                          \tag{1}
```
Indeed $`r^{k+1}V_{2-s}(k)=r c'+((r-1)c'+d')\sum_{j=1}^k r^j`$. For $`\Re s>1`$ use the limit at $`k=\infty`$.

Let $`P_i^v,P_j^w,\Delta_i^v,\Delta_j^w,\nu_p`$ be the conditional averages, exact depth projections and incidence measure in §4 of the incidence note. Thus $`\nu_p`$ has mass $`n_p/p`$, where $`n_p=p+1-a_p`$. Define
$`\mathcal W_{ij}=\Delta_i^v\Delta_j^w\mathcal V_p(v_p(F(v,w)))`$.
At $`l=\max(i,j)>0`$, and for the constant separately,
```math
\boxed{\begin{aligned}
  \mathcal W_{ij}
    &=\frac{\beta_p z^l}{(1+\lambda)^2(1-z)}
                                 \Delta_i^v\Delta_j^w\nu_p,\\
  \mathcal W_{00}
    &=\alpha_p+\frac{\beta_p z}{(1+\lambda)^2(1-z)}\,\frac{n_p}{p}.
\end{aligned}}                                                       \tag{2}
```
The density at simultaneous depth $`k\ge1`$ is
$`(1+\lambda)^2 p^k{\bf1}_{p^k\mid F}`$. Its exact projection at $`(i,j)`$ is the corresponding projection of $`\nu_p`$ for $`k\ge l`$, and zero for $`k<l`$. This proves (2) initially by geometric summation. It gives a distributional continuation on testing against locally constant functions. We have
$`\|\Delta_i^v\Delta_j^w\nu_p\|_\infty\le4(1+\lambda)^2p^l`$, by averaging the simultaneous density at level $`l`$.

**Bounds in the initial region.** For $`\Re a,\Re b>1,\ \sigma=\Re s>6`$, the constant coefficient differs from one by a summable error, locally uniformly, by (15) of the incidence note. The estimates there give
```math
\beta_p=O(1+p^{\sigma-3}),\qquad
                \frac{r\beta_p}{\lambda^2}\longrightarrow1
                           \quad(p\to\infty).                       \tag{3}
```
For the second assertion expand
```math
(r-1)c'+d'=(r-\lambda^2/r)h'+(r-1)e' .
```
Here $`h'=1+O(p^{-4}),\ e'=O(p^{-4})`$ by the same reversed series estimates, while $`M,M'\to1`$. This gives (3), including the loss $`p^{\sigma-3}`$ from the reverse term. For $`l>0`$ it follows that
```math
\|\mathcal W_{ij}\|_\infty
            \ll p^{-2}p^{-(\sigma-1)(l-1)}\le p^{-2l}.             \tag{4}
```
All these estimates are uniform on compact subsets.

## 2. Separating the conductors

Define local functions on vector pairs by
```math
D_{p,ij}=(1-p^{-2a})^{\mathbf1_{i=0}}
           (1-p^{-2b})^{\mathbf1_{j=0}}\mathcal W_{ij}.
```
In a variable of positive depth use the value on primitive representatives, extending by zero on vectors divisible by $`p`$. At depth zero the function is independent of that variable, including at zero. Thus these are functions modulo $`p^i,p^j`$ separately. For $`n,m`$ positive and prime to $`S`$, put
```math
D_{n,m}=\prod_{p\notin S}D_{p,v_p(n),v_p(m)} .
```
This includes the unused-prime factors $`D_{p,00}`$ without dividing by any of them. The Chinese remainder theorem and (4) give
```math
\|D_{n,m}\|_\infty\ll_\epsilon [n,m]^{-2+\epsilon},
                           \qquad [n,m]=\operatorname{lcm}(n,m).
```
For the determinant pairing in the first variable one has
```math
\sum_{v\bmod n} D_{n,m}(v,w)
                   \exp(2\pi i\det(v,y)/n)=n D_{n,m}(y,w),        \tag{5}
```
and likewise in the second variable with $`m`$. For depth $`i>0`$, summing over unit multiples of a primitive line gives
$`p^i{\bf1}_{p^i\mid\det(v,y)}-p^{i-1}{\bf1}_{p^{i-1}\mid\det(v,y)}`$.
Summation with an exact-depth function kills the second term by its zero mean on each preceding projective disk, or by its global zero mean at depth one. The first term also vanishes for $`p\mid y`$, and otherwise selects the direction of $`y`$. This proves (5) after CRT, since scalar unit twists preserve the directions.

Take a Schwartz test $`\Psi`$ on two copies of the real and $`S`$-adic vector spaces, even in each real pair and invariant under separate scalar units at finite places. Use partial determinant Fourier transforms $`\mathscr F_v,\mathscr F_w`$ with the measures and characters of [`pencil-reflection.md`](pencil-reflection.md). With $`U_S=\mathbb Z[1/p:p\in S]`$, define initially for $`\Re A,\Re B>1`$
```math
E_{n,m;\Psi}(A,B)=\frac14\int_0^\infty\int_0^\infty
   \sum_{\substack{v,w\in U_S^2\\v\ne0,\ w\ne0}}
       D_{n,m}(v,w)\Psi(\sqrt t\,v,\sqrt y\,w)
             t^A y^B\frac{dt}t\frac{dy}y .
```
The scalings apply only at infinity. The finite arguments are $`v,w`$. The quarter removes the two independent signs. Set
```math
\mathscr K_\Psi(A,B;a,b,s)=
          \sum_{(nm,S)=1} n^{A-a}m^{B-b} E_{n,m;\Psi}(A,B).        \tag{6}
```

**Theorem.** In the initial base region put
```math
\begin{split}
 d_A&=\max(\Re A,1,1-\Re A)-\Re a,\quad
 d_B=\max(\Re B,1,1-\Re B)-\Re b,\\
 d_*&=\max(d_A,d_B,d_A+d_B).
\end{split}
```
The continued terms of (6) converge normally for $`d_*<1`$ after removing possible simple poles in each of $`A,B`$ at zero and one. The two commuting identities are
```math
\boxed{\begin{aligned}
  \mathscr K_\Psi(A,B;a,b,s)
   &=\mathscr K_{\mathscr F_v\Psi}(1-A,B;a,b,s)\\
   &=\mathscr K_{\mathscr F_w\Psi}(A,1-B;a,b,s).
\end{aligned}}                                                       \tag{7}
```
In particular this gives a connected region containing $`A=a,B=b`$ and their individual or simultaneous reflections. The Fourier transforms act on the given test with its full parameter dependence.

**Proof.** For fixed second vector use (5) and Poisson summation as in (3) of the pencil note. The theta sum including the first origin changes by the factor $`1/(nt)`$ under $`t\mapsto1/(n^2 t)`$ and $`\Psi\mapsto\mathscr F_v\Psi`$. At the finite places the unit scalings by $`1/n`$ disappear by invariance. Removing the first origin adds the correction
```math
D_{n,m}(0,w)
       \left((nt)^{-1}(\mathscr F_v\Psi)(0,\sqrt y\,w)
                         -\Psi(0,\sqrt y\,w)\right).
```
It vanishes if $`n>1`$. Splitting at $`1/n`$, the two nonzero-vector integrals in $`t`$ run from $`1/n`$ to infinity, with exponents $`A,1-A`$ and multipliers $`1,n^{1-2A}`$, respectively. The origin terms integrate to
```math
D_{n,m}(0,w)n^{-A}\left(
          \frac{(\mathscr F_v\Psi)(0,\sqrt y\,w)}{A-1}
                       -\frac{\Psi(0,\sqrt y\,w)}{A}\right).
```
Do the same for the second variable. Restricting the first variable to zero respects (5) in the other variable. The transformations in the two variables commute on Schwartz space, including evaluations at zero in the other variable. Thus one obtains the two individual reflections for $`E_{n,m}`$ with multipliers $`n^{1-2A}`$ and $`m^{1-2B}`$. The powers in (6) absorb both.

The finite supports of the tests and all partial transforms restrict the vectors to fixed bounded-denominator lattices. A nonzero vector sum with its Schwartz weight is bounded in the first variable by $`O(t^{-1})`$ for $`t\le1`$ and by arbitrary inverse powers for $`t\ge1`$, after taking out the supremum of the coefficient. The same estimates multiply for a joint test by bounding its Schwartz seminorms in both variables. The two integrals for the first coordinate therefore cost
```math
O_\epsilon(n^{\max(0,1-\Re A,1-2\Re A)+\epsilon})
```
uniformly on compact sets. The origin correction with its poles cleared satisfies this bound since it occurs only for $`n=1`$. Apply the analogous bound for $`m`$. The powers in (6) leave $`n^{d_A}m^{d_B}\le[n,m]^{d_*}`$, by comparing exponents at each prime. At most $`\tau(L)^2`$ pairs have lcm $`L`$. The claimed convergence follows by (4).

## 3. Relation to the original series and the divisor reflection

At $`A=a,\ B=b`$, take the split tests in §3 of the pencil note in the two coordinates, with radial transforms $`\widetilde\psi_1,\widetilde\psi_2`$. One may also multiply by a smooth archimedean and locally constant exceptional angular function $`f(v,w)`$, separately invariant under the scalings there. Then
```math
\begin{split}
 \mathscr K_\Psi(a,b;a,b,s)
    &=\widetilde\psi_1(a)\widetilde\psi_2(b)\Bigg(
     \mathcal J_f(a,b,s)
   \\ &\quad+\prod_{p\notin S}\mathcal V_p(\infty)
       \sum_{P\in X(\mathbb Q)}
          \frac{\rho_1(x(P))\rho_2(y(P)) f(x(P),y(P))}
               {H_1(x(P))^a H_2(y(P))^b}\Bigg).
\end{split}                                                         \tag{8}
```
Indeed the finite tests at $`S`$ force integral vectors primitive there. In a coordinate of positive local angular depth the common divisor of the two vector entries must be prime to that place. In a coordinate of zero depth summing over the common divisor gives $`1/(1-p^{-2a})`$ or $`1/(1-p^{-2b})`$. This cancels exactly the factors used to define $`D_{p,ij}`$. Summing the angular depths gives $`\mathcal V_p(k)`$ by the uniformly convergent expansion (2), also at infinite valuation. Absolute convergence proved above justifies the interchanges. The two maps together embed $`X`$, so a rational incidence pair occurs once. The heights in the sum impose the same compact split cutoffs as in (12) of the incidence note.

For $`f`$ supported away from incidence at infinity and the exceptional places the extra sum vanishes. The divisor reflection (13) of the incidence note then acts on this specialization after dividing out the radial transforms, with the quotient interpreted via the right side of (8) at zeros. In fact at the finite valuations $`k`$, (11) of that note gives the multiplier
$`\prod_{p\notin S}p^{k(1-s)}=N(v,w)^{1-s}`$.
Transferring the two height powers to the shifted parameters leaves $`f\Delta^{1-s}`$. This also works with $`f=1`$ after explicitly removing the incidence term in (8), interpreting the reflected weighted sum as in the incidence note. The argument concerns the original specialization. Section 6 below explains the problem with extending it through the individual depth operations.

## 4. Normalization and continuation through zero

Take $`\Re a,\Re b`$ sufficiently large and $`-1/10<\sigma<7`$. In this strip one has
```math
\alpha_p=1+O(p^{-4}),\qquad
     \beta_p=1+\frac{\lambda^2(1+1/r)}{1+\lambda}+O(p^{-4}).       \tag{9}
```
In both estimates the errors go to zero for each fixed $`p`$ as the two real height exponents tend to infinity. To check this, use the small-$`q`$ series of [`q-hahn.md`](q-hahn.md) with the normalization $`h^*=D(\sqrt p)g/D`$ of [`global-reflections.md`](global-reflections.md). On any annulus $`p^{-C}\le|x|\le p^C`$ the explicit recurrence gives $`t_n\ll(10|q|)^n`$ once $`|q|`$ is sufficiently small. The finite products in $`P_n(x)`$ are bounded by $`O_C(p^C)`$, since all terms except possibly the first involve a positive power of $`q`$. The denominator products differ from one by $`O_C(|q|p^{2C})`$. Hence $`h^*=1+O(p^{-L})`$ for any prescribed $`L`$ on these annuli by increasing $`\Re a,\Re b`$, since $`q=p^{-2(a+b+s-2)}`$. The same holds for the reversed inputs and for $`e,e'`$ with leading value zero. For the latter the possible singularities at $`x=\pm1`$ are removable because the difference of $`h^*`$ vanishes there. Use Cauchy's estimate on circles of fixed small radius around these two points.

Replacing $`M,M'`$ by one, $`Q,e,e'`$ by zero and $`h,h'`$ by one in (1) now gives the two main terms of (9), since
```math
(1+\lambda)(1-\lambda r)-(r-\lambda^2/r)
          =(1-r)(1+\lambda+\lambda^2+\lambda^2/r).
```
All the errors before division by $`1-r`$ can be made smaller than any prescribed inverse power on $`p^{-6}\le |r|\le p^{11/10}`$, as $`r`$ and its inverse grow by at most fixed powers. At $`r=1`$ the two numerator differences in (1) vanish identically. The series depend holomorphically on $`r`$ there, since $`q=p^{-2(a+b-1)}r^2`$. A fixed circle about one gives the same bounds after division. This proves (9).

Let
```math
Q_p(z)=1-a_p z/p+z^2/p,\qquad
   L_p^\circ(z)=(1-z/p)(1-z^2/p)Q_p(z).
```
Replace $`D_{p,ij}`$ by
```math
D_{p,ij}^\circ=\frac{1-z}{L_p^\circ(z)}D_{p,ij},    \tag{10}
```
using (2) to cancel $`1-z`$ before specializing. Write $`\mathscr K^\circ`$ for (6) with the new coefficients. In the indicated strip $`L_p^\circ(z)`$ has no zeros, by the good-prime bound on the inverse roots. The Euler factors for $`(i,j)=(0,0)`$ now differ from one by a summable error. In detail, from (2) and (9),
```math
(1-z)\mathcal W_{00}
       =1-(a_p+1)z/p+O(p^{-3/2}|z|+p^{-3}).
```
The term $`\lambda^2/r`$ in $`\beta_p`$ is accompanied here by $`z`$, giving $`\lambda^3`$. Expanding $`L_p^\circ(z)`$ matches the displayed main term. All remaining errors are $`O(p^{-6/5})`$ on $`|z|\le p^{1/10}`$ by Hasse. The radial factors also satisfy this bound after subtracting one.

For $`l>0`$ the supremum of the normalized local term is
```math
\ll (1+p^{\sigma-3}) p^{(1-\sigma)l}
                 \ll p^{-\min(2,\sigma-1)l}.
```
Using the proof of (7), the same conductor series and both symmetries are therefore valid for
```math
-1/10<\sigma<7,\quad \Re a,\Re b\text{ sufficiently large},
                \qquad d_*<\min(1,\sigma-2).                       \tag{11}
```
The height poles at zero and one are understood as before. This gives a connected overlap with the initial domain for $`6<\sigma<7`$. With Euler factors at $`S`$ omitted, we obtain the continuation
```math
\boxed{\displaystyle
  \mathscr K_\Psi
     =\frac{\zeta^S(s)}
          {\zeta^S(1+s)\zeta^S(1+2s)L^S(E,1+s)}
                                      \mathscr K_\Psi^\circ .}     \tag{12}
```
This follows first where all Euler products converge by (10) and then by meromorphic continuation. Both the base triple and its divisor reflection can lie in (11), for example at $`-1/10<\sigma<21/10`$ with large height exponents and $`A,B`$ in a fixed bounded real strip. This assertion concerns domains of definition.

If $`r_E`$ is the analytic rank and $`C_E=L^{(r_E)}(E,1)/r_E!`$, the scalar in (12) as $`s\to0`$ is asymptotic to
```math
-\frac{s^{|S|+2-r_E}}{C_E}
           \prod_{p\in S}\frac{(\log p)L_p(E,1)}{(1-p^{-1})^2}.
```
This uses $`\zeta(0)=-1/2`$ and the simple pole at one. In particular the two separate factors $`\zeta^S(1+s)`$ and $`\zeta^S(1+2s)`$ both affect this specialization.

## 5. Local incidence measures and a finite-level limit

Set $`s=0`$, keeping $`\Re a,\Re b`$ sufficiently large. Write $`\bar\nu_p=\nu_p/(n_p/p)`$ for incidence probability and
```math
g_p=\frac{\beta_p(0)}{(1-p^{-2})^2},\qquad
        g=\prod_{p\notin S}g_p .
```
Here $`\beta_p(0)`$ means (1) at $`s=0`$. Formula (9) gives $`g_p=1+O(p^{-2})`$ and $`g_p\ne0`$ by taking the height exponents large enough. For real such exponents $`g_p>0`$. On primitive vectors (2) and (10) give the distributional identity in **every** depth
```math
\boxed{\displaystyle
    D_{p,ij}^\circ\big|_{s=0}
      =g_p(1-p^{-2a})^{\mathbf1_{i=0}}
           (1-p^{-2b})^{\mathbf1_{j=0}}
                    \Delta_i^v\Delta_j^w\bar\nu_p .}               \tag{13}
```
Indeed $`z=1`$ and $`Q_p(1)=n_p/p`$. The term $`(1-z)\alpha_p`$ disappears even in the mean. Pointwise multiplication by $`1-z`$ at any finite valuation would instead give zero.

For real $`1<A<a-2,\ 1<B<b-2`$, the normalized completed series at zero is strictly positive for nonnegative tests seeing a primitive rational direction pair on a positive set of radial parameters. Here take tests forcing primitivity at $`S`$ as in §3. To see this, after common-divisor summation the first-coordinate operator on $`\bar\nu_p`$ is
```math
c_A P_0+\sum_{i\ge1} x^i\Delta_i
    =(c_A-x)P_0+(1-x)\sum_{i\ge1}x^i P_i,\quad
      x=p^{A-a},\quad c_A=\frac{1-p^{-2a}}{1-p^{-2A}}\ge1.
```
Use the corresponding second-coordinate operator with $`y=p^{B-b}`$. All summands are positive operators and the joint density is bounded below by $`(c_A-x)(c_B-y)`$. The product of these lower bounds is positive. The series of densities converges uniformly at the good places by the bounds giving (11), also after the radial summations. Thus each permitted pair with positive test integral contributes positively. At $`A=B=1`$ the double residue comes solely from $`n=m=1`$, giving
```math
\operatorname{Res}_{A=1}\operatorname{Res}_{B=1}
             \mathscr K_\Psi^\circ(A,B;a,b,0)=
       \frac{\widehat\Psi(0)}4\,g
                   \prod_{p\notin S}(1-p^{-2a})(1-p^{-2b}).        \tag{14}
```
Here $`\widehat\Psi`$ is the full transform of a fixed test. In the limit $`a,b\to+\infty`$ the right side tends to
$`\widehat\Psi(0)\zeta^S(2)^3/(4\zeta^S(4))`$, by (9).

**Taking the original exponents at finite conductor cutoff.** For an integer $`L\ge1`$ prime to $`S`$, restrict (6) for the normalized coefficients to $`n\mid L,\ m\mid L`$, writing $`\mathscr K^{\circ,L}`$ for this finite sum. Identities (7) hold at every cutoff for all $`A,B`$ by the continued individual terms. In particular take $`A=a,\ B=b`$ at $`s=0`$. This evaluation is outside (11) but each finite sum is defined. With the tests and $`f`$ of §3 set
```math
W(v,w)=\rho_1(v)\rho_2(w) f(v,w)
                          H_1(v)^{-a}H_2(w)^{-b},\qquad
  c_L=\prod_{p^j\parallel L}
                  \frac{(1+p^{-1})^2p^j}{n_p/p}.
```
Then summing (13) in the rectangle $`0\le i,j\le v_p(L)`$ after the common-divisor summation gives
```math
\boxed{\displaystyle
    \frac{\mathscr K^{\circ,L}_\Psi(a,b;a,b,0)}{g\,c_L}
       =\widetilde\psi_1(a)\widetilde\psi_2(b)
                      \sum_{L\mid F(v,w)}W(v,w).}                  \tag{15}
```
The sum is over separately primitive rational directions modulo the two signs. The rectangle of projections is the simultaneous conditional density $`P_{v_p(L)}^v P_{v_p(L)}^w\bar\nu_p`$ at $`p\mid L`$, and is the mean one elsewhere. This proves the formula, including the factors at primes with exponent zero.

For every fixed $`0<\tau<\min(\Re a-1,\Re b-1)`$, the right side of (15) is
```math
\widetilde\psi_1(a)\widetilde\psi_2(b)
           \sum_{P\in X(\mathbb Q)} W(x(P),y(P))+O(L^{-\tau}).     \tag{16}
```
Indeed on the compact split supports $`|F(v,w)|_\infty\ll H_1(v)H_2(w)`$. A nonzero multiple of $`L`$ therefore forces $`H_1H_2\gg L`$, and extracting $`(H_1H_2)^\tau`$ still leaves two absolutely convergent primitive height sums. By (7) this same normalized limit holds with either or both exponents reflected and the corresponding tests transformed. The normalization $`c_L`$ is independent of $`A,B`$. This is a limit of finite conductor sums. It does not assert an interchange of this cutoff limit with meromorphic continuation of the untruncated series at $`A=a,\ B=b,\ s=0`$.

## 6. An obstruction for functions of the incidence valuation

Use the projective angular Fourier transform of [`joint-reflections.md`](joint-reflections.md) §1. Homogeneous extension of degree $`-2a`$ in $`v`$ gives multiplier $`\xi^i`$ in positive depth $`i`$, where $`\xi=p^{1-2a}`$. In the second coordinate take $`\eta=p^{1-2b}`$. For a coordinate left unchanged put its multiplier base equal to one.

**Proposition.** At every sufficiently large good prime where the two branch divisors split completely, suppose a kernel has the form
```math
A_p(v_p(F(v,w)))+B_p(v)+C_p(w)
```
with integrable summands. Suppose its partial or simultaneous angular transform is of this same form with arbitrary new summands, up to an overall nonzero scalar. If $`A_p(k)`$ is nonconstant on $`k\ge1`$, then $`\xi=\eta=1`$. Values on $`F=0`$, a set of angular measure zero, play no role. The equality can be tested distributionally.

To prove the proposition, take $`i,j>0`$ and $`l=\max(i,j)`$. The corresponding component is
```math
b_l\,\Delta_i^v\Delta_j^w\nu_p,\qquad
      b_l=(1+\lambda)^{-2}
                 \sum_{k\ge l}p^{-k}(A_p(k)-A_p(k-1)).            \tag{17}
```
Indeed $`B_p,C_p`$ are killed by the mixed projection. For the first summand use the consecutive differences multiplying $`{\bf1}_{p^k\mid F}`$, as in (2). The expansion converges in $`L^1`$ since the measure of the shell $`v_p(F)=k`$ for $`k\ge1`$ equals $`(n_p/p)(1-\lambda)(1+\lambda)^{-2}p^{-k}`$, by smooth lifting. Nonconstancy on the indicated range implies $`b_l\ne0`$ for some $`l\ge2`$, by subtracting consecutive tails.

For every $`l\ge2`$ all three projections of $`\nu_p`$ at
```math
(l,l),\quad(l,l-1),\quad(l-1,l)              \tag{18}
```
are nonzero. Here are the local counts. Write $`M_{ij}=P_i^vP_j^w\nu_p`$.

* At an incidence point étale in both coordinates the density $`M_{ij}`$ for $`i,j\ge1`$ equals $`(1+\lambda)^2p^{\min(i,j)}`$, proving the assertion at $`(l,l)`$. Such a residue point exists by Hasse once $`n_p>8`$, since each projection has four geometric ramification points.
* At a ramification point of the first projection, use the coordinates $`v=w^2`$ of §4 of the incidence note. For $`l\ge4`$ take a point on this graph with $`v_p(w)=1`$. On the disk of depth $`j\ge2`$ about this $`w`$, the image measure is uniform on the disk of depth $`j+1`$ about $`v`$. Thus the four values $`M_{l,l-1},M_{l-1,l-1},M_{l,l-2},M_{l-1,l-2}`$, divided by $`(1+\lambda)^2`$, are respectively $`p^l,p^{l-1},p^{l-1},p^{l-1}`$. For $`l=3`$ the same list holds at the origin, since the congruence $`w^2\equiv0\bmod p^3`$ requires $`p^2\mid w`$.
* For $`l=2`$ at the same origin, $`M_{21}=(1+\lambda)^2p^2`$ and $`M_{11}=(1+\lambda)^2p`$. The branch value has a unique preimage modulo $`p`$. Therefore $`M_{20}=(1+\lambda)p`$ and $`M_{10}=1+\lambda`$, by counting the $`w`$-disk of depth one and dividing by the corresponding $`v`$-disk probability. The mixed difference is again nonzero.
* The second projection gives $`(l-1,l)`$ by the same counts in interchanged coordinates.

For an $`l\ge2`$ with $`b_l\ne0`$, (17) and (18) force $`\xi^l\eta^l,\xi^l\eta^{l-1},\xi^{l-1}\eta^l`$ to be equal, proving the proposition. This proof also covers meromorphic families at every regular parameter where the mixed components of both families are scalar multiples as in (17), with the scalar depending only on $`l`$ and some $`b_l\ne0`$ for $`l\ge2`$.

There are infinitely many primes splitting completely in the common splitting field, by Chebotarev. The coefficient in (2) is nonzero at every sufficiently large prime in the initial region, by (3). Thus a direct identity in this class for the family of (1) would force $`a=1/2`$ if the first coordinate is transformed, and $`b=1/2`$ if the second is transformed. Indeed the logarithms of two distinct primes have irrational ratio. Interchanging the two labels just permutes (18). The proposition leaves open symmetries allowing genuinely two-variable angular corrections. In particular it permits the operator relations on changing tests in [`incidence-braid.md`](incidence-braid.md).

**Fixing one of the arguments.** For a fixed rational $`w`$ with $`F_2(w)\ne0`$, the picture is different away from the finitely many primes dividing $`F_2(w)`$ and the exceptional set. Write $`\mu_w`$ for the sum of unit point masses at the $`1+\chi_p(F_2(w))`$ roots in the first projective line, with $`\chi_p`$ the quadratic character. Hensel lifting gives
```math
{\bf1}_{p^k\mid F(v,w)}=\frac{P_k^v\mu_w}{(1+\lambda)p^k},
                      \qquad k\ge1 .
```
Consequently the mean and the positive-depth components of (1) in $`v`$ are
```math
\alpha_p+\frac{\beta_p(1+\chi_p(F_2(w)))z}{(1+\lambda)(1-z)},
        \qquad
  \frac{\beta_p z^i}{(1+\lambda)(1-z)}\Delta_i^v\mu_w
                         \quad(i>0).
```
On the latter components the Fourier multiplier replaces $`z^i`$ by $`p^{-i(s+2a-1)}`$. This shift leaves a common scalar to match, a separate mean equation and additional conditions at the primes dividing $`F_2(w)`$. Those primes vary as the second coordinate varies.

## 7. Interchanging depth weights with the divisor identity

The two Fourier reflections commute by (7). Multiplication by $`r^{v_p(F)}`$ in the divisor identity involves the pair jointly. The following test rules out moving that multiplication unchanged through the separate depth weights, even with a scalar renormalization.

Fix a sufficiently large good prime and real $`1<s<3/2`$. Start with $`1<A,B`$ fixed and $`a,b`$ large positive. After summing the common divisors, the operator in the first variable is
```math
T_{A,a}=\frac{1-p^{-2a}}{1-p^{-2A}}P_0+
                              \sum_{i\ge1}p^{i(A-a)}\Delta_i
```
as in §5. The same computation applies at both $`s`$ and $`2-s`$ because both valuation kernels are locally integrable. Consider the shift
```math
(a',b',s')=(a+s-1,b+s-1,2-s),\qquad
        A'=A+s-1,\quad B'=B+s-1 .
```
It preserves the two conductor exponents $`A-a,B-b`$ and realizes the same change of height powers as the divisor identity. Even locally we do not have proportionality between
```math
T_{A,a}^v T_{B,b}^w\mathcal V_p(k;a,b,s)
       \quad\text{and}\quad
   r^k T_{A',a'}^v T_{B',b'}^w\mathcal V_p(k;a',b',s'),
                       \qquad k=v_p(F(v,w)),                     \tag{19}
```
for all sufficiently large $`a,b`$. To verify this, send $`a,b`$ to positive infinity. On each side the doubly averaged function before multiplication by $`r^k`$ converges uniformly to a strictly positive constant. Indeed (2) bounds the positive-depth terms before the conductor powers by $`O_p(p^{(1-\Re s)l})`$ and the analogous expression at $`s'`$. The conductor powers suppress these terms uniformly, including those with just one positive depth. The mean has a strictly positive limit by (2) and (9) since $`0<z,z'<1`$, and the radial multipliers have positive limits. Compare the ratios of the two values on shells $`k=1`$ and $`k=0`$, both of positive measure. They tend respectively to one for the first function and $`r\ne1`$ for the second. The scalar normalization in (10) has no effect on this distinction.

There is a separate integrability issue in the initial region. On reflecting $`s`$ with $`\Re s>6`$, the kernel at $`2-s`$ has growth of order $`p^{(\Re s-1)k}`$ as $`k\to\infty`$ at all sufficiently large primes. This follows from (1), (11) of the incidence note and $`\mathcal V_p(\infty)=1+o(1)`$ as $`p\to\infty`$. The shell masses in the proof of (17) exclude an absolutely convergent angular average of that reflected kernel. The finite-valuation identity used in (8) remains valid on the original weighted sum. It gives no termwise identity of the form (19) for the completed series, or identification of a continued untruncated value with the finite-level limit (16).

## 8. Two Dirichlet series of finite conductor sums

Continue to use $`s=0`$ and large $`\Re a,\Re b`$. All moduli below are prime to $`S`$. Remove the fixed nonzero factor $`g`$ in (13) and write
```math
\Phi_L(A,B)=g^{-1}\mathscr K^{\circ,L}_\Psi(A,B;a,b,0),\qquad
   \gamma_p=\frac{(1+p^{-1})^2}{n_p/p},\qquad c_{p^j}=\gamma_p p^j
            \quad(j\ge1).
```
The last quantity is the reciprocal of the density of incidence modulo $`p^j`$ in the pair of projective lines. The second arithmetic weight we use is
```math
b_L=\sum_{d\mid L}\mu(d)d\,\# X(\mathbb Z/(L/d)\mathbb Z)
       \quad\text{with the count at modulus one set to one}.
```
Smooth lifting and the Chinese remainder theorem give $`b_p=n_p-p=1-a_p`$, $`b_{p^j}=0`$ for $`j>1`$ and multiplicativity. Define
```math
\boxed{\displaystyle
 Z(t;A,B)=\frac1{\zeta^S(t)}\sum_L\frac{\Phi_L(A,B)}{L^t},
      \qquad
 U(t;A,B)=\sum_L\frac{b_L}{c_L}\frac{\Phi_L(A,B)}{L^t}.}            \tag{20}
```
The first series weights each conductor pair by $`[n,m]^{-t}`$ in (6) with its normalized factors and with $`g`$ removed. This follows by summing over the multiples of $`[n,m]`$. Both inherit the two Fourier reflections (7), with $`t`$ unchanged.

For precision, after clearing the height poles the proof of (7) gives
```math
\Phi_L(A,B)\ll_\epsilon L^{\max(0,1+d_*)+\epsilon}
```
on compact sets. Indeed (13) gives the bound $`O_\epsilon([n,m]^{1+\epsilon})`$ for the coefficient and all conductors divide $`L`$. Since $`b_L/c_L\ll_\epsilon L^{-1/2+\epsilon}`$, the defining sums in (20) converge normally for $`\Re t>\max(0,1+d_*)+1`$ and $`\Re t>\max(0,1+d_*)+1/2`$, respectively. The single lcm expansion for $`Z`$ gives normal convergence also for $`\Re t>2+d_*`$, using the bound by lcm directly.

Let $`\mathcal M=\widetilde\psi_1(a)\widetilde\psi_2(b)`$ and $`R=\sum_{P\in X(\mathbb Q)}W(x(P),y(P))`$. For the tests of §3, (15) gives
```math
\begin{aligned}
 Z(t;a,b)&=\mathcal M\left[
       R\frac{C(t)}{\zeta^S(t)}
        +\frac1{\zeta^S(t)}
          \sum_{F(v,w)\ne0}W(v,w)\sum_{L\mid F(v,w)}c_L L^{-t}\right],\\
 U(t;a,b)&=\mathcal M\left[
       R\,D(t)
        +\sum_{F(v,w)\ne0}W(v,w)\sum_{L\mid F(v,w)}b_L L^{-t}\right],
\end{aligned}                                                       \tag{21}
```
where $`C(t)=\sum c_L L^{-t}`$ and $`D(t)=\sum b_L L^{-t}`$. The off-incidence sums inside these formulas converge normally on $`\Re t>5/6`$. Indeed $`c_L\ll_\epsilon L^{1+\epsilon}`$, $`b_L\ll_\epsilon L^{1/2+\epsilon}`$ and $`|F|\ll H_1 H_2`$ on the supports. Even the larger divisor sum costs $`O_\epsilon(|F|^{1/6+\epsilon})`$, absorbed by the large height powers. This justifies (21) first by absolute convergence and then wherever the two Euler series continue.

### The inverse central coefficient

For the weight defined by point counts one obtains
```math
\boxed{\displaystyle
 D(t)=\prod_{p\notin S}(1+(1-a_p)p^{-t})
      =\frac{\zeta^S(t)}{\zeta^S(2t-1)L^S(E,t)}H_-(t),
           \qquad H_-(1)=1.}                                      \tag{22}
```
In fact put $`x=p^{-t}`$. The remaining local factor is
```math
H_{-,p}(t)=\frac{(1+(1-a_p)x)(1-x)}
                 {(1-px^2)(1-a_p x+p x^2)} .
```
The denominator is nonzero for $`\Re t>1/2`$. The numerator minus denominator equals
$`(a_p-1)x^2-pa_p x^3+p^2 x^4`$, so the product converges normally on $`\Re t>5/6`$. Each factor is one at $`x=1/p`$. In particular the zeta quotient tends to two at one, and for analytic rank $`r_E>0`$,
```math
\boxed{\displaystyle
     \lim_{t\to1}(t-1)^{r_E} U(t;a,b)=
       \frac{2\prod_{p\in S}L_p(E,1)}{C_E}\,\mathcal M R.}         \tag{23}
```
This gives a pole of exact order $`r_E`$ whenever $`\mathcal M R\ne0`$. For rank zero the off-incidence term also contributes to the value. Equation (23) includes no assumption about the equality of ranks or an Euler product at its convergence boundary.

### The direct central coefficient

For the lcm series,
```math
C(t)=\zeta^S(t-1)
          \prod_{p\notin S}\big(1+(\gamma_p-1)p^{1-t}\big).
```
First, the residue of $`Z(t;a,b)`$ at $`t=2`$ equals
```math
\frac{\mathcal M R\prod_{p\in S}(1-p^{-1})}{\zeta^S(2)}
        \prod_{p\notin S}\left(1+\frac{\gamma_p-1}{p}\right),
```
where the product converges absolutely to a strictly positive number. To continue to one, write $`S_2(t)`$ for the symmetric-square function in unitary normalization with factors at $`S`$ omitted. Its first logarithmic coefficient at a good prime is $`a_p^2/p-1`$. Use the classical Rankin–Selberg input that $`S_2(t)`$ is holomorphic and nonzero near one, as in [`twists.md`](twists.md) §2. In the half-plane $`\Re t>1`$ and a neighborhood of one we have the meromorphic factorization
```math
\frac{C(t)}{\zeta^S(t)}
  =\zeta^S(t-1)\zeta^S(t)L^S(E,t)
         \frac{S_2(t)}{S_2(2t-1)} H_+(t),\qquad
            H_+(1)=\zeta^S(2)^{-2}.                              \tag{24}
```
To verify it put $`A_p=a_p/p,\ \lambda=1/p,\ h=p^{1-t}`$. Then
$`\gamma_p-1=A_p+\lambda+A_p^2+O(p^{-3/2})`$. For sufficiently large primes the difference
```math
\begin{aligned}
 &\log(1+(\gamma_p-1)h)-\log L_p(E,t)\\
 &\qquad=2\lambda h+(A_p^2-\lambda)(h-h^2)
            +O\big(p^{-3/2}(|h|+|h|^2+|h|^3)\big)
\end{aligned}
```
follows by expansion through degree two. The terms displayed are precisely the first terms for $`\zeta_p(t)^2 S_{2,p}(t)/S_{2,p}(2t-1)`$. Their higher terms are $`O(p^{-2}(|h|^2+|h|^4))`$. The remaining product $`H_+`$ thus converges normally for $`\Re t>5/6`$, using the local quotients at the finitely many small primes. At $`t=1`$ its local factor is $`\gamma_p(1-p^{-1})^2/L_p(E,1)=(1-p^{-2})^2`$. This proves (24). In particular
```math
\frac{C(t)}{\zeta^S(t)}
  \sim-\frac{C_E(t-1)^{|S|+r_E-1}}{2\zeta^S(2)^2}
      \prod_{p\in S}\frac{(1-p^{-1})\log p}{L_p(E,1)} .            \tag{25}
```
The off-incidence term of $`Z`$ in (21) is $`O(t-1)`$ near one and must in general be subtracted before extracting (25). The pole in (23) separates the incidence contribution automatically when the rank is positive. The same Euler product (22) arises independently in the smoothed treatment of [`squarefree-theta.md`](squarefree-theta.md).

## 9. The moving pole of the squarefree series

For this section and the next, continue each $`\Phi_L`$ by (13) **after** removal of $`g`$. The resulting finite sum has coefficients at unused primes given by $`(1-p^{-2a})(1-p^{-2b})`$, with convergent product for $`\Re a,\Re b>1/2`$. At each used prime its coefficients are those in (13) without $`g_p`$, so the finite Fourier identities still hold. This continuation of the normalized finite sums requires no assertion about $`g`$ itself at small parameters.

Use the tests of §3, this time with finite height powers $`A,B`$, and set
```math
\begin{aligned}
 W_{A,B}(v,w)&=\rho_1(v)\rho_2(w)f(v,w) H_1(v)^{-A}H_2(w)^{-B},\\
 c_A&=\frac{1-p^{-2a}}{1-p^{-2A}},\quad
 c_B=\frac{1-p^{-2b}}{1-p^{-2B}},\quad
 X_p=p^{A-a}/c_A,\quad Y_p=p^{B-b}/c_B,\\
 \mathcal N&=\widetilde\psi_1(A)\widetilde\psi_2(B)
                  \prod_{p\notin S}c_A c_B,\qquad
 T=t+a+b-A-B .
 \end{aligned}
```
Here $`T`$ denotes the moving argument, independent of the earlier local notation. Write $`m_{ij}=P_i^v P_j^w\bar\nu_p`$. For squarefree $`L`$ and $`\Re A,\Re B>1`$, common-divisor summation as in (15) gives
```math
\Phi_L(A,B)=\mathcal N\sum_{v,w}W_{A,B}(v,w)
                           \prod_{p\mid L}K_p(v,w),
```
where
```math
\begin{aligned}
 K_p&=B_p+X_pY_p c_p{\bf1}_{p\mid F},\\
 B_p&=(1-X_p)(1-Y_p)+X_p(1-Y_p)m_{10}
                                +Y_p(1-X_p)m_{01}.
 \end{aligned}                                                     \tag{26}
```
Indeed the two depth operators after removing $`c_A c_B`$ are $`P_0+X_p\Delta_1,\ P_0+Y_p\Delta_1`$, and $`m_{11}=c_p{\bf1}_{p\mid F}`$. The two marginal densities are uniformly bounded because every fiber has at most two points and $`(p+1)/n_p`$ is bounded.

Put $`J_p=(b_p/c_p)p^{-t}K_p`$, $`J_L=\prod_{p\mid L}J_p`$ for squarefree $`L`$, and set $`J_L=0`$ otherwise. Work first in
```math
\Re A,\Re B>1,\qquad |A-a|, |B-b|<1/40,\qquad \Re t>39/40.
```
In this region (26) gives the uniform bounds
```math
\begin{aligned}
 J_p&=\sigma_p+\tau_p{\bf1}_{p\mid F},\qquad
 \sigma_p=O(p^{-7/5}),\qquad
 \tau_p=\frac{b_p p^{-T}}{c_Ac_B}=O(p^{-2/5}),\\
 J_p-b_pp^{-T}&=O(p^{-7/5})\quad\text{on incidence}.
 \end{aligned}                                                     \tag{27}
```
They also hold when $`\Re A,\Re B>39/40`$. For example $`|B_p|\ll p^{1/20}`$, $`b_p/c_p=O(p^{-1/2})`$ and $`\Re T>37/40`$. These bounds permit the following joint continuation near $`T=1`$,
```math
\boxed{\displaystyle
  U(t;A,B)=\mathcal N
          \left(D(T)\,\mathcal R+\mathcal O\right),}                \tag{28}
```
with
```math
\begin{aligned}
 \mathcal R&=\sum_{F(v,w)=0}W_{A,B}(v,w)
           \prod_{p\notin S}\frac{1+J_p(v,w)}{1+b_p p^{-T}},\\
 \mathcal O&=\sum_{F(v,w)\ne0} W_{A,B}(v,w)
                              \sum_L J_L(v,w).
 \end{aligned}
```
The denominator in the correction product is $`n_p/p>0`$ at $`T=1`$. The large-prime factors stay uniformly away from zero on the strip under consideration. For the finitely many others choose a neighborhood of the real ray $`T\ge1`$ avoiding their zeros, possible by positivity on that ray. Thus the correction product converges normally there by (27). For $`F\ne0`$, expansion of the product in (27) gives
$`\sum_L |J_L|\ll_\epsilon |F|^\epsilon`$ for any $`\epsilon>0`$. This proves normal convergence of $`\mathcal O`$ for $`\Re A,\Re B>1`$, choosing $`\epsilon`$ on compact subsets. Equation (28) follows first at large $`\Re t`$ by absolute convergence and then along the indicated continuation via (22).

On $`A=a,\ B=b`$, one has $`\mathcal R=R`$. Thus if $`r_E>0`$ and $`\mathcal M R\ne0`$, the polar divisor near that specialization is precisely
```math
t+a+b-A-B=1
```
with order $`r_E`$. Its leading coefficient is $`2\mathcal N\mathcal R\prod_{p\in S}L_p(E,1)/C_E`$, evaluated on the divisor. The reflected tests of (7) give the corresponding germs at either or both reflected heights by the linear substitutions there.

## 10. Joint continuation through the intersection with the height poles

**Claim.** The expression (28) continues jointly to a neighborhood of $`A=B=a=b=t=1`$. In the independent coordinates $`A,B,a,b,T`$, the incidence coefficient $`\mathcal N\mathcal R`$ is holomorphic there, and $`(A-1)(B-1)\mathcal N\mathcal O`$ is holomorphic there. Thus the coefficient of the double height pole has no pole in $`T`$. The claim concerns the normalized squarefree series in (20).

To prove the claim, use smooth dyadic partitions on the two real Euclidean norms with scales $`V,W`$ running through $`1,2,4,\ldots`$, and denote $`Y=VW`$. The scale-one function can be chosen as the same rescaling of a smooth function on $`(1/2,2)`$ as the other functions, since integral vectors have norm at least one. Factor the powers $`V^{2-2A}W^{2-2B}`$ out of each box. The remaining functional averages with normalizations $`V^{-2},W^{-2}`$ over primitive vectors, each modulo sign. The test in rescaled real vectors has fixed compact support, bounded smooth seminorms on compact parameter sets, and fixed levels at $`S`$. This uses degree two for $`H_i`$ and the support away from the branch directions. For fixed second vector, at most two primitive first directions are on incidence and conversely. Thus the normalized number of incidence pairs in a box is $`O(\max(V,W)^{-2})`$. By (27) this proves the asserted normal convergence of $`\mathcal R`$ also across the height poles.

For the off-incidence part, let $`P_V,P_W`$ denote these normalized primitive lattice averages and $`P_\infty^v,P_\infty^w`$ their main terms, real integration with primitive local distribution. We give details of the approximation used below. On test functions depending on the first vector modulo $`q`$ and smoothly on its rescaling, the error in the first variable is
```math
|P_V-P_\infty^v|\ll q^2 V^{-1/2}                           \tag{29}
```
in units of a bound for the rescaled function and its first derivatives, uniformly in all second arguments. To see this, sum over primitive residue classes modulo $`q`$ and impose the remaining primitivity by Möbius inversion over $`d\ll V`$ coprime to $`q`$. For each class and each $`d`$ the Riemann sum over the translated grid of mesh $`dq/V`$ differs from its area main term, before normalizing by $`V^2`$, by $`O(1+V/(dq))`$. This follows by comparing cell integrals with the value at the grid point for mesh at most one, and counting the bounded number of points otherwise. Summing over at most $`q^2`$ classes, and extending the absolutely convergent main term in $`d`$, gives (29), absorbing $`(\log(2V))/V`$ into $`O(V^{-1/2})`$. The main term in each class is real integration times
```math
\frac{1}{2q^2}\prod_{p\nmid q}(1-p^{-2})
```
including the sign convention. Thus the normalized angular probabilities at primes dividing $`q`$ are independent and uniform on projective lines whenever the finite tests depend only on directions there. Use $`q=L q_S`$ with $`q_S`$ fixed at the exceptional primes. The second variable satisfies the same estimate.

Absorb the smooth rescaled test and its exceptional factors into the following notation for averages of $`J_L`$. It is independent of $`V,W`$ in rescaled variables. Define
```math
\begin{aligned}
 M_{V,W}&=\sum_L P_VP_W({\bf1}_{F\ne0}J_L),\\
 M_{\infty,W}&=\sum_L P_\infty^vP_W J_L,\qquad
 M_{V,\infty}=\sum_L P_VP_\infty^w J_L,\qquad
 M_{\infty,\infty}=\sum_L P_\infty^vP_\infty^w J_L .
 \end{aligned}
```
The last three sums converge absolutely and uniformly. In either main term, with the other direction fixed, the probability of $`p\mid F`$ is at most $`2/(p+1)`$. Hence the averaged absolute local factor is $`O(p^{-7/5})`$ by (27), and summing over $`L>N`$ costs $`O(N^{-1/4})`$. For the first sum, on $`F\ne0`$ one has instead
```math
\sum_{L>N}|J_L|\le N^{-1/4}
   \prod_{p\notin S}\left(1+p^{1/4}|\sigma_p|
                     +p^{1/4}|\tau_p|{\bf1}_{p\mid F}\right)
             \ll_\epsilon N^{-1/4}|F|^\epsilon .                   \tag{30}
```
The factor outside the divisors of $`F`$ is summable by (27). Inside, use $`p^{1/4}|\tau_p|\ll p^{-3/20}`$. On a box $`|F|\ll Y^2`$.

Now form the difference
```math
R_{V,W}=M_{V,W}-M_{\infty,W}-M_{V,\infty}+M_{\infty,\infty}.
```
Take $`N=Y^{1/40}`$. For $`L>N`$ the preceding bounds save a fixed positive power of $`Y`$, using for example $`\epsilon=1/1000`$ in (30). For $`L\le N`$ restore the incidence pairs at a cost $`O(N\max(V,W)^{-2})`$ since $`\sup |J_L|\ll1`$ uniformly by (27). The resulting summand is a product of two difference operators. Apply (29) to the larger scale and use bounded total variation in the other coordinate. Its sum is $`O(N^3 Y^{-1/4})`$. Hence $`R_{V,W}=O(Y^{-\delta})`$ for some $`\delta>0`$. The same argument with just one difference and one main term, now splitting at $`W^{1/40}`$ or $`V^{1/40}`$, gives
```math
M_{\infty,W}-M_{\infty,\infty}=O(W^{-\delta}),\qquad
  M_{V,\infty}-M_{\infty,\infty}=O(V^{-\delta}).
```
All bounds hold for complex parameters in a fixed small neighborhood of the intersection. They also hold with $`\Re t`$ increased, locally uniformly.

Finally decompose $`M_{V,W}`$ as $`R_{V,W}`$, the two one-variable differences and the constant $`M_{\infty,\infty}`$. Upon restoring $`V^{2-2A}W^{2-2B}`$, each variable with decay gives normal convergence across its height pole. A variable absent from a term contributes the geometric sum $`1/(1-2^{2-2A})`$ or $`1/(1-2^{2-2B})`$. Each has only a simple pole near one. This proves the claim.

For example the double height residue of $`U`$, as a meromorphic germ in $`t,a,b`$, is
```math
\frac{\widehat\Psi(0)}4
         \prod_{p\notin S}\left[(1-p^{-2a})(1-p^{-2b})
                \left(1+\frac{b_p}{c_p}p^{-t}\right)\right],     \tag{31}
```
where the test is evaluated at $`A=B=1`$. Indeed for large $`\Re t`$ sum the finite-sum residues as in (14), then use the continuation just proved. The product converges normally near the intersection. The pole coefficient in (23) and the residue in (31) belong to distinct summands in (28). The continuation proves that these singularities coexist and gives no equality of their coefficients.

## 11. Continuing the pole coefficient by itself

Suppose $`r_E>0`$ and let $`\mathcal P(a,b)`$ be the coefficient of $`(t-1)^{-r_E}`$ in (23) on the diagonal $`A=a,\ B=b`$. If $`X(\mathbb Q)`$ is empty this coefficient vanishes. Otherwise choose a rational origin, let $`r>0`$ be the algebraic rank, $`d`$ the torsion order, and $`R_E`$ the determinant of the Gram matrix for the canonical logarithmic $`x`$-height $`h=2\widehat h`$ on the free lattice. The two ranks are kept separate. Let $`\mu`$ be Haar probability on the closure of $`X(\mathbb Q)`$ in the product at infinity and $`S`$, using the chosen origin. Put
```math
\omega(P)=\rho_1(x(P))\rho_2(y(P))f(x(P),y(P)).
```
Then $`\mathcal P`$ continues holomorphically to $`\Re(a+b)>0`$, and
```math
\boxed{\displaystyle
  \lim_{\epsilon\downarrow0}\epsilon^{r/2}\mathcal P(\epsilon,\epsilon)
   =\frac{2\prod_{p\in S}L_p(E,1)}{C_E}
       \widetilde\psi_1(0)\widetilde\psi_2(0)
       \frac{d}{\sqrt{R_E}}\left(\frac{\pi}{4}\right)^{r/2}
                       \int\omega\,d\mu .}                        \tag{32}
```
In particular for $`f=1`$ the last integral tends to one upon exhausting the split supports **after** taking the indicated limit.

Indeed on the compact support $`\log H_i=2\log L_i+O(1)`$ for the ordinary projective height $`L_i`$ of the corresponding direction. The degree-two height estimate in §5 of [`incidence-braid.md`](incidence-braid.md) gives $`\log L_i=h(P)+O(\sqrt{h(P)}+1)`$. Thus the sum $`R`$ in (23) converges normally for $`\Re(a+b)>0`$. Along the positive diagonal the weight $`H_1^{-\epsilon}H_2^{-\epsilon}`$ can be replaced in that sum by $`e^{-4\epsilon h(P)}`$ at cost $`O(\epsilon^{(1-r)/2})`$. This follows from the termwise bound $`O(\epsilon(1+\sqrt{h(P)})e^{-2\epsilon h(P)})`$ and comparison of the positive definite quadratic form with the Euclidean norm squared.

Gaussian Riemann sums on the free lattice give total mass asymptotic to $`d(\pi/(4\epsilon))^{r/2}/\sqrt{R_E}`$. After normalization to mass one, the measures on the compact closure converge weakly to $`\mu`$. In fact translation by any fixed rational point changes them by $`O(\sqrt\epsilon)`$ in total variation by the same Gaussian estimate, and every subsequential weak limit is therefore invariant under a dense subgroup. This proves (32) for the continuous function $`\omega`$. The projection to each individual local group is infinite because it contains the image of the positive-rank group. Projected Haar measure therefore gives no mass to the finite ramification set of either pencil. Every remaining local image of $`X`$ is a split direction for the respective pencil, proving the exhaustion assertion by bounded convergence.

Equation (32) continues a Laurent coefficient obtained from the normalized squarefree series. Joint continuation of the whole series to these small heights has not been established here. The computation still contains both $`C_E`$ and $`\sqrt{R_E}`$. An independent arithmetic comparison involving the full order of the Tate–Shafarevich group is needed for strong BSD.
