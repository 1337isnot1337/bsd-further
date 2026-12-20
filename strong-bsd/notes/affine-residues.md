# Three residues with the same invariant

Use the angular series $`\mathcal H[f]`$ normalized as in [`incidence-tube.md`](incidence-tube.md). We compute the leading coefficient at a three-plane intersection in two ways and combine it with two other Laurent coefficients of the same series. The resulting quotient has no ordinary zeta factors, even before taking a limit. Its proposed arithmetic value is still unproved.

Put
```math
u=a+b+s-2,\quad Z(t)=\zeta^S(t),\quad
 \kappa=\prod_{p\in S}(1-p^{-1}),\qquad
 e=\frac{\pi}{2}\prod_{p\in S}(1-p^{-2}).
```
Let $`P_2`$ denote angular probability averaging in the second direction at infinity and all primes of $`S`$. For a rational incidence point $`P`$, let $`L_1(P),L_2(P)`$ be the Euclidean lengths of the primitive projective representatives in the two pencils. Write
```math
\Theta_f(a,b)=\sum_{P\in X(\mathbb Q)}
           L_1(P)^{-2a} L_2(P)^{-2b} f(P).
```
The value of a function of the first direction only is understood by pullback.

## 1. The three-plane coefficient

Introduce $`x=b-1,\ y=b+s-2`$. Thus $`s=1+y-x,\ a=u-y`$. Define
```math
N_f(u)=\left. xy(x+y)\,
         \mathcal H[f](u-y,1+x,1+y-x)\right|_{x=y=0}.              \tag{1}
```
This is a holomorphic evaluation for $`\Re u`$ sufficiently large, by (8) of [`incidence-fibers.md`](incidence-fibers.md). We will prove
```math
\boxed{\displaystyle
 N_f(u)=\frac{e\kappa^2}{2}\,B(u)\,\Theta_{P_2 f}(u,0),\qquad
 B(u)=\prod_{n\ge1}Z(4nu)Z(2+4nu)Z(2nu)Z(1+2nu).}                \tag{2}
```

**First calculation.** On $`x=0`$, formula (17) of the tube note gives
```math
\left.xy(x+y)\mathcal H[f]\right|_{x=0}
         = y^2 e\,\mathcal A(1+y,u)\,
                             \mathcal F_1[P_2 f](u-y,1+y).
```
The residue formula holds on this part of the height face by continuation from large $`s`$, choosing a fixed strip containing both values and then $`\Re u`$ large. Equations (8)–(9) of [`joint-continuation.md`](joint-continuation.md) give the residue of the single-pencil function here as $`\kappa\Theta_{P_2 f}(u,0)/(2Z(2))`$. Each distinct split fiber contains two points and a rational double fiber contributes one. In the factor $`\mathcal A`$ only $`Z(1+y)`$ has a pole for large $`u`$. Its residue is $`\kappa`$, and all the other factors at $`y=0`$ give $`Z(2)B(u)`$. This proves (2).

**Second calculation.** The Fourier reflection in the second direction maps
```math
(a,b,s)=(u-y,1+x,1+y-x)
                  \longmapsto (u-y,-x,2+x+y).
```
On tests use $`T_{1+x}`$ in the second coordinate at infinity and $`S`$, denoting the product by $`T_{1+x}^{(2)}`$. The angular formula follows by radial Mellin transformation, initially in the Fourier tube and then by the continuation of the fibers note. This continuation applies to both sets of arguments, because $`b'=b+s-1`$ is unchanged by this Fourier operation. Fix the strip wide enough to contain an open part of the initial Fourier tube, and take $`\Re u`$ large. The test families have fixed finite level and are meromorphically smooth at infinity. In particular the two formulas agree as meromorphic functions on their common strip.

On $`x+y=0`$, at generic $`x`$, the residue in $`x+y`$ is exactly (15) of the tube note. That formula continues in the second height exponent from large positive values by (8) of the fibers note, with first exponent sufficiently large. Hence
```math
N_f(u)=\lim_{x\to0} -x^2\kappa\,\mathcal Z(u+x,-x)
                          \Theta_{T_{1+x}^{(2)}f}(u+x,-x).         \tag{3}
```
The quotient of $`\mathcal Z(u+x,-x)`$ by $`Z(-2x)Z(1-2x)`$ tends to $`B(u)`$, by (14) of the tube note.

The constant multiplier of $`T_{1+x}^{(2)}`$ is
```math
m(x)=\frac{\Gamma_{\mathbb R}(-2x)}{\Gamma_{\mathbb R}(2+2x)}
             \prod_{p\in S}\frac{1-p^{-2-2x}}{1-p^{2x}}
```
by the real Fourier transform of a radial power and the depth-zero multiplier. After division by $`m(x)`$ the operator tends to $`P_2`$, uniformly on a fixed smooth test. At each finite place the positive depths have bounded multipliers and there are finitely many active depths. At infinity the kernel after scalar normalization is proportional to the power $`|[w,z]|^{2x}`$ divided by its angular mean, converging to one in angular $`L^1`$ uniformly in the output by rotation invariance. This limit passes through the theta sum by the height estimate in §5 of the tube note. Finally
```math
Z(-2x)m(x)\sim e/x,\qquad Z(1-2x)\sim-\kappa/(2x).
```
Indeed the omitted-prime zeros cancel the finite denominators, $`\zeta(0)=-1/2`$ and $`\Gamma_{\mathbb R}(-2x)\sim-1/x`$. Substitution into (3) gives (2) with the same positive sign. In particular this derivation uses the incidence residue and counts rational root directions directly.

## 2. A quotient free of ordinary zeta factors

Take $`f=1`$ and a soluble curve $`X`$, identified with $`E`$ by a rational origin. Write $`N=N_1`$ and
```math
R(u)=\left.\operatorname{Res}_{s=2}\mathcal H[1](a,b,s)
                                              \right|_{a=b=u/2},
 \qquad
 T(u)=\left.\operatorname{Res}_{b=1}\operatorname{Res}_{a=1}
                         \mathcal H[1](a,b,s)\right|_{s=u}.
```
Take the residues before restricting the arguments. Initially these definitions and (1) all make sense at the same sufficiently large real $`u`$.

For brevity put $`G(t)=Z(t)Z(1+t)`$ and
```math
B_0=\prod_{n\ge1} Z(4nu)Z(2+4nu),\quad
 E_0=\prod_{n\ge1}G(2nu),\quad E_1=\prod_{n\ge1}G((2n-1)u),\quad
 J=\prod_{n\ge1}
           \frac{L^S(E,1+2nu)}{L^S(E,1+(2n-1)u)} .
```
There are three factorizations,
```math
\begin{split}
 N(u)&=\tfrac12 e\kappa^2 B_0 E_0\,\Theta_1(u,0),\\
 T(u)&=e^2 B_0 E_1 J,\\
 R(u)&=\kappa B_0 E_1^2 E_0^{-1}\,\Theta_1(u/2,u/2).             \tag{4}
 \end{split}
```
The first is (2). For the second multiply (16) of the tube note at $`s=u`$ by (19) there. The denominators $`Z((4n-2)u)Z(2+(4n-2)u)`$ in (19) cancel the two corresponding strings in (16), leaving the two odd progressions of $`E_1`$. For the third use (14)–(15) of that note. The first product is $`B_0/E_0`$, and the two equal height strings each give $`E_1`$.

It follows that
```math
\boxed{\displaystyle
 \frac{\kappa^3}{2e^3}\frac{T(u)^2}{N(u)R(u)}
            =\frac{J(u)^2}{\Theta_1(u,0)\Theta_1(u/2,u/2)} .}    \tag{5}
```
This is meromorphic on $`\Re u>0`$ by the separate continuations of the coefficients. For positive $`u`$, under elliptic RH, the right hand side is finite and strictly positive. Thus on that axis all apparent ordinary zeta singularities in the left hand quotient are removable, including coincidences. No extraction of a trigonometric factor or choice of a subsequence is necessary.

## 3. The real limit and the arithmetic target

Use the analytic rank equality and elliptic RH in the pinned input. Put
```math
d=\#E(\mathbb Q)_{\rm tors},\quad R_E=\operatorname{Reg}_E,\quad
 C_E=L^{(r)}(E,1)/r!,\quad C^S=C_E\,\ell_S,\qquad
 \ell_S=\prod_{p\in S}L_p(E,1)^{-1}.
```
The regulator uses the pairing whose quadratic form is $`2\widehat h`$, as in the point-count calculation. With these conventions, §4 of [`half-step.md`](half-step.md) applied to $`L^S(E,1+v)`$ gives
```math
J(u)^2\sim \frac1{C^S}\left(\frac{\pi}{2u}\right)^r .
```
For either pair of height exponents in (5), the theta sum is equivalent to $`d(\pi/(2u))^{r/2}/\sqrt{R_E}`$. Indeed each logarithmic height is $`2\widehat h+O(1+\sqrt{\widehat h})`$ on the lattice, so rescaling by $`\sqrt u`$ gives the same Gaussian integral by dominated Riemann summation. For rank zero this is a finite sum converging to $`d`$.

Consequently
```math
\boxed{\displaystyle
 \lim_{u\downarrow0}\frac{\kappa^3\ell_S}{2e^3}
                     \frac{T(u)^2}{N(u)R(u)}
               =\frac{R_E}{d^2 C_E}.}                            \tag{6}
```
The desired independent evaluation is $`1/(\Omega_E\prod_p c_p(E)\,\#\mathrm{Ш}(E))`$. Thus (6) is an exact reduction. The two computations in §1 verify the relative normalization of the incidence coefficients. They do not relate the absolute mass of the double height residue to the group of locally soluble torsors.
