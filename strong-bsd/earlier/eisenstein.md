# Weight-one Eisenstein derivatives

> Early calculation, unreviewed. Section 8 explains why (31) would already give the desired rank-two comparison. See [the later comparison](../notes/comparison.md).

**Result.** The proposed Rankin–Selberg identity has the correct constant. I obtain a further arithmetic construction from its integrand. After an explicit regularization at the cusps, the product of the two harmonic Maass derivatives determines a degree-one metrized line bundle on $`E`$. Its associated path integrals, completed by finite-place Néron functions, recover both the Néron–Tate quadratic form and the normalized analytic leading coefficient.

The remaining gap is a specific relation between the odd and even parts of these arithmetic path integrals. I do not prove that relation. In particular, this is a partial result toward strong BSD.

Throughout, assume that $`E`$ has rank two. Write $`\omega`$ for its minimal Néron differential, and put
```math
A_E=\frac i2\int_{E(\mathbf C)}\omega\wedge\bar\omega.
```
Use the convention
```math
\langle P,Q\rangle
 =\frac{\widehat h(P+Q)-\widehat h(P)-\widehat h(Q)}2.
```

## 1. The two-variable integral and its constant

Write $`A(z,t)=E_A(z,t)`$, $`B(z,s)=E_B(z,s)`$, with exactly the normalizations in the question. Define
```math
I(s,t)=\int_{\Gamma_0(MN)\backslash\mathfrak H}
        \bar f(z)B(z,s)A(z,t)\,dx\,dy.
```

I obtain the following identity near $`(0,0)`$.
```math
\boxed{\begin{aligned}
 I(s,t)={}&\frac1{2\sqrt M}(4\pi)^{-s}
       \left(\frac{\pi}{M^2}\right)^t\\
 &{}\times
 \frac{\Gamma(1+s+t)\Gamma(1+s-t)}
 {\Gamma(1+s)\Gamma(1+t)}\\
 &{}\times L(E,1+s+t)L(E\otimes\chi,1+s-t).
\end{aligned}}\tag{1}
```

Here the $`L`$-functions have their ordinary, uncompleted normalization.

### Proof

Removing the primitivity condition from $`A`$ gives
```math
A(z,t)=\frac12\sum_{\substack{(m,n)\ne(0,0)\\M\mid m}}
 \frac{\chi(n)y^t}{(mz+n)|mz+n|^{2t}}.
```
For $`B`$, the corresponding unrestricted sum has $`MN\mid m`$ and $`(n,N)=1`$.

For a positive Fourier index $`j`$, the coefficient of $`e^{2\pi ijx}`$ in $`A`$ is
```math
\begin{aligned}
 &\frac{M^{-1/2-2t}(2\pi)^{1+2t}y^t}
 {\Gamma(1+t)\Gamma(t)}
 \sum_{l\mid j}l^{-2t}\chi(j/l)\\
 &\qquad{}\times e^{-2\pi jy}
 \int_0^\infty(v+j)^t v^{t-1}e^{-4\pi vy}\,dv.
\end{aligned}
```
The Gauss sum here is $`\tau(\chi)=i\sqrt M`$. Its factor of $`i`$ cancels the $`-i`$ from the Fourier transform of the weight-one kernel.

Unfold $`B`$. The $`y`$-integral contributes
```math
\frac{\Gamma(1+s+t)}{(4\pi)^{1+s+t}}
 (v+j)^{-1-s-t}.
```
The remaining integral is
```math
\int_0^\infty v^{t-1}(v+j)^{-1-s}\,dv
 =j^{t-1-s}
 \frac{\Gamma(t)\Gamma(1+s-t)}{\Gamma(1+s)}.
```

The Dirichlet series that remains is
```math
\sum_{a,b\ge1}
 \frac{a_f(ab)\chi(a)}
 {a^{1+s-t}b^{1+s+t}}.
```
Its Euler product is
```math
\frac{L(E,1+s+t)L(E\otimes\chi,1+s-t)}
 {L^{(N)}(\chi,1+2s)}.
```
At primes dividing $`N`$, the newform Euler factor has degree at most one, which explains precisely the superscript $`(N)`$ in the denominator.

This denominator cancels the factor inserted in $`B`$. Collecting the constants proves (1), initially in a convergence region and then by continuation. The cusp decay of $`f`$ permits differentiation of the original pairing near zero.

Since $`L(E,1)=L'(E,1)=0`$, every differentiated term involving an undifferentiated or once-differentiated $`L(E,\cdot)`$ vanishes. Consequently
```math
\boxed{
 \int\bar f\, B'(z,0)A'(z,0)\,dx\,dy
 =\frac{L''(E,1)L(E\otimes\chi,1)}{2\sqrt M}.
}\tag{2}
```

There is no missing index of congruence subgroups, gamma factor, or additional Euler factor in the proposed identity.

## 2. The harmonic Maass equation gives a useful closed differential

Normalize the Eisenstein series by their constant terms at infinity:
```math
a_s=\frac{A(z,s)}{L(\chi,1+2s)},\qquad
 b_s=\frac{B(z,s)}{L^{(N)}(\chi,1+2s)}.
```
Set
```math
a=a_0,\quad b=b_0,\quad F=\dot a_0,\quad G=\dot b_0,
 \qquad D_\chi=L(\chi,1)L^{(N)}(\chi,1).
```

For real $`s`$, direct differentiation of the defining kernels gives
```math
\partial_{\bar z}a_s=\frac{is}{2y}\overline{a_s},
 \qquad
 \partial_{\bar z}b_s=\frac{is}{2y}\overline{b_s}.
```
In particular,
```math
\partial_{\bar z}F=\frac{i}{2y}\bar a,\qquad
 \partial_{\bar z}G=\frac{i}{2y}\bar b.
 \tag{3}
```
These are the weight-one harmonic Maass equations, with holomorphic shadows $`a,b`$.

The following two differentials are especially useful:
```math
\eta=2FG\,dz,\qquad
 \eta_\Delta=[s^2](a_sb_s)\,dz.
```
Brackets denote Taylor coefficients.

Their $`f`$-pairings coincide. By (1), both equal
```math
J=\frac{L''(E,1)L(E\otimes\chi,1)}
         {\sqrt M D_\chi}.
 \tag{4}
```

There is a stronger differential identity. For real $`s`$,
```math
\partial_{\bar z}(a_sb_s)
 =\frac{is}{y}\Re(\bar a_s b_s).
```
It follows that
```math
d\Im\eta_\Delta=0,
 \qquad
 d\Re\eta_\Delta=d\Re\eta.
 \tag{5}
```

In fact, (3) gives the explicit formula
```math
d\eta=-2(\bar aG+F\bar b)\frac{dx\,dy}{y}.
 \tag{6}
```

Thus the first derivatives suffice to compute the curvature of the closed-differential construction. Second derivatives can be eliminated entirely by solving a scalar Green equation, as below.

## 3. A nonzero arithmetic degree from the cusp calculation

This is the main additional computation.

Use scaling matrices in $`\mathrm{SL}_2(\mathbf Z)`$ at the cusps of $`X=X_0(MN)`$, and retain their actual widths $`w_c`$. Write $`T=\log y`$ in these coordinates.

Define the scattering factor
```math
R(s)=
 \frac{\sqrt\pi\,\Gamma(s+\tfrac12)L(\chi,2s)}
 {\sqrt M\,\Gamma(1+s)L(\chi,1+2s)}.
```
The quadratic Dirichlet functional equation gives
```math
R(s)=
 \left(\frac{\pi}{M}\right)^{2s}
 \frac{\Gamma(1-s)}{\Gamma(1+s)}
 \frac{L(\chi,1-2s)}{L(\chi,1+2s)}.
 \tag{7}
```
In particular,
```math
R(0)=1,\qquad R(s)R(-s)=1.
```
Put
```math
r_\chi=R'(0)
 =2\log\frac{\pi}{M}+2\gamma
       -4\frac{L'(\chi,1)}{L(\chi,1)}.
 \tag{8}
```

### Proposition 1

Let $`p_c(T)`$ be the constant-term polynomial of $`2FG`$ at the cusp $`c`$. Then
```math
\boxed{\sum_c w_c p_c(T)=4r_\chi T-2r_\chi^2.}\tag{9}
```

In particular, the weighted sum of the finite constant terms is $`-2r_\chi^2`$.

### Proof

First compute the weighted constant terms of $`a_t b_s`$, before differentiation.

At a cusp represented by a matrix with lower-left entry $`c`$, the contribution with exponent $`y^t`$ in $`A`$ requires $`M\mid c`$. The corresponding contribution in $`B`$ requires $`MN\mid c`$. Their product therefore contributes only at infinity, where the normalized constant term is $`y^{s+t}`$.

For the opposite exponents, primitivity of $`\chi`$ forces $`(c,M)=1`$. The unnormalized opposite constant of $`A`$ is
```math
-i\chi(c)\,C(t)y^{-t},\qquad
 C(t)=\frac{\sqrt\pi\,\Gamma(t+\tfrac12)}
              {M\Gamma(1+t)}L(\chi,2t).
```

To compute the corresponding constant for $`B`$, let
```math
g=(c,N),\qquad h=N/g.
```
The additional congruence and coprimality conditions multiply the opposite constant by
```math
U_g(s)=
 \frac{\varphi(N)}{N\varphi(h)}
 \chi(g)g^{-2s}
 \prod_{p\mid h}(1-\chi(p)p^{-2s}).
```
Indeed, in the transformed lattice sum the old second coordinate is a unit modulo $`N`$. For fixed transformed first coordinate $`m`$, its possible values are counted by the solutions of $`cu=m\bmod N`$ with $`u`$ a unit.

The total widths of the cusps with this $`g`$ and $`(c,M)=1`$ are
```math
M\frac{N\varphi(h)\varphi(g)}{g\varphi(N)}.
```
These widths can also be counted directly from primitive bottom rows in the coset space.

Consequently, summing the opposite constants reduces to the elementary multiplicative identity
```math
\sum_{g\mid N}
 \frac{\varphi(g)}g\chi(g)g^{-2s}
 \prod_{p\mid N/g}(1-\chi(p)p^{-2s})
 =
 \prod_{p\mid N}(1-\chi(p)p^{-1-2s}).
```
The right side cancels the extra Euler factors in the normalization of $`b_s`$. The two factors of $`-i`$ give the negative sign. The weighted sum of the constant terms is therefore exactly
```math
y^{s+t}-R(s)R(t)y^{-s-t}.
 \tag{10}
```

Applying $`2\partial_s\partial_t`$ at zero gives
```math
2\{T^2-(r_\chi-T)^2\}=4r_\chi T-2r_\chi^2.
```
This proves (9). $`\square`$

### Proposition 2

For every primitive negative quadratic character in the question,
```math
r_\chi<0.
 \tag{11}
```

This supplies an unconditional nonvanishing statement needed to normalize the arithmetic degree.

### Proof

Let $`K=\mathbf Q(\sqrt{-M})`$, and define
```math
Z_K(u)=
 \left(\frac{\sqrt M}{2\pi}\right)^u
 \Gamma(u)\zeta_K(u).
```
Its Laurent expansion at one has the shape
```math
Z_K(u)=C_K\left(\frac1{u-1}+d_K+O(u-1)\right)
```
with
```math
d_K=\log\frac{\sqrt M}{2\pi}
       +\frac{L'(\chi,1)}{L(\chi,1)}.
```
Equation (8) becomes
```math
r_\chi=-4d_K-2\log(4\pi)+2\gamma.
 \tag{12}
```

Represent each ideal class by a planar ideal lattice rescaled to covolume one. Let $`\theta_{\mathfrak a}(v)`$ be its theta series, with Gaussian $`e^{-\pi v|x|^2}`$.

The ideal-class decomposition of $`\zeta_K`$, Mellin inversion, and Poisson summation give
```math
d_K=-1+
 \frac1{h_K}\sum_{[\mathfrak a]}
 \int_1^\infty
  (\theta_{\mathfrak a}(v)-1)(1+v^{-1})\,dv.
 \tag{13}
```
For completeness, the constant $`-1`$ comes from the term $`-1/u`$ when the Mellin integral is split at one. The transformed lattice is isometric to the original dual up to rotation, and in dimension two the covolume-one dual is a rotation of the original lattice.

Every covolume-one planar lattice has a nonzero vector of squared length at most $`2/\sqrt3`$. This follows by taking a shortest vector and a reduced second basis vector. Their angle has sine at least $`\sqrt3/2`$.

Both signs of a shortest vector contribute. Hence each integral in (13) is at least
```math
2\int_1^\infty e^{-av}(1+v^{-1})\,dv,
 \qquad a=2\pi/\sqrt3<3.63.
```
Using $`v^{-1}\ge 2-v`$, this is greater than
```math
2e^{-3.63}
 \left(\frac2{3.63}-\frac1{3.63^2}\right)>0.024.
```
Thus $`d_K>-0.976`$. Together with
$`\log(4\pi)>2.53`$ and $`\gamma<0.578`$, (12) proves $`r_\chi<0`$. $`\square`$

This argument only uses the planar lattice bound and the functional equation.

## 4. Constructing a degree-one metric on $`E`$

Choose a modular parametrization
```math
\Phi:X_0(MN)\longrightarrow E
```
obtained from the degeneracy map to $`X_0(N)`$, followed by a modular parametrization and multiplication by a positive integer killing all cusp images. The latter is possible by the Manin–Drinfeld theorem.

Choose its sign so that
```math
\Phi^*\omega=2\pi i k f(z)\,dz,\qquad k>0.
 \tag{14}
```
All cusps now map to $`O`$.

At each cusp choose a smooth cutoff $`\psi_c(y)`$, equal to one sufficiently high in the cusp and zero below a disjoint cusp neighborhood. Choose the cutoffs compatibly with complex conjugation.

Define
```math
\eta^\circ=
 -\frac{\pi}{r_\chi^2}
 \left\{\eta-
 \sum_c\psi_c(y)\big(p_c(\log y)-p_c(0)\big)\,dz_c
 \right\}.
 \tag{15}
```
Here $`z_c`$ is the corresponding cusp coordinate.

The correction has zero pairing with $`f`$, since it is constant in the horizontal coordinate of each cusp and $`f`$ is cuspidal there.

Write the trace differential on the elliptic curve as
```math
\Phi_*\eta^\circ=\alpha+i\beta.
```
The trace is the sum over local inverse branches, interpreted as a current at the finitely many branch values.

In the coordinate $`q_c=e^{2\pi iz_c/w_c}`$, the surviving constant term of $`\Im\eta^\circ`$ is
```math
-\frac{\pi}{r_\chi^2}p_c(0)\,dy
 =
 \frac{w_c p_c(0)}{2r_\chi^2}\,d\log|q_c|.
```
After tracing to $`E`$, (9) says that the sum of these logarithmic coefficients is $`-1`$. The ramification factors cancel in the trace of $`d\log|q_c|`$.

Thus the singular part of $`\beta`$ at $`O`$ is precisely
```math
-d\log|u|,
 \tag{16}
```
where $`u`$ is a local elliptic logarithm.

Equivalently, there are explicit signed measures $`\sigma,\tau`$ such that
```math
d\alpha=2\pi\delta_O-2\pi\sigma,\qquad
 d\beta=2\pi\tau,
 \tag{17}
```
with
```math
\int_E\sigma=1,\qquad \int_E\tau=0.
```
Away from $`O`$ these measures are computed by pushing forward (6) and the derivatives of the cutoffs in (15).

Their densities have local $`L^{1+\epsilon}`$ regularity for some $`\epsilon>0`$. Indeed, at ordinary branch points this follows from the local model $`v=u^e`$. At a cusp, after removal of the constant term, Fourier decay gives powers of $`|q_c|`$ times powers of $`\log|q_c|`$, which give the same conclusion after the finite map.

The explicit nonzero constant in (9) is what supplies the degree in (17).

## 5. The Green correction and the exact arithmetic formula

Uniformize $`E(\mathbf C)=\mathbf C/\Lambda`$ with
```math
\omega=du,\qquad u=x+iy.
```
Let $`g`$ be the mean-zero Néron Green function at $`O`$, normalized by
```math
\Delta g=2\pi\left(\frac{dA}{A_E}-\delta_O\right).
```
Here the equation is understood in the distributional notation for the Laplacian times area measure. Locally $`g(u)=-\log|u|+O(1)`$.

Put
```math
U(P)=-\int_E g(P-Z)\,d\tau(Z),
 \qquad
 \Psi(P)=-\int_E g(P-Z)\,d\sigma(Z).
 \tag{18}
```
Both functions are continuous, by the regularity just established. Write $`*dx=dy`$, $`*dy=-dx`$, and define
```math
\beta_{\rm cl}=\beta-*dU.
```
Because $`\Delta U=2\pi\tau`$, the differential $`\beta_{\rm cl}`$ is closed.

### Proposition 3

The following is an equality of currents on $`E(\mathbf C)`$:
```math
\boxed{
 \beta_{\rm cl}
 = C\,\Re\omega+d(g+\Psi),
}\tag{19}
```
where
```math
\boxed{
 C=\frac{2\pi^2 k}{A_Er_\chi^2\sqrt M D_\chi}
       L''(E,1)L(E\otimes\chi,1).
}\tag{20}
```

### Proof

The trace of a differential of type $`(1,0)`$ is again of type $`(1,0)`$, so
```math
\alpha=-*\beta.
```
It follows from (17) that
```math
d*\beta_{\rm cl}=2\pi(\sigma-\delta_O).
```
The same identity holds for $`d(g+\Psi)`$, by (18). Hence their difference is closed and coclosed on the compact elliptic curve, including distributionally at $`O`$. It is therefore harmonic.

To determine its harmonic part, use (4), (14), and (15):
```math
\begin{aligned}
 \int_E(\alpha+i\beta)\wedge\bar\omega
 &=\int_X\eta^\circ\wedge\Phi^*\bar\omega\\
 &=\frac{4\pi^2 k}{r_\chi^2}J.
\end{aligned}
```
Since
```math
\int_E\omega\wedge\bar\omega=-2iA_E,
```
the harmonic part of $`\alpha+i\beta`$ is
```math
\frac{2\pi^2 ik}{A_Er_\chi^2}J\,\omega.
```
Its imaginary part is the desired multiple of $`\Re\omega`$. The exact and coexact Green corrections have zero harmonic part. This proves (19) and (20). $`\square`$

### Arithmetic interpretation

The function $`g+\Psi`$ is a Green function for the divisor $`(O)`$ with curvature $`\sigma`$. Give $`\mathcal O_E(O)`$ this metric at infinity and the canonical Néron metrics at all finite places. This defines a continuous adelically metrized line bundle of degree one.

The metric need not be semipositive. The following calculation requires only the existence of the continuous metric and the standard local Néron functions.

For nonzero $`P,Q\in E(\mathbf Q)`$, choose a path $`\gamma`$ from $`Q`$ to $`P`$ avoiding $`O`$. Put
```math
\ell_\gamma=\Re\int_\gamma\omega.
```
Let $`\lambda_p`$ be the canonical finite-place local Néron functions, including their usual logarithmic weights.

Define, entirely from the Eisenstein derivatives, modular parametrization, Green kernels, and finite local data,
```math
\begin{aligned}
 {\cal T}(\gamma)={}&
 \int_\gamma\beta_{\rm cl}
 +\sum_p\big(\lambda_p(P)-\lambda_p(Q)\big)\\
 &+\int_E\big(g(P-Z)-g(Q-Z)\big)\,d\sigma(Z).
\end{aligned}\tag{21}
```

Then
```math
\boxed{
 {\cal T}(\gamma)=
 \widehat h(P)-\widehat h(Q)+C\,\ell_\gamma .
}\tag{22}
```

Indeed, integrating (19) gives the difference of the archimedean Green functions and the harmonic period. The last integral in (21) cancels the metric correction $`\Psi(P)-\Psi(Q)`$. The remaining finite and infinite local terms sum to the difference of the two canonical heights.

This is an exact arithmetic formula using the weight-one harmonic Maass derivatives. Neither the canonical height nor $`L''(E,1)`$ occurs in the definition (21).

There is also a version omitting the final Green correction in (21). Its value is the difference of the heights for the constructed adelic metric, plus $`C\ell_\gamma`$. In particular, for paths from $`P`$ to $`nP`$ with compatible lifts of the elliptic logarithms,
```math
\int_{P}^{nP}\beta_{\rm cl}
 +\sum_p\big(\lambda_p(nP)-\lambda_p(P)\big)
 =
 (n^2-1)\widehat h(P)+(n-1)C\ell_P+O(1).
 \tag{23}
```
The bounded error follows from the continuity of $`\Psi`$ on the compact elliptic curve.

Thus the arithmetic quadratic growth and the analytic linear growth are accessible in the same family of integrals.

## 6. Extracting the full rank-two regulator

Choose a basis $`P_1,P_2`$ of the full free Mordell–Weil lattice and additive choices of elliptic logarithms on their generated subgroup.

For a nonzero point $`P`$ in that subgroup, take a path from $`P`$ to $`2P`$ with real logarithmic displacement $`\ell_P`$. Denote the value of (21) by $`T(P)`$.

Equation (22) gives
```math
T(P)=3\widehat h(P)+C\ell_P.
```
The corresponding path for $`-P`$ has the opposite displacement. Define
```math
H(P)=\frac{T(P)+T(-P)}6,\qquad
 K(P)=\frac{T(P)-T(-P)}2.
```
Then
```math
\boxed{H(P)=\widehat h(P),\qquad K(P)=C\ell_P.}\tag{24}
```

In particular, the full regulator is given by the following determinant of the arithmetic Eisenstein integrals:
```math
\boxed{
 {\cal R}=
 H(P_1)H(P_2)
 -\frac14\big(H(P_1+P_2)-H(P_1)-H(P_2)\big)^2
 =\operatorname{Reg}_E.
}\tag{25}
```
There is no finite-index correction in (25), because the chosen points generate the full free lattice.

For either generator with nonzero real logarithmic displacement,
```math
\boxed{
 \frac{L''(E,1)}2
 =
 \frac{A_Er_\chi^2\sqrt M D_\chi}
      {4\pi^2kL(E\otimes\chi,1)}
 \frac{K(P_i)}{\ell_{P_i}}.
 }\tag{26}
```

Equations (25) and (26) recover the two archimedean quantities through the same integral construction.

## 7. Removing the auxiliary transcendental period factors

The rank-zero BSD input for the twist permits an additional simplification of the comparison still needed.

Define
```math
B_E=\frac{\#\mathrm{Ш}(E/\mathbf Q)\prod_p c_p(E)}
              {\#E(\mathbf Q)_{\rm tors}^2},
 \qquad
 B_{E_\chi}=
 \frac{\#\mathrm{Ш}(E_\chi/\mathbf Q)\prod_p c_p(E_\chi)}
              {\#E_\chi(\mathbf Q)_{\rm tors}^2}.
```

The quadratic Dirichlet functional equation gives
```math
D_\chi=\frac{\pi^2}{M}L(\chi,0)^2
          \prod_{p\mid N}(1-\chi(p)/p).
 \tag{27}
```

Let $`\omega^+,\omega^->0`$ generate the real and purely imaginary period sublattices of $`E`$, respectively, with the latter generated by $`i\omega^-`$. Put
```math
j=[\Lambda:\mathbf Z\omega^++\mathbf Zi\omega^-]\in\{1,2\}.
```
Thus $`\omega^+\omega^-=jA_E`$.

Let $`m_E,m_{E_\chi}`$ denote the numbers of real connected components. Choose the twisting isomorphism $`\iota:E_\chi\to E`$ over the quadratic field and write
```math
\iota^*\omega=b_\chi\sqrt{-M}\,\omega_{E_\chi},
 \qquad b_\chi\in\mathbf Q^\times.
```
Using full real periods, one has exactly
```math
\frac{\sqrt M\,\Omega_E\Omega_{E_\chi}}{A_E}
 =\frac{m_E m_{E_\chi}j}{|b_\chi|}.
 \tag{28}
```
In particular, this accounts for the real-component factor that can otherwise lead to a discrepancy of two.

Combining (20), (27), (28), and the assumed rank-zero BSD theorem for $`E_\chi`$ gives
```math
r_\chi^2 C
 =q_\chi\frac{L''(E,1)}{2\Omega_E},
 \tag{29}
```
where the following number is positive and rational:
```math
q_\chi=
 \frac{4k\,m_E m_{E_\chi}j\,B_{E_\chi}}
 {|b_\chi|L(\chi,0)^2
      \prod_{p\mid N}(1-\chi(p)/p)}.
 \tag{30}
```

Therefore the precise missing identity for the arithmetic integrals is
```math
\boxed{
 r_\chi^2 K(P_i)
 =
 q_\chi B_E\,\ell_{P_i}
 \left[
 H(P_1)H(P_2)
 -\frac{\big(H(P_1+P_2)-H(P_1)-H(P_2)\big)^2}{4}
 \right].
}\tag{31}
```

If (31) were proved independently, (24)–(30) would establish strong BSD in rank two with the requested normalizations.

## 8. Circularity audit and the remaining gap

The construction establishes several facts independently of strong BSD in rank two.

- The original integral has exactly the proposed constant.
- The harmonic Maass equations supply an explicit curvature current.
- The aggregate finite cusp coefficient is $`-2r_\chi^2`$, and the elementary lattice estimate proves it never vanishes.
- The regularized trace determines a degree-one metric whose arithmetic path integrals have the exact odd and even decomposition (24).
- The auxiliary twist and real-period comparison reduce the desired identity to (31), with a rational arithmetic coefficient.

There is an important limitation.

The degree-one normalization forces the quadratic part of the resulting arithmetic height to be the canonical height. This explains why the regulator occurs in (25). It does **not** determine the harmonic part of the differential.

Indeed, replacing $`\beta_{\rm cl}`$ by
```math
\beta_{\rm cl}+t\,\Re\omega
```
for any real $`t`$ preserves its curvature, singularity, underlying metrized line bundle, and all even height expressions. It changes its odd term by $`t\ell_P`$.

This gives a concrete obstruction to completing the proof from curvature and arithmetic degree alone. The missing information is the harmonic period of this particular Eisenstein connection. A successful higher Gross–Zagier argument would have to determine that period using the arithmetic of two independent Mordell–Weil directions, including the finite arithmetic factor $`B_E`$.

I have no independent proof of that determination. In fact, after the verified identities above, (31) is equivalent to the desired rank-two BSD formula, so assuming it as a new height identity would be circular.

The strongest progress here is the explicit degree-one construction and the simultaneous arithmetic realization (22)–(25). The unrestricted strong BSD formula remains unproved.
