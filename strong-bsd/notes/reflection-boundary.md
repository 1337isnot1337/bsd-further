# The real boundary of the simultaneous reflection equation

Use the local equations of [`joint-reflections.md`](joint-reflections.md). Throughout the proof the good odd prime $`p`$ is **fixed**. Write
```math
\lambda=1/p,\quad a=a_p/\sqrt p,\quad |a|<2,\quad
 q=e^{-\tau},\quad X=\sqrt p,\quad \delta=\lambda a/(1+\lambda).
```
For $`0<\tau`$ sufficiently small the constant-coefficient-one Laurent solution in that note exists, is unique and has no pole in the parameter at these real values. On $`x=\sqrt q e^{it}`$ it is a positive density for $`dt/(2\pi)`$. As $`\tau\downarrow0`$ its mass goes to $`t=\pi`$ if $`a>0`$, to $`t=0`$ if $`a<0`$, and equally to both if $`a=0`$. There is a Gaussian limit at each surviving peak.

For the endpoint factors $`H_p(q)=h(X)`$ and $`K_p(\sqrt q)=J(X\sqrt q)`$, both are positive for small $`\tau`$, and
```math
\boxed{\displaystyle
   \frac{K_p(\sqrt q)}{H_p(q)}
      \sim \sqrt{\frac{2\tau}{\pi}}\,
                 \sqrt{(1-p^{-2})\,\frac{\#E(\mathbb F_p)}p}.}       \tag{1}
```
Section 5 gives the exponential rate of each factor. This is a result on the local equation. The fixed-prime estimates do not justify multiplying the asymptotics over all primes.

Sections 6–8 treat the scalar normalization that cancels from (1). A switch of the dominant maximum gives the complex zero locations in (20) and an obstruction to a universal finite product formula. Sections 9–13 return to the individual pencils. They recover a Selmer weighting of the split pole by local contact counts, with a bounded-level correction, and a finite real transform with the required multiplicity. Equation (33) states the unproved comparison of amplitudes.

## 1. A boundary circle and its limiting root

Put
```math
C(x)=\frac{1-\lambda x^2}{1-x^2},\quad
 A_q(x)=(1-\lambda q/x^2) C(x),\quad
 m_q(x)=(1-\lambda q/x^2)(1-\delta x),\quad
 M_q=m_q-A_q .
```
We seek two real Laurent series, invariant under $`x\mapsto q/x`$, satisfying
```math
J(x)=M_q(x)h(x)+A_q(x)h(1/x).                     \tag{2}
```
On the unit circle the candidate quotient $`F=J/h`$ must obey
```math
|F-M_q|^2=|A_q|^2.                             \tag{3}
```
We first solve (3) with $`F(x)=F(q/x)`$, then recover $`h`$ by exponentiating a scalar Laurent series.

At $`q=1`$ write $`x=e^{it}`$, $`u=\cos t`$ and
```math
D=(1-\lambda)^2+4\lambda(1-u^2),\qquad
 v=\frac{u(1-\lambda)^2+2\lambda(1-u^2)a}{D}.
```
For $`0<t<\pi`$,
```math
A_1=\frac{D}{1-x^2},\quad |A_1|=\frac{D}{2\sin t},\quad
 \Im m_1=\lambda\sin t(2u-a),\qquad \Im M_1=-|A_1|v .
```
Since $`v`$ is a convex combination of $`u`$ and $`a/2`$, it is strictly between $`-1`$ and $`1`$ there. Choose the larger real root of (3),
```math
U_*=\Re M_1+\rho,\qquad
                 \rho=\frac D2\sqrt{\frac{1-v^2}{1-u^2}} .          \tag{4}
```
This is an even real analytic function of $`t`$ on the full circle. Indeed the quotient in the square root has positive removable values $`1+4\lambda(2\mp a)/(1-\lambda)^2`$ at $`u=\pm1`$, respectively. In particular $`\rho`$ is bounded below by a positive constant. On the upper semicircle,
```math
G_*=\frac{U_*-M_1}{A_1}
                      =\exp(i(t-\arccos v)).                      \tag{5}
```
Use complex conjugation below the real axis. Its argument runs continuously from zero to zero on the upper arc, so the winding is zero. Both apparent singularities at $`x=\pm1`$ have value 1 in the quotient.

## 2. Uniform inversion near the limiting root

For real even functions $`U(t)=U_0+\sum_{n\ge1}U_n\cos(nt)`$ use the Hilbert norm
```math
\|U\|_\gamma^2=|U_0|^2+\sum_{n\ge1}a_n^2 |U_n|^2,\qquad
                 a_n=n e^{\gamma n}\quad(n\ge1).
```
Here $`a_n`$ denotes only a norm weight. Use the same weights for sine series. Fix a small $`\gamma>0`$ below the widths of analyticity of the fixed functions in (4) and $`1/\rho`$, decreasing it later. The full two-sided Fourier norm with weights $`(1+|n|)e^{\gamma|n|}`$ is equivalent to these norms on the two parity spaces. It is a multiplication algebra by convolution, using $`1+|j+k|\le(1+|j|)+(1+|k|)`$, Cauchy–Schwarz and $`\sum(1+|j|)^{-2}<\infty`$. Elements extend analytically to the open strip of width $`\gamma`$.

Define
```math
H_\tau U=\sum_{n\ge1}d_n U_n\sin(nt),\qquad
 d_n=\frac{1-q^n}{1+q^n}=\tanh(n\tau/2).
```
Thus $`U+iH_\tau U`$ is the boundary value of
```math
F(x)=U_0+\sum_{n\ge1}\frac{U_n}{1+q^n}
                                          (x^n+q^n x^{-n}).
```
It is holomorphic on $`q e^{-\gamma}<|x|<e^\gamma`$, real in Laurent coefficients and invariant under $`q/x`$. The operator $`H_\tau`$ has norm at most 1. On each fixed analytic function of larger strip width it gives $`O_\gamma(\tau)`$ since $`d_n\le n\tau/2`$.

The key bounded operator on the even space is
```math
L_\tau U=U+wH_\tau U,\qquad w=-\Im M_1/\rho.
```
We claim that for sufficiently small fixed $`\gamma`$, and then sufficiently small $`\tau>0`$,
```math
\Re\langle U,L_\tau U\rangle_\gamma
                                 \ge \tfrac12\|U\|_\gamma^2 .       \tag{6}
```
We allow complex Fourier coefficients for this estimate. By the formulas in §1,
```math
w(t)=\alpha\cot(t/2)-\beta\tan(t/2)+w_0(t)
```
with $`\alpha,\beta>0`$ and $`w_0`$ real odd analytic on a fixed strip. This follows by matching the leading poles at $`t=0,\pi`$, since $`w=Dv/(2\rho\sin t)`$.

For the first pole use the exact identity
```math
\cot(t/2)\sin(nt)=1+2\sum_{j=1}^{n-1}\cos(jt)+\cos(nt).
```
The resulting operator is bounded for fixed $`\gamma>0`$ by the geometric tails in $`a_j/a_n`$ for $`1\le j<n`$. The output into the constant row has norm $`O_\gamma(\tau)`$, since $`\sum (d_n/a_n)^2\ll_\gamma\tau^2`$. On the positive modes the Hermitian part of its matrix after conjugation by the weights has entries
```math
\frac{a_{\min(j,n)}^2\,d_{\max(j,n)}}{a_j a_n}
       =\frac{d_j d_n}{a_j a_n}
                        \frac{a_{\min(j,n)}^2}{d_{\min(j,n)}} .
```
This is positive semidefinite. Indeed $`a_n^2/d_n`$ increases since $`\tanh t/t`$ decreases for $`t>0`$, and a matrix $`b_{\min(j,n)}`$ for a nonnegative increasing sequence is a sum of positive rank-one forms by taking successive differences. Prove this first on finite support and use boundedness. The second pole is the conjugation of this same operator by $`U_n\mapsto(-1)^nU_n`$, using translation by $`\pi`$.

For the analytic part write $`w_0=\sum_{j\ge1}w_j\sin(jt)`$, with $`|w_j|\ll e^{-\gamma_1 j}`$ for some fixed $`\gamma_1>0`$. Take $`\gamma\le\gamma_1/2`$. Multiplying by $`H_\tau U`$ gives a constant row of norm $`O(\tau)`$ and a part with entries proportional to $`w_{n+k}d_n a_k/a_n`$ for input $`n`$ and output $`k\ge1`$. This latter part has norm $`O(\tau)`$ by exponential decay and $`d_n\le n\tau/2`$. The remaining difference-index part has Hermitian entries at distance $`j>0`$ bounded by
```math
\frac{|w_j|}{4}\left|
             d_n\frac{a_{n+j}}{a_n}-d_{n+j}\frac{a_n}{a_{n+j}}
                       \right|
            \ll |w_j|e^{\gamma j}(1+j)^2(\gamma+\tau).
```
Indeed $`a_{n+j}/a_n=e^{\gamma j}(1+j/n)`$, $`d_n/n\le\tau/2`$, $`d_n\le1`$ and $`|d_{n+j}-d_n|\le j\tau/2`$. The row and column sums are $`O(\gamma+\tau)`$ with an absolute bound for fixed local data. This proves (6) by choosing $`\gamma`$ first. The adjoint has the same lower bound on its real part, so $`L_\tau`$ has closed dense range and inverse of norm at most 2.

Now write (3) as the even real equation
```math
\mathcal E_\tau(U)=\frac{U^2+(H_\tau U)^2-2U\Re M_q
              -2(H_\tau U)\Im M_q+|M_q|^2-|A_q|^2}{2\rho}=0.       \tag{7}
```
All terms define bounded linear or quadratic expressions on the stated space. In particular $`\Re M_q`$ and $`|M_q|^2-|A_q|^2=|m_q|^2-2\Re(m_q\overline{A_q})`$ have removable singularities at the two endpoints, since the real parts there cancel the simple poles. They are even trigonometric polynomials with smooth dependence on $`q`$. The imaginary part has just the two poles already handled, with smoothly varying residues and analytic remainder. Thus
```math
\|\mathcal E_\tau(U_*)\|_\gamma=O_\gamma(\tau),\qquad
 \|D\mathcal E_\tau(U_*)-L_\tau\|=O_\gamma(\tau).
```
In the first estimate the pole operators on the fixed analytic input are $`O_\gamma(\tau)`$ by the explicit finite cosine sums and the extra exponential decay of its coefficients. The quadratic remainder is bounded by a constant times the square of the perturbation norm, uniformly in $`\tau`$, by the algebra bound. Applying $`L_\tau^{-1}`$ and contraction on a ball of radius a sufficiently large fixed multiple of $`\tau`$ about $`U_*`$ gives a real solution $`U_\tau=U_*+O_\gamma(\tau)`$. Consequently $`F=U_*+O(\tau)`$ in the uniform analytic norm on every slightly smaller annulus about the unit circle.

## 3. Reconstruction, continuation and uniqueness

On a fixed slightly smaller annulus write
```math
G_q=\frac{F-M_q}{A_q}=1+\frac{F-m_q}{A_q}.
```
This is analytic, including at $`\pm1`$, and is $`G_*+O(\tau)`$. Equation (3) gives $`|G_q|=1`$ on the circle. By (5) there is a single-valued analytic logarithm on a fixed annulus, with value zero at 1. It has real Laurent coefficients and is odd under $`x\mapsto1/x`$, by conjugation and continuation. Thus
```math
\log G_q=\sum_{n\ge1}\sigma_n(q)(x^n-x^{-n}),\qquad
        |\sigma_n(q)|+\tau^{-1}|\sigma_n(q)-\sigma_n(1)|
                         \ll e^{-\gamma_2 n}                       \tag{8}
```
for a fixed $`\gamma_2>0`$. The value at 1 in the coefficient argument denotes the limiting function $`G_*`$. Take
```math
h(x)=c_\tau\exp\left(
               -\sum_{n\ge1}\frac{\sigma_n(q)}{1-q^n}
                                      (x^n+q^n x^{-n})\right),
               \qquad J=Fh .                                      \tag{9}
```
Both functions have the required symmetry. The quotient $`h(1/x)/h(x)`$ equals $`G_q`$, proving (2). On $`x=\sqrt q e^{it}`$ the exponent is real. Choose $`c_\tau>0`$ for mean 1 there, which is exactly the Laurent constant normalization.

The functions initially extend to $`q/R<|x|<R`$ for a fixed $`R>1`$. They extend analytically throughout
```math
q\sqrt{\lambda q}<|x|<1/\sqrt{\lambda q}.
```
To see this put $`y=1/x`$, solve (2) for $`h(y)`$, and use (2) at $`y`$ for $`J(y)`$. At $`1<|y|<R/q`$ the only possible new denominator zero occurs from $`1-\lambda q y^2`$, at the stated outer radius. The overlap is consistent by analytic continuation. Reflect in $`q/x`$ and iterate. This reaches a neighborhood of $`|x|=X`$.

For uniqueness let $`(\tilde h,\tilde J)`$ be any other analytic pair on a common initial annulus with the stated symmetry and (2). Put $`\mathcal D=h\tilde J-\tilde hJ`$. The transfer $`x\mapsto 1/x`$ takes the first coordinate to $`(J-M_qh)/A_q`$, and the second to $`M_q(1/x)h(1/x)+A_q(1/x)h(x)`$. Its determinant is $`-A_q(1/x)/A_q(x)`$. Therefore on an annulus about the unit circle,
```math
\mathcal D(qx)=x^2\frac{(1-\lambda/x^2)(1-\lambda q x^2)}
                          {(1-\lambda q/x^2)(1-\lambda x^2)}
                                      \mathcal D(x).
```
The factor
```math
d_0(x)=\prod_{j\ge0}\frac{(1-\lambda q^{2j}x^2)
                             (1-\lambda q^{2j+2}/x^2)}
                            {(1-\lambda q^{2j+1}x^2)
                             (1-\lambda q^{2j+3}/x^2)}
```
is analytic and nonzero on $`q/X<|x|<X`$. Its ratio $`d_0(qx)/d_0(x)`$ is precisely the fraction after $`x^2`$. Thus $`V=\mathcal D/d_0`$ satisfies $`V(qx)=x^2V(x)`$. The Laurent coefficient recurrence $`q^n V_n=V_{n-2}`$ forces $`V=0`$, since a nonzero coefficient would imply superexponential growth at the positive end. As $`h`$ is nonvanishing throughout an initial annulus containing $`q\le|x|\le1`$, (2) gives $`\tilde h/h`$ invariant under $`x\mapsto qx`$ on the overlap. Its Laurent series is constant. This proves uniqueness even before specifying the normalization, up to a scalar.

In particular the operator in (6) of the joint-reflections note has zero kernel at these $`q`$ on either stated Laurent space, since a homogeneous solution would have zero constant coefficient. It has index zero by the compact perturbation there. The constructed solution is in both spaces by the larger annulus, so it agrees with the Fredholm branch and this branch has no pole at these real $`q`$.

## 4. Limiting density

Define the even analytic potential
```math
P(t)=-2\sum_{n\ge1}\frac{\sigma_n(1)}n\cos(nt).
```
By (5), on the interval $`0\le t\le\pi`$,
```math
P'(t)=t-\arccos v .
```
On the central circle (9) gives
```math
h(\sqrt q e^{it})= c_\tau \exp(P(t)/\tau+B_\tau(t)),
                            \qquad \|B_\tau\|_{C^2}=O(1).            \tag{10}
```
In fact the cosine coefficients in the exponent are $`-\sigma_n(q)/\sinh(n\tau/2)`$. Use (8), $`1/\sinh z\le1/z`$ for $`z>0`$, and the boundedness of $`1/\sinh z-1/z`$ there. This estimate also holds analytically on a fixed smaller strip.

The derivative has the sign of $`a/2-\cos t`$ in the open interval. The only maxima are possible at the two endpoints. Their difference $`P(\pi)-P(0)`$ is strictly increasing in $`a`$ by the formula for $`v`$, and zero when $`a=0`$ by the substitution $`t\mapsto\pi-t`$. Their curvatures are
```math
P''(0)=1-\sqrt{1+\frac{4\lambda(2-a)}{(1-\lambda)^2}},\qquad
 P''(\pi)=1-\sqrt{1+\frac{4\lambda(2+a)}{(1-\lambda)^2}}.
```
They are strictly negative. When $`a=0`$ the substitution $`x\mapsto-x`$ gives another normalized solution and hence the same one by uniqueness. Equations (9)–(10) therefore prove the stated limiting masses, and
```math
\log c_\tau=-P_{\max}/\tau-\tfrac12\log\tau+O(1),
       \qquad P_{\max}=\max\{P(0),P(\pi)\}.
```
For detail, off small fixed neighborhoods of the maxima the exponential is smaller by $`e^{-c/\tau}`$ for some $`c>0`$. At a maximizing $`t_0`$ substitute $`t=t_0+\sqrt\tau\,z`$ in circular coordinates. The difference $`B_\tau(t)-B_\tau(t_0)`$ tends to zero locally uniformly, and the quadratic upper bound on $`P-P_{\max}`$ gives Gaussian domination. The conditional law of $`z`$ thus tends to the centered Gaussian of variance $`-1/P''(t_0)`$. In particular every fixed positive Laurent coefficient tends to $`(-\operatorname{sgn}a)^n`$ for $`a\ne0`$, or $`(1+(-1)^n)/2`$ for $`a=0`$.

## 5. Positive real transport to the two endpoint factors

Put $`x=e^s`$, $`0\le s\le S=\log X`$, and in this section use $`u=\cosh s`$ in the definitions of $`D,v`$ of §1. For $`0<s<S`$ one has $`D>0`$ and $`v>u>1`$, since
```math
v-u=\frac{2\lambda(1-u^2)(a-2u)}D .
```
Write $`\kappa(s)=\operatorname{arcosh} v`$ and
```math
\Lambda_\pm(s)=(1-\lambda x^2)
                                               e^{\pm\kappa(s)-s}. \tag{11}
```
The larger function is smooth and strictly positive up to both endpoints. At $`s=0`$ this follows by the analytic odd choice of $`\kappa`$ near zero, positive for $`s>0`$. At $`s=S`$ write
```math
\psi=(1-\lambda x^2)v
       =\frac{(1-\lambda)^2 u+2\lambda(1-u^2)a}{1-\lambda/x^2},
 \qquad \Lambda_\pm=x^{-1}
          \left(\psi\pm\sqrt{\psi^2-(1-\lambda x^2)^2}\right).
```
Then $`\psi(S)>0`$, and
```math
\Lambda_+(S)=\frac{1-\lambda}{1+\lambda}
                                   (1+\lambda-a\sqrt\lambda),
                        \qquad \Lambda_-(S)=0.                     \tag{12}
```

We prove the logarithmic derivative estimate
```math
\frac{d}{ds}\log \mathfrak h(s)
             =\frac{\log\Lambda_+(s)}{\tau}+O(1),\qquad
 \mathfrak h(s)=(\lambda q e^{2s};q^2)_\infty h(e^s),              \tag{13}
```
uniformly up to and including $`S`$, with $`\mathfrak h>0`$. First, on a fixed short interval starting at zero, (9)–(10) imply
```math
\frac{d}{ds}\log h(e^s)
                   =\frac{\kappa(s)-s}{\tau}+O(1).
```
Indeed $`t=-i(s+\tau/2)`$ in (10), and (5) continues with $`\arccos v=-i\kappa(s)`$ at $`t=-is`$. On this short interval the product in (13) contributes
$`\log(1-\lambda e^{2s})/\tau+O(1)`$ to the logarithmic derivative by summing the geometric series for the logarithm, or by the midpoint integral estimate. The factors are positive, so (13) holds there.

To propagate to $`S`$ use the exact matrix identity for the pair in (2), writing $`Y(x)=(h(x),J(x))^{\mathsf t}`$,
```math
(1-\lambda q x^2)Y(x)=\mathcal B_q(s)Y(qx),\qquad
   \mathcal B_q(s)=
     \begin{pmatrix}
        -M_q(1/x)/C(1/x)&1/C(1/x)\\
        (1-\lambda qx^2) A_q(x)-M_q(x)M_q(1/x)/C(1/x)&M_q(x)/C(1/x)
     \end{pmatrix}.                                                \tag{14}
```
This follows by first solving (2) at $`1/x`$ and then substituting at $`x`$, using $`Y(1/x)=Y(qx)`$. On any $`[s_0,S]`$ with $`s_0>0`$ the matrix is smooth even at $`q=1`$. At $`q=1`$ its trace and determinant are $`2(1-\lambda x^2)v/x`$ and $`(1-\lambda x^2)^2/x^2`$, by substitution, so the eigenvalues are (11). The dominant line has slope
```math
F_+(s)= C(1/x)\Lambda_+(s)+M_1(1/x).
```
On the initial interval this agrees with the continuation of $`U_*`$. Indeed $`G_*(e^s)=e^{s-\kappa(s)}`$ and $`G_*(1/x)=G_*(x)^{-1}`$ by (5). In particular $`J(e^s)/h(e^s)=F_+(s)+O(\tau)`$ there, also in the first derivative by analyticity.

For clarity, let $`b_q(s,z)`$, $`c_q(s,z)`$ be the first and second coordinates of $`\mathcal B_q(s)(1,z)^{\mathsf t}`$, and set $`T_q=c_q/b_q`$. On the graph $`z=F_+(s)`$ the first coordinate at $`q=1`$ is $`\Lambda_+(s)>0`$, and
```math
\partial_z T_1(s,F_+(s))=\Lambda_-(s)/\Lambda_+(s).
```
On the compact interval $`[s_0,S]`$ this ratio is bounded strictly below 1 in absolute value. Thus in a fixed tube around this graph the first coordinate stays positive and $`|\partial_z T_q|\le\theta<1`$ for all sufficiently small $`\tau`$. Choose $`s_0`$ inside the initial interval. Write $`Z(s)=J(e^s)/h(e^s)`$ where defined. Iterating
```math
Z(s)=T_q(s,Z(s-\tau))
```
from the initial interval proves positivity of $`h(e^s)`$ and $`\|Z-F_+\|_\infty=O(\tau)`$ on $`[s_0,S]`$. In fact the error at each step is at most $`\theta`$ times the preceding error plus $`O(\tau)`$ by smoothness of $`T_q,F_+`$. This keeps all inputs in the tube. Differentiating the same recursion, subtract the derivative of $`F_+(s)=T_1(s,F_+(s))`$. The coefficient on the preceding derivative error has absolute value at most $`\theta`$, and the other errors are $`O(\tau)`$ by the just-established value bound and smoothness. This proves the same estimate in $`C^1`$.

By (14) and the product ratio in (13),
```math
\log\mathfrak h(s)-\log\mathfrak h(s-\tau)
         =\log b_q(s,Z(s-\tau))=\log\Lambda_+(s)+O_{C^1}(\tau).
```
After differentiation the error in (13) therefore changes by $`O(\tau)`$ at each step, by Taylor's formula for $`\log\Lambda_+`$. There are $`O(1/\tau)`$ steps. This proves (13) throughout the interval.

At $`s=S`$, $`A_1(X)=0`$, so the dominant slope is
```math
F_+(S)=m_1(X)=(1-\lambda)(1+\lambda-a\sqrt\lambda).
```
Equation (13) and the $`C^1`$ bound for $`Z`$ now give
```math
\frac{K_p(\sqrt q)}{H_p(q)}
   =\big(F_+(S)+O(\tau)\big)\,\Lambda_+(S)^{-1/2}(1+O(\tau))
                           \frac{(q;q^2)_\infty}{(q^2;q^2)_\infty}.
```
The reciprocal of the product ratio is
$`\sum_{j\ge0}q^{j(j+1)/2}`$ by the Jacobi triple product, and this sum is asymptotic to $`\sqrt{\pi/(2\tau)}`$ by a Gaussian Riemann sum. Substituting (12) gives (1), including the sign since all the displayed main factors are positive.

Finally set
```math
\mathcal L_p=P(0)-P_{\max}
                   +\int_0^S\big(\kappa(s)-s\big)\,ds .
```
The endpoint singularity in this integral is logarithmic. We obtain
```math
\log H_p(e^{-\tau})=\frac{\mathcal L_p}{\tau}
                                  -\tfrac12\log\tau+O(1),\qquad
      \log K_p(e^{-\tau/2})=\frac{\mathcal L_p}{\tau}+O(1).          \tag{15}
```
Indeed integrate (13), use (10) at $`x=1`$, and subtract the logarithm of the ratio of the products in (13) at $`S`$ and 0. That logarithm is
```math
\frac1\tau\int_0^S\log(1-\lambda e^{2s})\,ds
                             +O(1).
```
This last estimate is the midpoint sum of the logarithm at arguments $`S-(j+1/2)\tau`$ and $`-(j+1/2)\tau`$ extended leftwards. On the cell next to $`S`$ subtract $`\log(S-s)`$ and integrate that term explicitly. On subsequent cells the second-derivative bound $`O((S-s)^{-2})`$ gives summed midpoint error $`O(\sum_{j\ge1}j^{-2})`$ in the sum. The far tail decays exponentially. This proves the first estimate in (15), and (1) gives the second.

The argument treats each odd good prime separately and uses the strict inequality $`|a|<2`$. It shows that the two local evaluations carry the same exponential scale. It does not control the global continuation when $`\tau=2u\log p`$ with $`u`$ tending to zero simultaneously over all $`p`$.

## 6. The remaining normalization and its two competing contributions

The exact ratio in [`half-step.md`](half-step.md) independently yields (1). The constant $`Z`$ of [`q-hahn.md`](q-hahn.md) cancels from that ratio. Here we examine $`Z`$ itself. Keep $`\lambda=1/p`$ fixed and allow the real spectral parameter $`a`$ to vary in $`(-2,2)`$. With
```math
D_q(X)=(q,\lambda^2 q^3;q^2)_\infty
```
one has $`Z(a,q)=1/(D_q(X)H_p(q))`$ by (3) of the series note, with the dependence of $`H_p`$ on $`a`$ understood. In particular $`Z`$ is positive for each fixed $`a`$ and $`q`$ sufficiently close to 1. Neither the equations nor their normalized solution distinguish different quadratic pencils or torsors giving the same $`p,a`$.

Let $`L=\sinh^2 S=(1-\lambda)^2/(4\lambda)`$ and
```math
Q_a(u)=\big(L+(1-u)(1+a/2)\big)\big(L+(1+u)(1-a/2)\big).
```
Write $`P_a`$ for the potential in §4 and $`\kappa_a`$ for the inverse hyperbolic cosine in §5. Since
```math
1-v^2=\frac{(1-u^2)Q_a(u)}{(L+1-u^2)^2},
```
differentiation and the substitutions $`u=\cos t,\cosh s`$ give
```math
\begin{aligned}
 \partial_a(P_a(\pi)-P_a(0))&=\frac12\int_{-1}^{1}
                                          \frac{du}{\sqrt{Q_a(u)}},\\
 \partial_a\int_0^S(\kappa_a(s)-s)\,ds
                &=-\frac12\int_1^{\cosh S}\frac{du}{\sqrt{Q_a(u)}} .
 \end{aligned}                                                      \tag{16}
```
The factors of $`Q_a`$ are positive throughout this range. For example the first is at least $`(\cosh S-1)(\cosh S-a/2)`$ at its right endpoint. These identities justify differentiation through the endpoint singularity. By (15) and the midpoint estimate also applied to $`\log D_q(X)`$,
```math
\lim_{\tau\downarrow0}\tau\log Z(a,e^{-\tau})
          =\frac{\pi^2}{12}+\frac12\operatorname{Li}_2(\lambda^2)
                           -\mathcal L_p(a).                        \tag{17}
```
Here $`\operatorname{Li}_2(t)=\sum_{k\ge1}t^k/k^2`$. Formula (16) shows that (17) has a positive derivative jump at zero, of size $`\arcsin(1/(L+1))`$. The potential stays analytic as the dominant maximum switches.

There is a more precise limit at the switch. Set
```math
\eta=\sqrt\lambda,\qquad
       c=\tfrac12\arcsin\!\left(\frac{4p}{(p+1)^2}\right).
```
Then, locally uniformly for $`z\in\mathbb C`$,
```math
\boxed{\displaystyle
         \lim_{\tau\downarrow0}
          \frac{Z(\tau z,e^{-\tau})}{Z(0,e^{-\tau})}
                          = e^{z\arctan\eta}\cosh(cz).}              \tag{18}
```

**Analytic parameter estimates.** Work on a fixed small complex disk about $`a=0`$, allowing passage to a smaller disk in derivative bounds. In (7) complexify the real polynomial expressions in $`a`$. For example $`\Re M_q`$ means $`(M_q(x)+M_q(1/x))/2`$ on the original unit circle, and the two imaginary terms are complexified in the same way. Thus (3) becomes
```math
(F(x)-M_q(x))(F(1/x)-M_q(1/x))=A_q(x)A_q(1/x).
```
The root in (4) continues holomorphically, with positive branch at $`a=0`$. The coefficients of the pole operators and their analytic remainders vary holomorphically, with the same exponential widths on a small disk. The bounded inverse at zero from (6) persists there uniformly in small $`\tau`$ by norm perturbation. The contractions in §2 then have uniform constants, so their limits are holomorphic in $`a`$. For (8), the reciprocal identity for $`G_q`$ replaces the modulus condition and the logarithm still has zero constant term. The bounds on the coefficients and their errors persist uniformly by the same analytic norms. For (14), the branches and the positive spectral gap at $`a=0`$ continue to a tube in which the scalar $`b_q`$ stays nonzero and $`|\partial_z T_q|<1`$. This gives the same transport estimates, with every logarithm fixed by continuation from zero.

Let $`\widehat h_a`$ denote (9) before multiplying by $`c_\tau`$. Define
```math
I_\tau(a)=\frac1{2\pi}\int_{-\pi}^{\pi}
                   \exp(P_a(t)/\tau+B_{\tau,a}(t))\,dt,\qquad
    A(a)=P_a(0)+\int_0^S(\kappa_a(s)-s)\,ds .
```
Then $`I_\tau(a)`$ is the Laurent constant coefficient of $`\widehat h_a`$, and
```math
Z(a,q)=\frac{I_\tau(a)}{D_q(X)\widehat h_a(X)},\qquad
          \log\widehat h_a(X)=A(a)/\tau+O(1).                      \tag{19}
```
The error is holomorphic and uniformly bounded on a fixed disk, by (10) and (13) with the product estimate of §5. The first identity follows from uniqueness for real $`a`$, and hence holds by continuation. In particular its denominator is nonzero throughout the small disk. To see holomorphy on the series side directly, in the three-term recurrence of the series note the coefficients for its monic polynomials tend to those of $`r_{n+1}=a r_n-r_{n-1}`$ at each fixed $`q`$. For $`|a|\le1/4`$, induction bounds the polynomials by $`O_q((3/2)^n)`$, after starting sufficiently far in the recurrence. Since $`3\eta q/2<1`$, the series and its Laurent coefficient then converge normally.

**Two maxima.** The potentials have zero mean and $`P_{-a}(t)=P_a(\pi-t)`$, by their derivative formula. At $`a=0`$, $`Q_0(u)=(L+1)^2-u^2`$, so (16) gives
```math
\partial_a P_a(0)|_{a=0}=-c,\qquad
   \partial_a P_a(\pi)|_{a=0}=c,\qquad
   A'(0)=-\tfrac12\arcsin(1/\cosh S)=-\arctan\eta .
```
The uniform analytic bounds and Cauchy's estimate give
$`B_{\tau,\tau z}-B_{\tau,0}=O(\tau |z|)`$ uniformly on bounded $`z`$-sets. The ratio $`I_\tau(\tau z)/I_\tau(0)`$ is the expectation, against the positive density of §4 at $`a=0`$, of a function tending uniformly to $`\exp(z\,\partial_a P_a(t)|_{a=0})`$ on these sets. The limit is therefore $`\cosh(cz)`$. The second formula of (19) gives the other factor of (18), again by Cauchy's estimate on its bounded error.

## 7. An obstruction to a product formula uniform in the trace

For each sufficiently small real $`\tau>0`$ the analytic function $`a\mapsto Z(a,e^{-\tau})`$ has simple zeros $`a_\tau^\pm`$ with
```math
a_\tau^\pm/\tau\ \longrightarrow\
                                  \pm i\pi/(2c).                   \tag{20}
```
This follows by applying Rouché's theorem in small disjoint circles in the $`z`$-plane to (18). These two limits are transcendental. Indeed $`\theta=2c`$ has rational sine $`4p/(p+1)^2`$ strictly between 0 and 1 and different from $`1/2`$. If $`\theta/\pi`$ were rational then $`2\sin\theta`$ would be a rational algebraic integer, impossible. If $`\theta/\pi`$ were algebraic irrational, Gelfond–Schneider applied to $`(-1)^{\theta/\pi}`$ with logarithm $`i\pi`$ would contradict algebraicity of $`e^{i\theta}`$.

Here is one precise excluded class of product formulas. Fix $`p`$, and allow an arbitrary nonzero scalar depending only on $`q`$, an algebraic meromorphic prefactor which is a quotient of analytic algebraic germs in $`(a,q)`$ at $`(0,1)`$, and finitely many factors to integer powers of the form
```math
\big(q^\nu R(a,q)\,;\,q^d\big)_\infty,\qquad
            d>0,\quad d,\nu\in\overline{\mathbb Q},                \tag{21}
```
where $`R`$ is analytic at $`(0,1)`$ with algebraic Taylor coefficients. All factors must define nontrivial meromorphic expressions, with identically zero factors omitted after any formal cancellations. Such a formula cannot represent $`Z(a,q)`$ as an analytic family in $`a`$ for all small positive $`\tau`$. This includes the usual simple Euler products built from geometric progressions with algebraic parameters. It allows arguments tending to 1 and arguments outside the unit disk.

To prove this, any zero in (20) must be a zero of a numerator factor, after moving negative powers to the denominator. An $`a`$-independent scalar is nonzero and finite after meromorphic cancellation, since $`Z(0,q)\ne0`$ and nontrivial factors are nonzero at generic $`a`$. Avoid any exceptional parameter values for purely $`q`$-dependent factors. For an analytic prefactor expand at $`a=\tau z,\ q=e^{-\tau}`$. The first nonzero coefficient in $`\tau`$ is a polynomial in $`z`$ with algebraic coefficients. Thus a bounded scaled zero has an algebraic limit along any convergent subsequence. For (21) a zero requires
```math
R(\tau z,e^{-\tau})=\exp(\tau(\nu+dj)),
                                 \qquad j\in\mathbb Z_{\ge0}.       \tag{22}
```
It follows that $`R(0,1)`$ is real and at least 1. If equal to 1 then $`j`$ is bounded by the first-order estimate on the left. After taking a fixed $`j`$ the same power series argument applies, to the difference in (22).

For completeness, select one sequence of $`\tau`$'s to handle all the remaining factors. For each with $`r_0=R(0,1)>1`$ put $`l=\log(r_0)/d>0`$. For a list of $`k\ge1`$ such numbers, simultaneous Dirichlet approximation gives unbounded positive integers $`T_0`$ for which each $`l T_0`$ differs from an integer $`j_l`$ by $`O(T_0^{-1/k})`$. For a bounded set of returned denominators one instead has exact common multiples, which give the same conclusion. Put $`1/\tau=T_0+T_0^{-\epsilon}`$ for $`0<\epsilon<1/k`$, allowing a perturbation $`o(T_0^{-\epsilon})`$ to avoid exceptional values if needed. Then
```math
l/\tau-j_l=l\tau^\epsilon(1+o(1)).
```
For a bounded scaled zero as in (22), $`j-j_l`$ is bounded and can be held fixed at an integer $`b`$ on a subsequence. The right side of (22) is now
```math
r_0\big(1+\tau(\nu+db)
                      -dl\,\tau^{1+\epsilon}(1+o(1))\big).
```
If the difference of first-order coefficients is a nonzero polynomial in $`z`$, the limit must be algebraic. If it vanishes identically, the nonzero term of order $`\tau^{1+\epsilon}`$ cannot be matched by the analytic remainder $`O(\tau^2)`$ on the left. The finite list allows passage to one fixed numerator factor along a subsequence. This contradicts (20) and proves the exclusion.

This is an obstruction for a family near trace zero. It does not rule out products at isolated traces, sums of products, or more general special functions. In particular the argument does not treat the actual discrete list of elliptic traces as an open set of spectral parameters.

## 8. Universal formulas at the actual good primes of one curve

For natural proposed formulas the family obstruction does imply a result for the discrete elliptic traces. Fix **one** elliptic curve over $`\mathbb Q`$. Let $`Z(\eta,a;q)`$ denote the same normalization with its $`\eta`$-dependence displayed. There is no universal finite product giving this function at a density-one set of good primes of that curve under the following hypotheses on the product.

* After $`q=t^N`$ for some fixed positive integer $`N`$, its Laurent germ at $`t=0`$ has coefficients rational in $`\eta,a`$ over $`\overline{\mathbb Q}`$, specializing to the actual coefficients at the primes in question, with at most finitely many exceptions per coefficient.
* For some $`\eta=1/\sqrt p`$ with $`p`$ an odd prime, the generic identity of these germs in the variable $`a`$ specializes and continues to $`0<q<1`$ near 1 and to a neighborhood of $`a=0`$. There the proposed expression has the form excluded in §7.

The second condition here requires that the **formulas** admit the indicated specialization and continuation. The claimed identity at generic $`a`$ will be deduced. For instance both conditions hold for a fixed finite product or quotient of
```math
(t^{k} R(\eta,a,t);t^{d})_\infty,\qquad k,d\in\mathbb Z_{>0},
```
with a rational prefactor, when $`R`$ is rational over $`\overline{\mathbb Q}`$, regular at $`t=0`$ on the specializations and regular near some $`(1/\sqrt p,0,1)`$ for the common list. For fixed generic $`a`$, poles of rational parameters inside the disk can be bypassed, since the products converge normally on compact subsets away from those poles. One may also use conjugate parameters with rational symmetric coefficient expressions, for example the two roots for $`1-a\eta v+\eta^2v^2`$, analytic on the chosen branch near $`a=0`$. The conditions exclude unconstrained separate scalars depending on each prime.

To prove this, the coefficients of $`Z(\eta,a;q)`$ at $`q=0`$ are polynomials in $`\eta,a`$. Indeed in the series for $`g`$ in [`q-hahn.md`](q-hahn.md), the $`n`$-th multiplier is $`(\eta q)^n r_n(a)/N_n`$ with the monic recurrence and $`N_n`$ of §2 of [`half-step.md`](half-step.md) at $`A=-\eta\sqrt q,\ B=\eta\sqrt q,\ C=-\eta q`$. The recurrence coefficients are polynomial in $`q,\eta`$, since the half powers cancel in pairs, and $`N_n`$ has constant term 1. The Newton polynomial factors have no negative powers of $`q`$. The reciprocal of $`D(x)`$ also has coefficients Laurent polynomial in $`x`$ and polynomial in $`\eta`$. Taking the constant coefficient in $`x`$ therefore uses finitely many terms at each order. The formal computation gives the analytic germ by normal convergence on a fixed circle for $`q`$ small, or directly by the geometric bound from the recurrence.

The pairs $`(p,a_p)`$ are Zariski dense on every density-one set of good primes. Indeed embed the coefficient field of a putative polynomial relation into $`\overline{\mathbb Q}_\ell`$ and use the continuity of trace and determinant on the elliptic Tate image. A nonempty open conjugacy condition contains one coming from a finite quotient of positive Chebotarev density. Hence the relation holds on the full image if it holds on that set of primes. In the non-CM case the open image contains independent diagonal units sufficiently near 1. In the CM case choose $`\ell`$ split in the CM field and use openness over that field in the split Cartan. Thus the polynomial would vanish at $`(xy,x+y)`$ on a product of open sets of units, forcing it to vanish identically. The pairs $`(p^{-1/2},a_p p^{-1/2})`$ are likewise Zariski dense. For a nonzero polynomial $`G`$, the product $`G(T,TY)G(-T,-TY)`$ is nonzero and polynomial in $`T^2,Y`$, so substituting $`T^2=1/X`$ and clearing the denominator gives a nonzero polynomial in $`X,Y`$.

Now compare germs coefficient by coefficient. The density just proved makes every rational coefficient identity an identity in the two parameters. Specializing and continuing at the prime in the second hypothesis yields a product representation in the trace family, contrary to (20)–(22). Thus even an identity valid only at the actual good primes cannot take this universal form.

This argument gives no independent formula for the arithmetic leading constant. It isolates a limitation of universal product evaluations of the individual normalization, while the exact half-step ratio is consistent with all these results.

## 9. Torsor information in the angular boundary

The scalar $`Z`$ has forgotten the individual pencil. The angular weight in (2) of [`joint-reflections.md`](joint-reflections.md) retains a local statistic of that pencil. We start with $`m=2`$. Let $`\xi\in\operatorname{Sel}_2(E)`$ and use the resulting locally soluble genus-one double cover with binary quartic $`F_\xi`$. At a good odd prime outside the finite exceptional set write $`r_{\xi,p}`$ for the number of rational branch directions over $`\mathbb F_p`$. Use angular probability measure on the primitive vectors and let $`\Pi_1`$ be conditional expectation on the projective line modulo $`p`$ minus the constant projection.

Take $`x=\sqrt q\,e^{it}`$, $`z=x/\sqrt p`$. In the notation of §§1–4 set
```math
\beta=\sqrt{1+\frac{4\lambda(2+|a|)}{(1-\lambda)^2}}-1,\qquad
   n_*=\begin{cases}1&a\ne0,\\2&a=0.\end{cases}
```
Then
```math
\boxed{\displaystyle
   \lim_{\tau\downarrow0}\sqrt\tau\int_{-\pi}^{\pi}
             \|\Pi_1 G^\xi_x\|_2^2\,\frac{dt}{2\pi}
     =\frac{\lambda\sqrt{\pi\beta}}{n_*}
           \left(1-\frac{r_{\xi,p}}{p+1}
                             -\frac{a_p^2}{(p+1)^2}\right).}        \tag{23}
```
Indeed all terms at depths $`j\ge2`$ have zero conditional mean at depth one by the root lifting computation of [`pencil-reflection.md`](pencil-reflection.md). At depth one $`R_1-R_0=\chi(F_\xi)`$, with $`\chi(0)=0`$, of mean $`-a_p/(p+1)`$. Its second moment is $`1-r_{\xi,p}/(p+1)`$. Thus $`\Pi_1 G_x^\xi=h(x)z(\chi(F_\xi)+a_p/(p+1))`$, and $`|z|^2=\lambda q`$. Apply the Gaussian proof of §4 both to the unnormalized density and its square. Each peak has curvature $`-\beta`$ and carries mass $`1/n_*`$, so $`\sqrt\tau\int h(\sqrt q e^{it})^2dt/(2\pi)\to\sqrt{\pi\beta}/n_*`$. This proves (23).

For any $`m\ge2`$ use the standard description of $`\xi\in S_m:=\operatorname{Sel}_m(E)`$ by a locally soluble genus-one torsor $`X_\xi`$ and a rational degree-$`m`$ line bundle $`B_\xi`$. The associated complete linear system $`|B_\xi|`$ has dimension $`m-1`$. For clarity, twisting $`E`$ by the translation cocycle in $`E[m]`$ preserves the class of $`m(O)`$. The line bundle descends since the Brauer obstruction of this rational divisor class vanishes at every completion by local solubility and hence vanishes globally by Brauer reciprocity. Conversely choosing $`P`$ over the algebraic closure with $`m(P)`$ in the linear system gives this translation cocycle. The geometric points with this property form an $`E[m]`$-torsor of class $`\xi`$, up to a harmless common negation convention.

At every sufficiently good prime $`p\nmid m`$, define $`r_{\xi,p}^{(m)}`$ to be the number of rational divisors of the form $`m(P)`$ geometrically in the reduced linear system. A singleton support stable by Frobenius is rational. Hence this is the number of fixed points of Frobenius on the $`m^2`$-element torsor. In degree two this is exactly $`r_{\xi,p}`$ in (23). In larger degrees this uses a separate total-contact statistic, with no assertion that the quadratic reflection equation extends to those degrees. The support condition can be read from the numbers of distinct support points over $`\mathbb F_{p^j}`$ for $`1\le j\le m`$. They are all one exactly when the geometric support is a singleton, since any other closed point would have degree at most $`m`$.

**Example of angular orthogonality.** If the mod-2 image is $`S_3`$, the functions $`p\mapsto r_{\xi,p}-1`$ for nonzero $`\xi\in S_2`$ are orthonormal for relative prime averages. In fact $`H^1(S_3,E[2])=0`$ by the normal subgroup of order three, whose invariants and first cohomology both vanish. The restriction of each nonzero class to the elliptic kernel is onto by simplicity. For $`\xi\ne\xi'`$ nonzero, their joint restriction is onto two copies of the plane. Otherwise a scalar relation between the columns would follow by simplicity and scalar endomorphisms. For one torsor this gives the full affine group on four points, doubly transitive, so the average of the squared fixed-point count is 2 and its mean is 1 by orbit counting. For two distinct classes the product torsor is transitive, so the average product of their fixed-point counts is 1. Chebotarev gives the asserted orthogonality. Averaging $`r_{\xi,p}-1`$ over each coset representing a nonzero class in $`\mathrm{Ш}(E)[2]`$ thus gives mutually orthogonal functions of squared norm $`2^{-r}`$, since $`|E(\mathbb Q)/2E(\mathbb Q)|=2^r`$ in this case.

## 10. Simultaneous contacts in every degree

Write $`A_m=E(\mathbb Q)/mE(\mathbb Q)`$ inside $`S_m`$ via Kummer theory. For any subgroup $`T\subseteq S_m`$ let $`\delta_m(T)`$ be the density **conditional on $`p`$ splitting completely in $`\mathbb Q(E[m])`$** of primes where $`r_{\xi,p}^{(m)}>0`$ for every $`\xi\in T`$. This is a condition on a finite family of linear systems. All these densities are positive by Chebotarev and unchanged by any finite exceptional set. At a split prime every count is either 0 or $`m^2`$.

There is a fixed positive integer $`B_E`$, independent of $`m`$, such that, putting $`d=\gcd(B_E,m)`$,
```math
\delta_m(T)=\delta_m(T[d])
                          \left(\frac{|T[d]|}{|T|}\right)^2,
 \qquad
 \boxed{\displaystyle
     \frac{|\mathrm{Ш}(E)[m]|}{|\mathrm{Ш}(E)[d]|}=
       \left(\frac{\delta_m(A_m)\,\delta_m(S_m[d])}
                  {\delta_m(S_m)\,\delta_m(A_m[d])}\right)^{1/2}.}  \tag{24}
```
In particular for $`m`$ prime to $`B_E`$, requiring contacts simultaneously for a list of classes has conditional density equal to the reciprocal square of the order of the subgroup they generate. Formula (24) covers composite moduli even when division fields for different primes intersect.

**The image constants.** Let $`G`$ be the full adelic elliptic image over $`\mathbb Q`$. For each $`\ell`$ choose a scalar with matrix $`s_\ell I`$, $`s_\ell\ne1`$, in the $`\ell`$-coordinate and identity in every other coordinate, lying in $`G`$. Put $`e_\ell=v_\ell(s_\ell-1)`$. Such elements exist by the adelic open image theorem in the non-CM case, and by openness in the product of CM unit groups over the CM field otherwise. They are central over $`\mathbb Q`$, and one can take $`s_\ell=-1`$ for all sufficiently large $`\ell`$.

Choose $`c_\ell\ge0`$ so that the $`\mathbb Z_\ell`$-algebra generated by the projection of $`G`$ contains $`\ell^{c_\ell}M_2(\mathbb Z_\ell)`$. In the non-CM case use openness, which gives every matrix direction by subtracting the identity from matrices in a principal congruence subgroup. For CM, over the rational local field the CM torus separates the two eigenlines over an algebraic closure. Complex conjugation interchanges the lines. Hence the algebra over the algebraic closure contains both diagonal idempotents and both matrix units off the diagonal. By dimension it is the full matrix algebra already over $`\mathbb Q_\ell`$, giving a finite-index lattice integrally. At sufficiently large primes the same argument works on the residual representation, since the full Cartan is present over the CM field and an element above conjugation swaps the two lines. Nakayama gives $`c_\ell=0`$ there. This step uses the image over $`\mathbb Q`$. The larger endomorphism ring over the algebraic closure alone would give an incorrect centralizer.

Take $`B_E=\prod_\ell\ell^{e_\ell+c_\ell}`$. This choice is finite, without a claim that it is minimal or effectively computed here.

**Proof of (24).** Set $`V=E[m]`$, $`J=\ker(G_{\mathbb Q}\to\operatorname{Aut}(V))`$. On $`J`$ evaluation of the cocycles gives a homomorphism
```math
J\longrightarrow W=\operatorname{Hom}(T,V)
```
independent of cocycle representatives, with image $`Y`$. It is equivariant for conjugation on $`J`$ and the elliptic action on the target, by the cocycle identity. The annihilator $`N`$ of $`Y`$ in $`T`$ consists precisely of the classes inflated from the image on $`V`$. On their $`\ell`$-primary part the central scalar identity
$`(s_\ell-1)c(g)=(g-1)c(s_\ell)`$
for these cocycles kills cohomology by $`\ell^{e_\ell}`$.

We claim $`B_E W\subseteq Y`$. Work on one primary component $`\ell^k\parallel m`$ and identify $`W_\ell`$ with two copies of $`T_\ell^\vee=\operatorname{Hom}(T_\ell,\mathbb Z/\ell^k)`$, where $`T_\ell`$ here denotes the primary subgroup. The two coordinate projections of $`Y_\ell`$ together generate the entire annihilator of $`N_\ell`$ in $`T_\ell^\vee`$ by the perfect finite duality. This annihilator contains $`\ell^{e_\ell}T_\ell^\vee`$. Since $`Y_\ell`$ is stable under the whole image algebra, the four matrix units multiplied by $`\ell^{c_\ell}`$ put each such projected value times $`\ell^{c_\ell}`$ separately into either coordinate. Thus $`\ell^{e_\ell+c_\ell}W_\ell\subseteq Y_\ell`$. The primary projections preserve the additive subgroup, proving the claim simultaneously.

Restriction $`W\to\operatorname{Hom}(T[d],V)`$ is onto with kernel $`B_E W`$. This can be checked one cyclic summand at a time by the elementary divisor theorem. Its restriction to $`Y`$ has image exactly the evaluation group for $`T[d]`$. On a split prime the simultaneous-contact condition on $`T`$ is precisely the zero evaluation in $`Y`$, since Frobenius acts by translation on each torsor. The conditional density is $`1/|Y|`$, by Chebotarev in the joint finite image. This proves the first formula in (24), using $`|W|=|T|^2`$. For the second, the Kummer sequence gives $`S_m/A_m=\mathrm{Ш}(E)[m]`$, and $`S_m[d]/A_m[d]=\mathrm{Ш}(E)[d]`$. For the latter surjectivity lift a class of $`\mathrm{Ш}(E)[d]`$ to $`S_d`$ and include $`E[d]\hookrightarrow E[m]`$. This preserves its Weil–Châtelet class and its local solubility, and the image is killed by $`d`$. Apply the first formula twice.

**Dimension at prime powers.** Suppose $`\ell\nmid B_E`$. For $`m=\ell^k`$ let $`d_k`$ be the dimension of the span of the contact count functions on the split primes, modulo equality at all but a density-zero subset of those primes. The span can be taken over $`\mathbb Q`$ or $`\mathbb C`$. Then $`d_k`$ is the number of cyclic subgroups of $`S_m`$, including the zero subgroup. Consequently with $`d_0=1`$,
```math
|S_{\ell^k}|-|S_{\ell^{k-1}}|
                    =\varphi(\ell^k)(d_k-d_{k-1}),\qquad
         |\mathrm{Ш}(E)[\ell^k]|=|S_{\ell^k}|/\ell^{kr}.                 \tag{25}
```
For this statement $`\ell=2,k=1`$ also works if the mod-2 image is $`S_3`$, by the separate inflation argument of §9.

To justify the count, $`Y=W`$ here. On $`W`$ each count divided by $`m^2`$ is the indicator of zero evaluation on the cyclic subgroup generated by $`\xi`$. A linear relation among these indicators on the primes is a relation on $`W`$ by Chebotarev, since the indicators are conjugacy invariant. After choosing coordinates of $`V`$, the dual of $`W`$ is $`S_m^2`$. The Fourier support of the indicator for a cyclic subgroup $`C`$ is precisely $`C\times C`$, by finite Fourier inversion on the annihilator of $`C`$. In a proposed nonzero relation choose a maximal subgroup under inclusion among those with nonzero coefficients. At a dual pair consisting of a generator of that group and zero, only its own term contributes. This is impossible and proves independence. The image algebra assumption gives $`E(\mathbb Q)[\ell]=0`$. The natural inclusion $`S_{\ell^{k-1}}\to S_{\ell^k}`$ identifies its source with the subgroup killed by $`\ell^{k-1}`$, by injectivity on cohomology from the vanishing of rational $`\ell`$-torsion and the exact sequences just used. The remaining elements have exact order $`\ell^k`$ and yield $`\varphi(\ell^k)`$ generators per new cyclic subgroup. This proves (25).

## 11. Basis-free Selmer summation of the split pole

Assume algebraic rank $`r>0`$. For each $`\xi\in S_m`$ sum over all reduced globally split $`D\in |B_\xi|(\mathbb Q)`$ with the same height $`H(D)`$ and maximal split orders at the finite exceptional set as in §4 of [`ideal-mean.md`](ideal-mean.md). Choose a single finite set large enough for the finite family, allowing additions. Write
```math
\mathcal D_{m,\xi}(u)=\sum_D H(D)^{-u},\qquad
 B_m(\xi)=\left(m!m^{r/2}\lim_{u\downarrow0}
                      u^{r(m-1)/2}\mathcal D_{m,\xi}(u)\right)^{1/(m-1)}
                          \left(\frac m{2\pi}\right)^{r/2}.
```
The positive root is understood for a positive argument, with value zero at zero. If $`d_E=|E(\mathbb Q)_{\rm tors}|`$ and $`R_E`$ uses the full canonical $`x`$-height convention, then
```math
\boxed{\displaystyle
 B_m(\xi)=\frac{d_E}{\sqrt{R_E}}\,\mathbf1_{A_m}(\xi),\qquad
 \frac1{|S_m|}\sum_{\xi\in S_m} B_m(\xi)^2
                   =\frac{d_E^2}{R_E\,|\mathrm{Ш}(E)[m]|}.}             \tag{26}
```
This does not choose a basis of points or a section of the map to $`\mathrm{Ш}(E)[m]`$.

For the proof, any globally split divisor forces a rational point on the underlying torsor. In the rational case identify the torsor with $`E`$. Its degree-$`m`$ class now prescribes a fixed sum $`P_\xi\in E(\mathbb Q)`$. The calculation in §4 of the ideal mean note works with this arbitrary sum. Indeed the local intersection formula and the omitted-place estimate there give the large-height quadratic form $`\frac12\sum_{i<j}h(P_i-P_j)`$ in $`\log H(D)`$, with $`h`$ the full canonical $`x`$-height. Each omitted-place error is bounded by $`\epsilon h(P_i-P_j)+O_\epsilon(1)`$ for every fixed $`\epsilon>0`$, so the full Gaussian is squeezed between fixed $`1\pm O(\epsilon)`$ rescalings up to bounded additive errors in the height. This also proves independence from enlarging the finite exceptional set.

In the real Mordell–Weil vector space put $`Y_i=P_i-P_\xi/m`$. Then $`\sum Y_i=0`$ and $`\sum_{i<j}h(P_i-P_j)=m\sum_i h(Y_i)`$. In the first $`m-1`$ variables the shape matrix, before the factor $`m/2`$, is $`I+\mathbf1\mathbf1^{\mathsf t}`$ tensored with the height matrix. Its determinant is $`m^r R_E^{m-1}`$. Any fixed translate of the lattice gives the same leading Gaussian integral by Riemann summation. There are $`d_E^{m-1}`$ torsion choices, then division by $`m!`$ for distinct unordered points. Collisions lie in finitely many translates of sublattices of smaller rank, so have strictly smaller order. This proves (26).

The contact profiles recover the correction to the root mean square in (26). First note that for $`M=\prod_{\ell\mid M}m_\ell`$, $`m_\ell=\ell^{v_\ell(M)}`$, the Chinese remainder isomorphism on Selmer groups carries $`A_M`$ to $`\prod_\ell A_{m_\ell}`$. Thus for any positive weights $`w_\ell`$ of sum one,
```math
B_M(\xi)=\prod_{\ell\mid M}
                                B_{m_\ell}(\xi_\ell)^{w_\ell}.
```
No limit over all degrees or supposition of independence of the splitting fields is needed. Formula (24) gives the exact scalar
```math
\mathcal C_m=
       \frac{1}{\sqrt{|\mathrm{Ш}(E)[d]|}}
       \left(\frac{\delta_m(S_m)\delta_m(A_m[d])}
                   {\delta_m(A_m)\delta_m(S_m[d])}\right)^{1/4}
       =\frac{1}{\sqrt{|\mathrm{Ш}(E)[m]|}},\qquad d=\gcd(m,B_E).           \tag{27}
```
The bounded correction in (27) can itself be expressed by finite descent as
$`|\mathrm{Ш}(E)[d]|=|S_d|/(d^r |E(\mathbb Q)[d]|)`$, with the trivial value 1 for $`d=1`$. This is a separate bounded-level input.

For the quadratic half-step calculation use $`H(u),K(u),\mathcal D(u)`$ of [`half-step.md`](half-step.md) with a common allowable finite excluded set $`S`$. The symbol $`S`$ here denotes a set of primes. Assume the analytic hypotheses of that note, including rank equality. Substituting (27) into its (10) gives
```math
\begin{split}
 &\lim_{u\downarrow0}\ \mathcal C_m\,
 \sqrt{\frac{8}{\zeta^S(2)\prod_{p\in S}L_p(E,1)^{-1}}}\,
       \mathcal D(u)\frac{H(u)}{K(u)}
       \cot\!\left(\frac{\pi}{4u}\right)
       \prod_{p\in S}\left(\frac{\pi}{4u\log p}\right)^{1/2}\\
 &\hspace{25mm}
      =\sqrt{\frac{C_E}{|S_m|}\sum_{\xi\in S_m} B_m(\xi)^2}
      =d_E\sqrt{\frac{C_E}{R_E|\mathrm{Ш}(E)[m]|}} .                     \tag{28}
 \end{split}
```
In particular the compensated limit is independent of enlarging $`S`$. When Sha is finite and $`m`$ kills it, the strong BSD target for (28) is $`\sqrt{\Omega_E\prod_p c_p(E)}`$. These formulas exhibit the exact finite-level torsor weighting of the split pole. They supply no independent reason that the weighted pole matches the continued residue with this target normalization.

## 12. Exact selection by finitely many primes

The density correction in (27) also has a finite version. Put
```math
T=A_m+S_m[d],\qquad
       G=\mathrm{Ш}(E)[m]/\mathrm{Ш}(E)[d],\qquad d=\gcd(m,B_E).
```
Thus $`S_m/T\simeq G`$. For a finite abelian group write $`d_{\rm gen}`$ for its minimum number of generators. Call a prime eligible here if it splits completely in $`\mathbb Q(E[m])`$, is outside all fixed exceptions, and every member of $`T`$ has a total-contact point there. Then there is a finite set $`\mathcal P`$ of eligible primes with
```math
\boxed{\displaystyle
             \prod_{p\in\mathcal P}\frac{r_{\xi,p}^{(m)}}{m^2}
                         =\mathbf1_T(\xi)\quad(\xi\in S_m).}         \tag{29}
```
The least size of such a set is $`\lceil d_{\rm gen}(G)/2\rceil`$. Any prescribed finite set can be avoided. Equivalently one can take all eligible primes up to a growing cutoff, since the product then stabilizes at (29) simultaneously for all classes.

To prove this, multiplication by $`B_E`$ identifies $`G`$ with $`B_E\mathrm{Ш}(E)[m]`$. For $`k=\lceil d_{\rm gen}(G)/2\rceil`$ embed this image in $`E[m]^k\simeq(\mathbb Z/m)^{2k}`$ by the elementary divisor theorem. Each coordinate character extends from the subgroup to all of $`\mathrm{Ш}(E)[m]`$ by finite character duality. Its values still have order dividing $`m`$. Composing the extended maps with the quotient $`S_m\to\mathrm{Ш}(E)[m]`$ and multiplying by $`B_E`$ gives $`k`$ members of $`B_E\operatorname{Hom}(S_m,E[m])`$ whose joint kernel is $`T`$. By §10 they belong to the actual evaluation image. Chebotarev realizes each on a split prime up to a common elliptic automorphism on its output, preserving its kernel. Infinitely many choices are available at each step. Conversely any family realizing (29) embeds $`G`$ by its joint evaluations in $`E[m]^{|\mathcal P|}`$, proving the lower bound. The empty product is valid for $`G=0`$.

For arbitrary $`m`$ this yields the basis-independent finite average
```math
\frac1{|S_m|}\sum_{\xi\in S_m} B_m(\xi)^2
       =\frac{d_E^2}{R_E\,|\mathrm{Ш}(E)[d]|}
            \frac1{|S_m|}\sum_{\xi\in S_m}
                     \prod_{p\in\mathcal P}\frac{r_{\xi,p}^{(m)}}{m^2}.
                                                                         \tag{30}
```
Indeed $`T/A_m=\mathrm{Ш}(E)[d]`$. When $`d=1`$ the contact product itself is the support of the split pole. The same is true in degree two with surjective mod-2 image by the separate evaluation argument of §9, using $`d=1`$ for that degree. Then (23) supplies all the local entries in (29)–(30) from the limiting first-depth norms.

If Sha is finite, the Cassels–Tate pairing on it is perfect and alternating. Hence it is abstractly a direct sum of pairs of equal cyclic groups. This structure also holds for $`G=B_E\mathrm{Ш}(E)[m]`$ as an abstract group, by applying the same subgroup operations separately to the two copies in every pair. Write $`G\simeq\prod_{i=1}^k(\mathbb Z/a_i)^2`$ in paired invariant factors $`a_i>1`$ dividing $`m`$. The proof of (29) permits the image to be exactly $`\prod_i E[a_i]\subset E[m]^k`$. The evaluations at the chosen primes are then independent uniform coordinates in these subgroups for a uniform Selmer class. In particular the normalized sum of the contact products in (30) is the product of the individual probabilities $`a_i^{-2}`$. The independent coordinates here come from the chosen embedding. In the general case of a prescribed finite set of split primes, the same average is simply the reciprocal of the cardinality of the joint evaluation image on $`S_m`$.

Neither the selection nor the density calculation equates the split asymptotic with the independently continued analytic side. Formula (28) states the remaining normalization precisely.

## 13. A finite real transform from contact counts

Assume Sha finite and take the paired invariant factors $`a_i`$ of $`G`$ and the split primes $`p_i`$ in §12 realizing these coordinates. Let $`v_i(\xi)\in E[a_i]`$ denote evaluation of $`\xi`$ at $`p_i`$. Although describing the evaluation uses a Frobenius representative, the following matrix needs only contact counts. Write $`x,y\in G`$, lifted to $`\xi,\eta\in S_m`$, and form
```math
N_i(x,y)=\sum_{u,v\bmod a_i} \frac{r^{(m)}_{u\xi+v\eta,p_i}}{m^2},
 \qquad D_i(x,y)=\frac{a_i}{\gcd(a_i,N_i(x,y))}.
```
The integer $`N_i`$ is the kernel size of $`(u,v)\mapsto u v_i(\xi)+v v_i(\eta)`$, independent of the lifts since evaluation kills $`T`$. Under any identification $`E[a_i]\simeq(\mathbb Z/a_i)^2`$, $`D_i`$ is the additive order modulo $`a_i`$ of the determinant of these two vectors. Indeed at a prime power $`\ell^e\parallel a_i`$, take the two Smith valuations $`j,k`$ truncated at $`e`$. The local kernel size is $`\ell^{j+k}`$, and the determinant has order $`\ell^{\max(0,e-j-k)}`$.

Let $`\mu`$ be the Möbius function and $`\varphi`$ Euler's totient. Use ordinary matrix multiplication on functions on $`G`$ with counting measure, and put
```math
\mathcal F(x,y)=\prod_{i=1}^k
               \frac{1}{a_i}\frac{\mu(D_i(x,y))}{\varphi(D_i(x,y))}.
                                                                         \tag{31}
```
This is real symmetric and has norm at most one. It is an involution on the subspace invariant under multiplying each coordinate by any unit of $`\mathbb Z/a_i`$, and vanishes on its orthogonal complement. Moreover
```math
\mathcal F\mathbf1=\sqrt{|G|}\,\mathbf1_0,\qquad
                \mathcal F\mathbf1_0=|G|^{-1/2}\mathbf1.             \tag{32}
```
To prove this, on one coordinate of size $`a_i^2`$ the matrix with entries
$`a_i^{-1}\exp(2\pi i\det(v,w)/a_i)`$
is a self-adjoint unitary involution by orthogonality of the characters and alternation of the determinant. Average over unit multiples of the determinant. A character value of order $`D`$ then averages to $`\mu(D)/\varphi(D)`$, by summing the primitive $`D`$-th roots. The average is the original matrix composed with projection to unit-invariant functions, and this projection commutes with the matrix since Fourier transformation exchanges a unit and its inverse. Tensor the coordinate identities. For $`G=0`$ take the identity on the one-point space. One may further average (31) over the finite list of distinct matrices obtainable with the prescribed paired invariant factors. This choice-free average is self-adjoint of norm at most one and still acts by (32) on the span of the two displayed vectors.

In degree two under the $`S_3`$ hypothesis, take $`d=1`$. With $`c_i(\xi)=r_{\xi,p_i}/4`$, the $`i`$-th entry factor in (31) is simply
```math
c_i(\xi)+c_i(\eta)+c_i(\xi+\eta)
                          -2c_i(\xi)c_i(\eta)-\tfrac12 .
```
This follows by considering zero, equal nonzero and distinct nonzero vectors in $`\mathbb F_2^2`$. Each of these entries uses only (23). Here the matrix is an involution on all functions. If 2 kills Sha, a choice of symplectic coordinates for the Cassels–Tate pairing realizes its normalized Fourier matrix in this way. The embedding used in §12 can be prescribed before applying Chebotarev, and changing the Frobenius choices in the two-dimensional residual coordinates preserves their determinants over $`\mathbb F_2`$.

The split pole in these coordinates is the root mean square over the fibers of $`S_m\to G`$,
```math
\mathcal B(x)=\left(\frac1{|T|}
                  \sum_{\xi\mapsto x}B_m(\xi)^2\right)^{1/2}
              =\frac{d_E}{\sqrt{R_E\,|\mathrm{Ш}(E)[d]|}}\mathbf1_0(x).
```
With $`b=\Omega_E\prod_p c_p`$ and assuming rank equality, the constant component amplitude from the continued mean in §5 of the ideal mean note is $`\mathcal A(x)=\sqrt{b/C_E}`$. Thus for $`m`$ killing Sha the proposed identity
```math
\mathcal F\mathcal A=\mathcal B       \tag{33}
```
is equivalent to strong BSD by (32). The local contact transform supplies the source, target support and multiplicity in this comparison. It does not show that analytic continuation of the globally summed kernels implements (31), or that their amplitudes satisfy (33).

There is a limitation on a direct positive-operator argument for (33). For $`0<w<1`$ real, the homogeneous angular Poisson operator in §1 of the joint-reflections note has strictly positive multipliers on constants and each exact depth. Its quadratic form is positive on locally constant inputs. The same holds for a tensor product at finitely many primes, and any compression using the same embedding on the two sides. For $`|G|>1`$ such positive forms cannot realize (31), which has eigenvalue $`-1`$ on $`\mathbf1-\sqrt{|G|}\mathbf1_0`$. Even the first equality of (32) is impossible for a positive contraction $`U`$. Indeed $`U^2\le U`$, so $`U\mathbf1=c\mathbf1_0`$ implies $`c^2\le c`$. This obstruction concerns same-embedding positive compressions. Distinct incoming and outgoing maps and operators with extra signed factors are outside its scope.
