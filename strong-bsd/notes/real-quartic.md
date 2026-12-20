# The real Fourier operator for the degree-two section series

> [Check of the two measures](split-sign-audit.md). Matching cutoffs does not produce a single continuous test for both constants. Their normalization remains open.

Supplement to [`ideal-mean.md`](ideal-mean.md) and [`order-ideals.md`](order-ideals.md). This concerns one real place. It constructs angular weights compatible with the two local transformations on $`w+s=1`$. It does not justify applying both transformations to the global series.

## 1. Normalizations and the result

Let $`F`$ be a real binary quartic with four distinct geometric roots and nonempty positive locus. On the unit circle use ordinary arc length $`d\theta`$, of total mass $`2\pi`$. All angular functions are even under the antipodal involution. Put
```math
I_+=\int_{S^1,\ F>0} F(\theta)^{-1/2}\,d\theta .
```
Write $`F(\theta)=F(\cos\theta,\sin\theta)`$ in angular coordinates. We use
```math
\mathcal F_\omega h(\xi)=\int_{\mathbb R^2}
                   e^{-2\pi i\det(v,\xi)}h(v)\,dv,
     \qquad
     \mathcal F_\omega[\|v\|^{-2w}f(v/\|v\|)]
                 =\|\xi\|^{2w-2}(T_w f)(\xi/\|\xi\|).             \tag{1}
```
Thus $`dv`$ is self-dual Lebesgue measure for the indicated character. Homogeneous functions in (1) are interpreted as tempered distributions. Write
```math
\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2),\qquad
  \Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s),\qquad
  G_j(w)=\frac{\Gamma_{\mathbb R}(w+j)}
                   {\Gamma_{\mathbb R}(1-w+j)}\quad(j=0,1).
```
Use $`j=0`$ on $`F>0`$ and $`j=1`$ on $`F<0`$.

For $`1/2<w<1`$ there is a positive continuous angular function $`g_w`$, unique up to normalization as a positive eigenfunction, and a positive $`\lambda(w)`$, such that
```math
\begin{aligned}
    f_w&=|F|^{1/2-w}
            \left(\mathbf1_{F>0}+\cot(\pi w/2)\mathbf1_{F<0}\right)g_w,\\
    T_w f_w&=\lambda(w)g_w,\\
    G_j(w)|F|^{w-1/2}f_w&=G_0(w)g_w .
 \end{aligned}                                                     \tag{2}
```
Equalities of angular functions with root singularities are taken almost everywhere. Normalize $`\int_{F>0} F^{-1/2}g_w\,d\theta=I_+`$. Then as $`s=1-w\downarrow0`$
```math
\begin{aligned}
        g_{1-s}&=1+O_F(s) \quad\text{uniformly},\\
        f_{1-s}&\longrightarrow\mathbf1_{F>0}F^{-1/2}
                                    \quad\text{in }L^1(S^1),\\
        \lambda(1-s)&=\frac{I_+}{2s}+O_F(1),\qquad
        \frac{\lambda(1-s)}{G_0(1-s)}
                             =\frac{I_+}{s^2}(1+O_F(s)).
 \end{aligned}                                                     \tag{3}
```
The negative-sign part of $`f_{1-s}`$ has $`L^1`$ norm $`O_F(s)`$. Both signatures are necessary for (2) whenever both occur. A nonnegative integrable weight of positive mass supported on $`F>0`$ has strictly positive Fourier image throughout $`F<0`$ for $`1/2<w<1`$.

On the complementary interval $`0<w<1/2`$ we take $`f_w=g_{1-w}`$, $`g_w=f_{1-w}`$, and $`\lambda(w)=\lambda(1-w)^{-1}`$. These choices satisfy the same equations. In particular
```math
f_w\to1\quad\text{uniformly},\qquad
       \lambda(w)\sim 2w/I_+,\qquad
       \lambda(w)/G_0(w)\sim w^2/I_+\quad(w\downarrow0).
```
At $`w=1/2`$ all even angular functions are fixed, and the eigenvalues on either side tend to one.

## 2. The two local transformations

For $`1/2<w<1`$ the operator in (1) has the positive kernel
```math
T_w f(\phi)=c(w)\int_0^{2\pi}
                |\sin(\theta-\phi)|^{2w-2}f(\theta)\,d\theta,
        \qquad c(w)=(2\pi)^{2w-2}\Gamma(2-2w)\cos(\pi(1-w)).     \tag{4}
```
Indeed the radial input is $`r^{1-2w}dr`$. Pair opposite directions to take the cosine, and use the Laplace integral with a damping $`e^{-\eta r}`$ before sending $`\eta`$ to zero. The damped kernel is bounded by a constant times the displayed power of the determinant, locally integrable in the output for each fixed nonzero input direction. This proves (4) distributionally for integrable angular functions. The kernel below will give continuous outputs.

On the mode $`e^{2in\theta}`$, the multiplier with our symplectic convention is
```math
M_n(w)=\pi^{2w-1}\frac{\Gamma(|n|+1-w)}{\Gamma(|n|+w)} .
                                                                    \tag{5}
```
For $`n=0`$ this follows by the beta integral in (4) and the duplication and reflection identities. For $`n\ge0`$, integrating the derivative of $`\sin^{2w-1}t\,\cos((2n+1)t)`$ from $`0`$ to $`\pi`$ gives $`M_{n+1}/M_n=(n+1-w)/(n+w)`$. The negative modes follow by reflection. The rotation implicit in the determinant is already included, so there is no alternating sign. The homogeneous identity for a fixed mode continues through $`0<\Re w<1`$ by integration against Schwartz test functions. Polynomial bounds in $`|n|`$ on closed substrips for $`w`$ in compact sets give the angular distribution identity. In particular $`T_{1-w}T_w=1`$, and $`T_{1/2}=1`$ on even functions. At the center the radial integral also gives half the delta mass in the determinant, which adds to a full value from the two opposite angular directions.

For a quadratic order the archimedean factor of its ideal zeta divided by $`\zeta(s)`$ is $`\Gamma_{\mathbb R}(s)`$ in the real split case and $`\Gamma_{\mathbb C}(s)/\Gamma_{\mathbb R}(s)=\Gamma_{\mathbb R}(s+1)`$ in the complex case. The discriminant contributes $`|F(v)|^{s/2}`$ if $`F`$ is the actual discriminant form. Thus the section functional equation replacing $`s`$ by $`1-s`$ multiplies the uncompleted term by
```math
|F(v)|^{1/2-s}
                 \frac{\Gamma_{\mathbb R}(1-s+j)}
                      {\Gamma_{\mathbb R}(s+j)} .
```
Exceptional finite-place changes to the discriminant must be treated separately at those places. On $`w+s=1`$, writing $`v=r\theta`$, the radial exponent changes from $`-2w`$ to $`2w-2`$, exactly as in (1). The angular multiplier is $`G_j(w)|F(\theta)|^{w-1/2}`$. By the gamma reflection identity
```math
\frac{G_0(w)}{G_1(w)}
            =\frac{\Gamma(w/2)\Gamma(1-w/2)}
                   {\Gamma((1-w)/2)\Gamma((1+w)/2)}
            =\cot(\pi w/2).                                      \tag{6}
```
This proves the last identity of (2) for the indicated $`f_w`$. Near $`w=1-s`$ the two factors are $`G_0(1-s)=s/2+O(s^2)`$ and $`G_1(1-s)=1/\pi+O(s)`$. Consequently the complex input has relative weight $`\tan(\pi s/2)=\pi s/2+O(s^3)`$. Although small at the input, it supplies the required nonzero output in the negative region after the section transformation.

## 3. The positive eigenfunction and the rank-one limit

Let $`b=w-1/2\in(0,1/2)`$. Denote by $`m_w`$ the multiplier of $`g_w`$ defining $`f_w`$ in (2), and consider $`K_w=T_w m_w`$ on continuous functions of $`\theta\bmod\pi`$. It is compact and strongly positive. For example choose $`p_0`$ with $`b<1/p_0<2b`$. The function $`m_w`$ belongs to $`L^{p_0}`$ because the real roots are simple. The convolution kernel of (4) belongs to $`L^{p_0/(p_0-1)}`$. Hölder's inequality and continuity of translations in the latter norm give a uniform bound and equicontinuity for the image of the unit ball. Positivity follows from (4) and $`m_w>0`$ almost everywhere. The compact positive operator theorem of Krein and Rutman gives a simple positive eigenvalue at the spectral radius with a strictly positive eigenfunction unique up to a scalar. This proves (2) with the stated normalization.

To take the endpoint, consider $`2s K_{1-s}`$ near $`s=0`$. It extends analytically in operator norm to a complex neighborhood of zero with value
```math
g\ \longmapsto\
           \mathbf1\int_{F>0}F(\theta)^{-1/2}g(\theta)\,d\theta.   \tag{7}
```
Indeed $`2s c(1-s)=1+O(s)`$. The multiplier $`|F|^{-1/2+s}(\mathbf1_++\tan(\pi s/2)\mathbf1_-)`$ is analytic in $`L^{3/2}`$ near zero, and the kernel $`|\sin t|^{-2s}`$ in $`L^3`$, by dominated differentiation with slightly larger integrable powers. This yields the asserted operator statement. The isolated eigenvalue $`I_+`$ of (7) is simple. Its eigenprojection is analytic for small $`s`$, by the resolvent Neumann series and integration around a small circle about $`I_+`$. Applied to the constant one and normalized, it gives $`1+O_F(s)`$ in the uniform norm, hence for positive real $`s`$ the positive eigenfunction already chosen. The eigenvalue similarly gives $`2s\lambda(1-s)=I_++O_F(s)`$. The integral bounds, (6) and the gamma factors prove (3).

Since $`m_w m_{1-w}=1`$ almost everywhere and the Fourier operators are inverse, interchanging input and output gives the complementary assertions of §1. In particular at $`w\downarrow0`$ the full transformed homogeneous distribution tends to a point mass at zero of weight one. To see its normalization, the radial integral of $`r^{2w-2}`$ against area measure at the origin supplies $`1/(2w)`$, the angular mass tends to $`I_+`$, and $`\lambda(w)\sim2w/I_+`$. The transformed limit away from zero alone misses this mass.

## 4. Checking the middle of the interval

Formula (5) proves the exact identity at $`w=1/2`$. For clarity, the spectral radius of $`K_w`$ tends to one as $`b=w-1/2\downarrow0`$, although pointwise estimates on the input weight near a root are not uniform. A lower bound $`1-O_F(b)`$ follows from applying $`K_w`$ to the constant one, since $`m_w\ge1-O_F(b)`$ almost everywhere and $`M_0(w)=1+O(b)`$.

For the upper bound let $`d(\theta)`$ be the distance modulo $`\pi`$ to the closest real root, capped at 1, taking $`d=1`$ in the absence of roots. Then $`m_w\le e^{O_F(b)}d^{-b}`$. Fix $`0<a<1/2`$. We claim
```math
d(\phi)^a K_w(d^{-a})(\phi)\le1+O_F(b)
                               \qquad (d(\phi)>0).                \tag{8}
```
On one period, with $`t=\theta-\phi`$ reduced to $`[-\pi/2,\pi/2]`$, the constant in (4) becomes $`2c(w)=b(1+O(b))`$. Write $`d_0=d(\phi)`$. For $`|t|\le d_0/2`$, use
```math
d(\phi+t)^{-a-b}\le d_0^{-a-b}(1+O_a(|t|/d_0)),\qquad
   |\sin t|^{-1+2b}=|t|^{-1+2b}(1+O(t^2)).
```
The contribution is at most $`(1+O_F(b))2^{-2b}d_0^b+O_F(b)`$. For the rest use dyadic shells $`h\le|t|\le2h`$ beginning at $`d_0/2`$. On any interval of length $`O(h)`$, the integral of $`d^{-a-b}`$ is $`O_F(h^{1-a-b})`$ for small $`b<a/2`$, by the finite root set. The shell thus contributes $`O_F(b d_0^a h^{-a+b})`$. Summing gives $`O_F(b)`$, proving (8). At a point maximizing $`d^a g_w`$, which has positive distance to the roots, positivity and (8) give $`\lambda(w)\le1+O_F(b)`$. The complementary limit follows by inversion. This proves a limit for eigenvalues without asserting uniform convergence of eigenfunctions at the middle.

## 5. Period and coordinate changes

In the chart $`x=\tan\theta`$, homogeneity and the two angular signs give
```math
I_+=2\int_{F(1,x)>0}\frac{dx}{\sqrt{F(1,x)}}
              =\int_{C(\mathbb R)}|dx/y|,\qquad
                       C:\ y^2=F(1,x).
```
The second equality counts both sheets. For the discriminant of the minimal Weierstrass equation in the $`|2O|`$ pencil,
```math
F(1,x)=(a_1 x+a_3)^2+4(x^3+a_2x^2+a_4x+a_6).
```
Here $`y=2y_{\rm Weierstrass}+a_1x+a_3`$ and $`I_+=\Omega_E`$. An arbitrary rescaling of the discriminant changes the differential. In particular replacing $`F(v)`$ by $`cF(Dv)`$ with $`c>0`$ and $`D\in{\rm GL}_2(\mathbb R)`$ scales $`I_+`$ by $`c^{-1/2}|\det D|^{-1}`$. This follows by change of angular variables or change of variables in an annulus with logarithmic radial measure. In the homogeneous eigenproblem the corresponding scaling of $`\lambda(w)`$ is $`c^{1/2-w}|\det D|^{1-2w}`$, from
$`\mathcal F_\omega(h\circ D)(\xi)=|\det D|^{-1}(\mathcal F_\omega h)(D\xi/\det D)`$.

If the global series has already been cut down to strictly positive discriminants, equation (2) cannot be applied to that restricted series without restoring the negative part or proving a separate bound on its contribution. The $`O(s)`$ input estimate in (3) is local. It does not control poles that may arise in summation or continuation over global sections.
