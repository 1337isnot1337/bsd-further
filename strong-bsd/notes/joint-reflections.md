# Simultaneous local reflections and an Askey–Wilson equation

Fix an odd good prime outside the exceptional set for the quadratic pencil of [`pencil-reflection.md`](pencil-reflection.md). We give a family of local weights for which the individual order reflection is exact, and reduce the other reflection to a scalar equation. We construct a solution for small values of the parameter $`q`$ below. The global endpoint would require $`q`$ tending to one.

## 1. The local identities

Write
```math
\lambda=p^{-1},\quad a=a_p/\sqrt p,\quad
 \delta=\lambda a/(1+\lambda),\quad
 x=p^{1/2-s},\quad q=p^{-2(w+s-1)},\quad z=x/\sqrt p .
```
The order reflection sends $`x`$ to $`1/x`$ and the Poisson reflection sends $`x`$ to $`q/x`$, both preserving $`q`$. Write $`\Phi_x`$ for the normalized local series of (1) in the pencil note with its argument $`z=x/\sqrt p`$. The angular mean on primitive vectors is
$`\mu(x)=1-\delta x`$.
In fact the depth-one term has mean $`-a_p z/(p+1)`$, and every subsequent term has mean zero. In the notation of (9) there, with $`z'=1/(p z)`$, set
```math
C(x)=\frac{1-\lambda x^2}{1-x^2},\qquad
 W_x(v)=x^{2k}\frac{1-z^2}{1-(z')^2}\frac{1-\chi z'}{1-\chi z}.
```
There is an affine decomposition
```math
\Phi_x=C(x)+C(1/x)W_x.                               \tag{1}
```
Indeed the finite geometric sum gives $`C(x)(1-x^{2k})`$, and
```math
\frac{1-z^2}{1-\chi z}-C(x)
   =-x^2 C(x)\frac{1-\chi z'}{1-\chi z}.
```
This includes $`\chi=0`$. It follows both that $`\Phi_x=W_x\Phi_{1/x}`$ and that, for **any scalar function** $`h`$, the modified local weight
```math
G_x(v)=h(x)\Phi_x(v)+C(x)(h(1/x)-h(x))
       =C(x)h(1/x)+C(1/x)W_x(v)h(x)                              \tag{2}
```
satisfies $`G_x=W_xG_{1/x}`$. In particular $`G_x/\Phi_x`$ is invariant under the order reflection wherever the quotient is defined.

Use the angular Fourier transform obtained by homogeneous extension with exponent $`-2w`$ and determinant pairing. Its multipliers on the constant and exact depth-$`j`$ angular components are respectively
```math
\frac{1-p^{-2w}}{1-p^{-2+2w}},\qquad
       p^{j(1-2w)}=(q/x^2)^j\quad (j\ge1).
```
These follow from the finite projective line sum in (2) of the pencil note and summing the radial shells, as detailed in [`ideal-reflections.md`](ideal-reflections.md) §1. Identities of angular components can also be read by testing against any locally constant function, so no infinite-dimensional transform interchange is required. For $`|x|<\sqrt p`$ the local series is integrable on primitive vectors. For example the expectations of $`R_j`$ are bounded by the lifting calculation. At depth one subtract its mean, and at every higher depth use the same calculation to obtain the exact depth. The components at $`q/x`$ have therefore already acquired the required nonconstant multipliers. For (2) it suffices that
```math
\begin{split}
      h(x)&=h(q/x),\\
      J(x)&=J(q/x),\\
 J(x)&=(1-\lambda q/x^2)
          [\mu(x)h(x)+C(x)(h(1/x)-h(x))].                         \tag{3}
 \end{split}
```
The second equation is the transformation rule for the constant term because $`p^{-2w}=\lambda q/x^2`$. This gives simultaneous local identities on the common domain, with the order equation on reduced fibers and the Poisson equation on angular components.

## 2. The scalar difference equation

Write $`A(x)=(1-\lambda q/x^2)C(x)`$ and $`m(x)=(1-\lambda q/x^2)\mu(x)`$. For $`h(x)=h(q/x)`$ the second equation of (3) is
```math
\frac{A(x)(h(qx)-h(x))-A(q/x)(h(x/q)-h(x))}{x-q/x}
      +\lambda\left(\frac{x+q/x}{q}-a\right)h(x)=0.                \tag{4}
```
Indeed the last coefficient is $`(m(x)-m(q/x))/(x-q/x)`$. All apparent special-point identities are interpreted by continuation where possible.

Here is the precise connection with the Askey–Wilson operator. Assume $`0<q<1`$, take $`\eta^2=\lambda`$, and write
```math
(t;q)_\infty=\prod_{j=0}^\infty(1-tq^j),\qquad
 h_*(x)=\frac{(\eta x;q)_\infty(\eta q/x;q)_\infty}
                  {((-x;q)_\infty(-q/x;q)_\infty)^2}.
```
Then $`h_*(x)=h_*(q/x)`$ and
```math
r(x)=h_*(qx)/h_*(x)=x(x-\eta)/(1-\eta x).
```
Put $`y=x/\sqrt q`$, $`h(x)=h_*(x)f(y)`$, and
```math
B(y)=\frac{(1-y/\eta)(1+y/\eta)
                       (1-\sqrt q\,y/\eta)(1+\eta\sqrt q\,y)}
                     {(1-y^2)(1-q y^2)}.
```
By direct multiplication $`A(x)r(x)/(x-q/x)=-\lambda\eta B(y)`$.
Also
```math
m(x)+A(x)(r(x)-1)=-(\delta+\eta)(x-\lambda q/x).
```
Consequently (4) is equivalent, away from the poles and zeros of the gauge factor, to
```math
\boxed{\displaystyle B(y)(f(qy)-f(y))+B(1/y)(f(y/q)-f(y))
            =-\left(\frac a\eta+1+\lambda^{-1}\right)f(y).}        \tag{5}
```
This is the Askey–Wilson difference operator, with product of its four parameters equal to $`q/\lambda`$. For a symmetric Laurent polynomial with top degree $`n`$, comparison at infinity gives the necessary condition $`q^{-n}+\lambda^{-1}q^n=-a/\eta`$. A polynomial solution is therefore unavailable for $`|a|<2`$ by the arithmetic-geometric mean inequality for positive real $`q`$ and real $`\eta`$. For our primes this strict bound follows from Hasse and integrality.

## 3. Existence and meromorphic dependence in the disk

There is a solution normalized by constant Laurent coefficient one for all sufficiently small $`q\ne0`$. It continues meromorphically in $`q`$ throughout $`|q|<1`$. This assertion allows isolated poles and makes no boundary claim.

Fix $`R=3/2<\sqrt p`$. Use sequences $`c=(c_n)_{n\ge1}`$ with $`\sum |c_n|R^n<\infty`$, and set
```math
h(x)=1+\sum_{n\ge1} c_n(x^n+q^n x^{-n}).
```
This converges for $`|q|/R<|x|<R`$, and the first equation of (3) holds. On $`1/R<|x|<R`$ put
```math
S(x)=\frac{h(1/x)-h(x)}{1-x^2}
       =\sum_{n\ge1} c_n(1-q^n)\sum_{j=0}^{n-1} x^{2j-n}.
```
The norm on Laurent series is $`\sum_{j\in\mathbb Z}|b_j|R^{|j|}`$. The displayed inner sum has norm $`O_R(R^n)`$ by summing the geometric tails from its two ends. Thus
```math
J=(1-\lambda q/x^2)[(1-\delta x)h+(1-\lambda x^2)S]
```
is in this space and depends holomorphically on $`q`$ for $`|q|<1`$. Impose the affine equations
```math
J_{-n}-q^n J_n=0\qquad(n\ge1).               \tag{6}
```
At $`q=0`$ their constant part vanishes. Their linear part is the invertible operator
```math
(Lc)_n=c_n+(1-\lambda)\sum_{j\ge1}c_{n+2j},\qquad
     L=(I-\lambda B_0^2)(I-B_0^2)^{-1},\quad (B_0 c)_n=c_{n+1}.
```
Indeed $`\|B_0\|\le1/R`$. The norm perturbation for small $`q`$ is $`O_R(|q|)`$, uniformly in $`p`$, since $`|a|\le2`$. The constant part has norm $`O_R(\lambda |q|)`$, by expanding (6) at $`c=0`$. This proves the unique small-$`q`$ solution and
```math
\|c\|\ll_R \lambda |q|.                  \tag{7}
```

For general $`|q|<1`$, let $`U_0`$ be the right shift inserting zero at the first coordinate. The linear part in (6) differs from $`(I-\lambda q U_0^2)L`$ by a compact operator. In fact every term involving the diagonal $`c_n\mapsto q^n c_n`$ in the input or output is compact, by truncating that diagonal. After discarding these terms the negative coefficients of the bracket defining $`J`$ are precisely $`Lc`$, and the multiplication by $`x^{-2}`$ has only two additional rows from the nonnegative coefficients. These give finite rank. Since $`\|U_0\|\le R`$, the comparison operator is invertible by $`\lambda R^2<1`$. The analytic Fredholm theorem now gives the claimed meromorphic continuation, with a discrete exceptional set for each $`p`$.

We spell out why these coefficient equations suffice, even if the original Laurent annulus for $`J`$ and its image under $`x\mapsto q/x`$ are disjoint. Equation (6) extends $`J`$ to $`|q|/R<|x|<R`$ and ensures invariance there by its Laurent series. Solve for the previously undefined values of $`h`$ by
```math
h(1/x)=h(x)+\frac{J(x)/(1-\lambda q/x^2)-\mu(x)h(x)}{C(x)}.        \tag{8}
```
This gives meromorphic extension to $`1/R<|1/x|<R/|q|`$, agreeing on the original overlap. Reflect by $`x\mapsto q/x`$ to extend at the other end. In particular (2)–(3) are actual identities near $`|x|=\sqrt{|q|}`$, where the new denominator $`1-\lambda q/x^2`$ cannot vanish. Further meromorphic continuation in $`x\in\mathbb C^\times`$ follows by (4). Indeed after the first extension $`h`$ is defined on $`|q|^2/R<|x|<R/|q|`$, and (4) holds on $`|q|/R<|x|<R`$. Solving for the outer or inner shifted value extends the annulus by one factor of $`|q|^{-1}`$ at each end at every step. The coefficient identities on the old overlaps give agreement, and the symmetry is preserved by (4).

The leading term at small $`q`$ is especially simple. At $`c=0`$, the first two constant rows of (6) are $`\lambda a q,-\lambda q`$, with all others zero. The inverse of $`L`$ acts trivially on sequences supported in those two rows. Therefore
```math
h(x)=1+\lambda q(x^2-a x)+O_R(\lambda |q|^2)
                   \qquad(1/R\le|x|\le R).
```
Equations (2) and (3) give on that annulus
```math
G_x-\Phi_x=\lambda q\left((x^2-a x)\Phi_x+
        (1-\lambda x^2)(1+x^{-2}-a/x)\right)
      +O_R(\lambda |q|^2(1+|\Phi_x|)).
```
The bound uses the finite geometric sums for $`S`$, so it includes $`x=\pm1`$ by continuity.

## 4. Two Euler products for the joint solution

Allow complex $`q`$ again. The two local quantities of interest are
```math
H_p(q)=h(\sqrt p),\qquad
     K_p(q^{1/2})=J(\sqrt p\,q^{1/2}).
```
The first multiplies each globally split local factor when $`s=0`$, since $`C(\sqrt p)=0`$. The second is the constant angular contribution with the primitive density included when $`w=1`$. The following statements concern these local products individually. They do not assert a global functional equation for a series with the modified weights.

For $`q=p^{-2u}`$, $`q^{1/2}=p^{-u}`$, put $`H(u)=\prod_{p\notin S}H_p(q)`$ and $`K(u)=\prod_{p\notin S}K_p(p^{-u})`$. Both products converge for $`\Re u`$ sufficiently large and continue meromorphically to $`\Re u>0`$, with
```math
\begin{split}
 H(u)&=\mathcal E_H(u)
   \prod_{j\ge0}\zeta^S((4j+2)u)
   \prod_{j\ge1} L^S(E,1+2ju)^{-1},\\
 K(u)&=\mathcal E_K(u)
   \prod_{j\ge1}\zeta^S(4ju)
   \prod_{j\ge0} L^S(E,1+(2j+1)u)^{-1}.                           \tag{9}
 \end{split}
```
The superscript omits the finite places in $`S`$. On each compact subset of the right half-plane the two remainders are products of finitely many meromorphic factors and absolutely normally convergent tails. Zeta factors in (9) have poles at real points accumulating at zero. Whether a given pole survives multiplication requires checking the other factors.

### Uniform local proof

Use the argument of §3 with radius $`R=\sqrt p`$. The same Fredholm proof works because $`\lambda R^2|q|=|q|<1`$, and $`\sum_{j=0}^{n-1}R^{|2j-n|}\le 2R^n/(1-R^{-2})`$. The solution agrees with that of §3 by uniqueness first near $`q=0`$, then by continuation. In this norm multiplication by $`\delta x,\lambda x^2,\lambda q/x^2`$ has operator norm respectively $`O(p^{-1/2}),1,|q|`$. The $`q`$-dependent perturbation of the linear part at zero is $`O(|q|)`$ uniformly in the prime. The constant term now has norm $`O(|q|)`$, so by the same inverse argument
```math
\sum_{n\ge1}|c_n|p^{n/2}\ll |q|
```
uniformly for sufficiently small $`|q|`$. Values on the two boundary circles used below are justified by this absolute norm. For arbitrary fixed $`0<|q|<1`$ one may also increase the radius slightly within $`\lambda R^2|q|<1`$, using the same uniqueness argument.

Put $`t=p^{-1/2}`$, $`d_n=c_n t^{-n}`$, and $`D(z)=1+\sum_{n\ge1}d_n z^n`$. Work in the absolutely summable Laurent norm on $`|z|=1`$, using $`O`$ in this norm. Then
```math
h(z/t)=D(z)+D(\lambda q/z)-1,\qquad
 h(t/z)=D(\lambda/z)+D(qz)-1 .
```
Consequently the formula for $`J`$ gives
```math
\begin{split}
 J(t/z)&=(1-qz^2)D(z)-\delta t z^{-1}+O(\lambda |q|),\\
 J(z/t)&=(1-a t z)D(z)+O(\lambda |q|+t^3).                       \tag{10}
 \end{split}
```
Indeed $`C(t/z)=1+O(\lambda)`$, $`C(z/t)=O(\lambda)`$ by the geometric series, $`h(z/t)-h(t/z)=O(|q|)`$, and $`\delta/t=at+O(t^3)`$. The term from $`\mu(t/z)-1`$ on the constant input contributes the displayed negative mode up to an error of size $`O(t^3|q|)`$.

Project the first line onto the strictly positive modes. By (6) these are the positive modes of the second line multiplied in degree $`n`$ by $`q^n`$. Restoring the constant one on both approximations gives
```math
(1-qz^2)D(z)=(1-a t q z)D(qz)+O(\lambda |q|).
```
The error has zero constant term. Replacing $`1-a t qz`$ by
```math
P(qz),\qquad P(v)=1-a t v+\lambda v^2
```
costs $`O(\lambda |q|^2)`$. Iterating the equation is justified in the power series norm, since the error at $`q^j z`$ gains $`|q|^j`$ and the norm of every partial product of multipliers is bounded by $`\prod_{j\ge0}(1+2t|q|^{j+1}+\lambda |q|^{2j+2})/(1-|q|^{2j+1})`$. We obtain
```math
D(z)=\prod_{j\ge0}\frac{P(q^{j+1}z)}{1-q^{2j+1}z^2}
                         +O(\lambda |q|).                         \tag{11}
```
At $`z=1`$ the difference between $`H_p(q)`$ and $`D(1)`$ is $`O(\lambda |q|^2)`$. At $`z=q^{1/2}`$, to evaluate $`J(z/t)`$ use the nonnegative modes of its second expansion in (10). The omitted negative modes contribute $`O(\lambda |q|^{1/2})`$, since a positive coefficient of degree $`n`$ there acquires $`(\lambda q)^n`$ at degree $`-n`$ by (6). Thus
```math
\begin{split}
 H_p(q)&=\prod_{j\ge0}\frac{P(q^{j+1})}{1-q^{2j+1}}
                         +O(\lambda |q|),\\
 K_p(q^{1/2})&=\prod_{j\ge0}\frac{P(q^{j+1/2})}{1-q^{2j+2}}
                         +O(\lambda |q|^{1/2}+t^3).              \tag{12}
 \end{split}
```
In the second formula we used $`P(q^{1/2})=1-a t q^{1/2}+O(\lambda |q|)`$. For convergence of the leading estimates at large $`\Re u`$, the $`O(t^3)`$ term is summable. Since $`P(p^{-v})=L_p(E,1+v)^{-1}`$, (12) proves (9) by taking local ratios. The leading local products are bounded away from zero for small $`|q|`$, uniformly in $`p`$. The bounds on the two ratio errors give summability on each compact subset of $`\Re u>0`$ after finitely many primes. In the infinite products over $`j`$, all sufficiently large indices are in the half-plane of absolute Euler convergence with geometric decay on such compact sets. This proves the asserted meromorphic continuation.
