# An explicit series for the simultaneous reflections

Use $`\lambda=1/p,\ \eta=\sqrt\lambda>0,\ a=a_p/\sqrt p`$ and $`0<|q|<1`$ as in [`joint-reflections.md`](joint-reflections.md). In particular $`a`$ is real and $`|a|<2`$. We solve equations (3)–(4) of that note by a Newton series whose coefficients are continuous dual $`q`$-Hahn polynomials. The series and the uniqueness argument below need no inversion of an infinite matrix.

Write $`(u_1,\ldots,u_j;q)_n=\prod_i\prod_{k=0}^{n-1}(1-u_i q^k)`$, including $`n=\infty`$. Define
```math
D(x)=(\lambda q x^2,\lambda q^3/x^2;q^2)_\infty,\qquad
  P_n(x)=(\eta x,\eta q/x;q)_n .
```
Starting with $`t_{-1}=0,\ t_0=1`$, use
```math
\begin{aligned}
   u&=\eta^3 q,\\
   v_n&=-\eta^3 q^{n+1}\big(1-\lambda+\lambda(1+q)q^n\big),\\
   w_n&=\frac{\eta}{q}(1-q^n)(1+\lambda q^n)(1-\lambda^2 q^{2n+1}),\\
   w_{n+1}t_{n+1}&=(\lambda a-v_n)t_n-u t_{n-1}.
 \end{aligned}                                                       \tag{1}
```
Then one can take
```math
\boxed{\displaystyle
   g(x)=\sum_{n\ge0}t_nP_n(x),\qquad
   H(x)=\frac{g(x)}{D(x)},\qquad
   Z=[x^0]H(x),\qquad h(x)=\frac{H(x)}{Z}.}                          \tag{2}
```
Take the constant term on the unit circle. The formula for $`H`$ solves both reflection identities and the last division normalizes the constant term to one whenever $`Z\ne0`$. The only candidate poles of $`H`$ are simple, at
```math
x=\pm\frac{q^{-j}}{\eta\sqrt q}\quad(j\ge0)
                 \qquad\text{and their images under }x\mapsto q/x.
```
The sign pair is independent of the square root choice. In particular
```math
\boxed{\displaystyle H(\sqrt p)=
          \frac{1}{(q,\lambda^2 q^3;q^2)_\infty}.}                  \tag{3}
```
The normalized value is this product divided by $`Z`$. This gives an exact scalar series and integral for it even when the two original Laurent annuli in the reflection calculation do not overlap. Section 6 proves $`Z>0`$ for every real $`0<q<1`$.

## 1. The polynomial basis

Write $`T(x)=(1-\lambda x^2)(1-\lambda q x^2)/(1-x^2)`$. The transformed equation for $`g=DH`$ is
```math
\mathcal Lg:=
 \frac{T(x)(g(qx)-g(x))-T(q/x)(g(x/q)-g(x))}{x-q/x}
                       -\lambda^2q(x+q/x)g(x)=\lambda a g(x).        \tag{4}
```
Indeed $`D(qx)/D(x)=(1-\lambda q/x^2)/(1-\lambda q x^2)`$. The constant in the forward numerator of the transformed equation follows from
```math
T(x)+(1-\lambda q/x^2)(1-C(x))
     =1+(1-\lambda)\lambda q-\lambda^2 q x^2,
      \qquad C(x)=(1-\lambda x^2)/(1-x^2).
```
The reflected numerator is obtained by $`x\mapsto q/x`$. In particular (4) has the stated sign of $`a`$.

The operator preserves the symmetry under $`x\mapsto q/x`$ and increases Laurent degree by at most one. The apparent poles at $`x=\pm1,\pm q`$ cancel by symmetry in the shifted differences, and those at $`x^2=q`$ by antisymmetry in the numerator. Its exact action is
```math
\mathcal L P_n=uP_{n+1}+v_nP_n+w_nP_{n-1},               \tag{5}
```
with the last term omitted for $`n=0`$. To see the absence of lower terms put $`x_j=\eta^{-1}q^{-j}`$. The polynomial $`P_n`$ vanishes at $`x_0,\ldots,x_{n-1}`$ and their reflections. At $`x_0`$ the coefficient $`T(x_0)`$ vanishes. Consequently $`\mathcal L P_n`$ vanishes at the first $`n-1`$ nodes and their reflections. These are distinct since $`0<|q|<1`$. This proves the asserted triangular shape by divisibility by $`P_{n-1}`$ in the polynomial ring in $`x+q/x`$.

The two leading coefficients of $`P_n`$ in descending powers of $`x`$ are $`l_n,l_n b_n`$, where
```math
l_n=(-\eta)^n q^{n(n-1)/2},\qquad
      b_n=-\sum_{j=0}^{n-1}(\eta^{-1}q^{-j}+\eta q^{j+1}).
```
The top term of $`\mathcal L x^n`$ at infinity is $`-\lambda^2 q^{n+1} x^{n+1}`$, and the degree-$`n`$ coefficient is zero by parity. These give $`u`$ in (1) and $`v_n=-\lambda^2 q^n(b_n-q b_{n+1})`$. For $`n\ge1`$ evaluation at $`x_{n-1}`$ gives
```math
w_n=-\frac{T(q/x_{n-1})}{x_{n-1}-q/x_{n-1}}\,
               \frac{P_n(x_n)}{P_{n-1}(x_{n-1})}.
```
The ratio of products is
```math
(1-q^{-n})\frac{(1-\lambda q^{2n-1})(1-\lambda q^{2n})}
                         {1-\lambda q^n},
```
which gives precisely $`w_n`$ in (1). Inserting (5) into (2) now gives (4) term by term.

For identification with the polynomial family, set
```math
r_n=\frac{(q,-\lambda q,\lambda q^{3/2},-\lambda q^{3/2};q)_n}
                 {(\eta q)^n}\,t_n .
```
These are the monic continuous dual $`q`$-Hahn polynomials in the variable $`a=2\cos\theta`$, with parameters $`(-\eta\sqrt q,\eta\sqrt q,-\eta q)`$. Explicitly their defining recurrence has diagonal $`v_n/\lambda`$ and subdiagonal $`u w_n/\lambda^2`$,
```math
a r_n=r_{n+1}+(v_n/\lambda)r_n+
             (1-q^n)(1+\lambda q^n)(1-\lambda^2 q^{2n+1})r_{n-1}.
```
The identification is optional for evaluating the series. The reflection equation itself takes the Askey–Wilson form by multiplying $`f(x/\sqrt q)`$ by the factor $`h_*(x)`$ of the joint-reflections note. Thus $`H(x)/h_*(x)`$ gives the corresponding meromorphic eigenfunction of (5) there.

## 2. Convergence and the normalization

The limiting recursion matrix for $`(t_n,t_{n-1})`$ has top row $`(\eta q a,-\lambda q^2)`$ and bottom row $`(1,0)`$. Its two eigenvalues are $`\eta q e^{\pm i\theta}`$, where $`a=2\cos\theta`$. The matrices differ from this limit by $`O_{p,q}(|q|^n)`$. Diagonalizing the limit and bounding the product in the eigenbasis gives
```math
|t_n|\ll_{p,q,a}(\eta |q|)^n.                   \tag{6}
```
Indeed the norms of the factors divided by $`\eta |q|`$ are at most $`1+O_{p,q,a}(|q|^n)`$. The bound holds locally uniformly for $`0<|q|<1`$. Equivalently the recursion for $`r_n`$ has a constant limiting matrix with distinct unit eigenvalues and summable perturbations, uniformly on $`|q|\le q_0<1`$. This latter proof extends the bound through zero, interpreting (1) there after clearing the denominator $`q`$.

The $`P_n`$ are uniformly bounded on compact subsets of $`\mathbb C^\times`$ by their products. This proves local normal convergence and justifies applying the operator away from its removable singularities. Both $`D`$ and $`g`$ are invariant under $`x\mapsto q/x`$. Thus (4) implies both identities (3) of the joint-reflections note by meromorphic continuation. The pole list follows by inspection of $`D`$. Equation (3) follows since $`P_n(\sqrt p)=0`$ for $`n>0`$. In particular the unnormalized solution never vanishes identically.

For a formula for $`Z`$ using scalar series alone, write $`P_n(x)=\sum_{j=-n}^n b_{n,j}x^j`$. Expanding both reciprocal products on the unit circle gives
```math
Z=\sum_{n\ge0} t_n\sum_{i,j\ge0}
       \frac{(\lambda q)^i(\lambda q^3)^j\, b_{n,2j-2i}}
            {(q^2;q^2)_i(q^2;q^2)_j},
       \qquad b_{n,k}=0\quad(|k|>n).
```
The expansion uses $`1/(u;q)_\infty=\sum_{i\ge0}u^i/(q;q)_i`$ for $`|u|<1`$, obtained by comparing coefficients in the one-step product identity. The sums converge absolutely by (6) and the uniform bound for the coefficients of $`P_n`$ from its circle maximum. Thus $`Z`$ is holomorphic in $`|q|<1`$, with $`Z(0)=1`$. In fact $`t_1=\eta q a+O(q^2)`$, giving $`Z=1+\eta q a+O(q^2)`$. Consequently $`h=1+\lambda q(x^2-a x)+O(q^2)`$ on fixed compact subsets of $`\mathbb C^\times`$ as $`q\to0`$. This agrees with the small-parameter solution.

## 3. Uniqueness and the two possible first poles

The space of $`x\mapsto q/x`$ invariant solutions of (4) holomorphic on $`\mathbb C^\times`$ is one dimensional. First let $`M_j`$ be the maximum of such a solution on the circle $`|x|=|q|^{-j}`$. Solving (4) for $`g(x/q)`$ gives
```math
M_{j+1}\ll_{p,q} |q|^{-2j} M_{j-1}+|q|^{-j} M_j
                         \qquad(j\text{ sufficiently large}).
```
Indeed $`T(q/x)\to1`$ and the coefficient of $`g(x)`$ after clearing the denominator is $`O(|x|)`$, since the quadratic terms cancel. It follows by induction that
```math
\log M_j\le \tfrac12 j^2\log|q|^{-1}+O_{p,q,g}(j+1).       \tag{7}
```
For example $`M_j|q|^{j(j-1)/2}`$ grows at most exponentially in $`j`$.

For two such solutions put
```math
W(x)=g_1(qx)g_2(x)-g_1(x)g_2(qx).
```
Subtraction gives $`T(x)W(x)=-T(q/x)W(x/q)`$. Thus $`W`$ vanishes along all four disjoint outward chains
```math
x=q^{-j}b,\quad j\ge1,\qquad
       b\in\{1/\eta,-1/\eta,1/(\eta\sqrt q),-1/(\eta\sqrt q)\}.
```
Here $`T(q/x)\ne0`$ at each step because $`|x|>1`$. A nonzero holomorphic function on $`\mathbb C^\times`$ with $`b_0`$ outward chains of zeros counted with multiplicity has circle mean of its log modulus at radius $`|q|^{-j}`$ at least
$`\tfrac{b_0}2 j^2\log|q|^{-1}+O(j+1)`$. This is Jensen's formula on an annulus. The inner circle gives an affine function of the log radius, and each zero at $`\xi`$ between the two circles adds $`\log(|q|^{-j}/|\xi|)`$. By (7) the log maximum of $`W`$ has quadratic coefficient at most $`\log |q|^{-1}`$, so $`W=0`$.

It follows that the ratio of two nonzero solutions is a meromorphic function on the compact torus $`\mathbb C^\times/q^\mathbb Z`$. A nonconstant such function has at least two poles counting multiplicities, since a single simple pole is impossible by the residue theorem applied to the function times $`dx/x`$. Its denominator would thus have at least two outward chains of zeros, contradicting (7). This proves uniqueness.

The same growth argument implies that at least one of $`H`$'s two candidate poles $`x=\pm1/(\eta\sqrt q)`$ is genuine. If $`g`$ vanished at both, (4) would force two disjoint outward chains of zeros by the vanishing of $`T(x)`$ there. This would violate (7). The connection formula below shows that both are genuine.

For comparison with the Laurent problem in the joint-reflections note, start with a solution of its coefficient equations on $`|q|/R<|x|<R`$, $`1<R<\sqrt p`$. Formula (8) there extends $`H`$ outward to radius $`R/|q|`$. Its only possible new poles there come from $`1-\lambda q/x^2=0`$ in the formula for $`H(1/x)`$, because $`C(x)`$ has no zero for $`|x|<R`$. They are canceled by $`D(1/x)`$. Symmetry extends $`g`$ inward as well. Equation (4) then extends $`g`$ outward one step at a time without new poles, since $`T(q/x)\ne0`$ for $`|x|>R`$. Hence the uniqueness just proved applies to that problem too. A zero of $`Z`$ would preclude the constant-term normalization at that parameter, even though (2)–(3) still give a regular nonzero solution before normalization. No limit at $`q=1`$ is asserted here.

## 4. Connection coefficients at the four initial nodes

Fix a square root of $`q`$ and let $`a=z+z^{-1}`$, $`|z|=1,\ z^2\ne1`$. For $`c\in\{\eta,-\eta,\eta\sqrt q,-\eta\sqrt q\}`$ put
```math
b_c=\lambda q/c,\qquad
       \kappa_c=(-c^2q,b_c z,b_c/z;q)_\infty .
```
Then the connection formula for the normalization $`g(1/\eta)=1`$ is
```math
\boxed{g(1/c)=\kappa_c/\kappa_\eta.}                 \tag{8}
```
All these values are nonzero. We prove this by comparing the high Laurent coefficients of solutions based at different initial nodes.

Replace $`P_n`$ in §1 by $`P_n^{(c)}=(cx,cq/x;q)_n`$. Since $`T(1/c)=0`$, the same triangular proof works. The coefficients become
```math
\begin{aligned}
 u^{(c)}&=\lambda^2 q/c,\qquad
 v_n^{(c)}=-\frac{\lambda^2 q^{n+1}}{c}
                         (1-c^2+c^2(1+q)q^n),\\
 w_n^{(c)}&=\frac{c}{q}(1-q^n)
       \frac{(1-\lambda c^2 q^{2n})(1-\lambda c^2 q^{2n+1})}
            {1-c^2 q^n}
       =\frac{c}{q}(1-q^n)(1+c^2 q^n)(1-\lambda^2 q^{2n+1}).
 \end{aligned}
```
The last simplification uses $`c^2=\lambda`$ or $`\lambda q`$. Let $`g_c`$ be the corresponding solution with initial coefficient one, so $`g_c(1/c)=1`$. Write its coefficients as
```math
t_n^{(c)}= b_c^n\,\frac{r_n^{(c)}}{L_n^{(c)}},\qquad
    L_n^{(c)}=(q,-c^2 q,\lambda q^{3/2},-\lambda q^{3/2};q)_n .
```
The new recurrence for $`r_n^{(c)}`$ has diagonal $`v_n^{(c)}/\lambda`$ and subdiagonal $`u^{(c)}w_n^{(c)}/\lambda^2`$. In particular the bound from §2 gives $`r_n^{(c)}=O_{p,q,a}(1)`$ and normal convergence since $`|b_c|<1`$.

### The two asymptotic terms of the polynomials

For brevity set $`A=-c\sqrt q,\ B=c\sqrt q,\ C=-b_c`$ in this calculation. We use the generating series
```math
\begin{aligned}
 F(t)&=\sum_{n\ge0}\frac{r_n^{(c)}t^n}{(q,AB;q)_n}
    =\frac{(Ct;q)_\infty}{(zt;q)_\infty}V(t),\\
 V(t)&=\sum_{n\ge0}\frac{(Az,Bz;q)_n}{(q,AB;q)_n}(t/z)^n .
 \end{aligned}                                                       \tag{9}
```
To check it, let $`S`$ act by $`t\mapsto qt`$. The ratio of successive coefficients of $`V`$ gives
```math
(1-S)(1-AB S/q)V=(t/z)(1-AzS)(1-BzS)V .
```
Substitution of the proposed right side for $`F`$ yields
```math
\begin{aligned}
 &(1-t/z)(1-zt)F(t)\\
 &\quad-\big(1+AB/q-(A+B)t\big)(1-Ct)F(qt)\\
 &\quad+(AB/q)(1-Ct)(1-Cqt)F(q^2t)=0 .
 \end{aligned}
```
Its coefficients give exactly the displayed recurrence for $`r_n^{(c)}`$, with $`r_0^{(c)}=1`$. This proves (9) near zero. The equation continues $`F`$ to $`|t|<|q|^{-1}`$ with at most simple poles at $`z,z^{-1}`$.

At $`t=1/z`$ the value of $`V`$ by continuation is
```math
\frac{(A/z,B/z;q)_\infty}
                         {(AB,z^{-2};q)_\infty}.                   \tag{10}
```
For a direct proof first take $`|z|>1`$ close to one. Use
```math
\sum_{n\ge0}\frac{(d;q)_n}{(q;q)_n}u^n
                =\frac{(du;q)_\infty}{(u;q)_\infty},\qquad |u|<1,
```
which follows by comparing coefficients in the first-order product equation. In (9) replace $`(Bz;q)_n/(AB;q)_n`$ by
```math
\frac{(Bz;q)_\infty}{(AB;q)_\infty}
           \sum_{j\ge0}\frac{(A/z;q)_j}{(q;q)_j}(Bz q^n)^j .
```
Sum over $`n`$ with $`u=z^{-2}q^j`$, then over $`j`$ with $`u=Bz`$. Absolute convergence holds here. The result is (10). The equation for $`V`$ gives continuation in $`z`$ near the desired point at $`t=1/z`$, since $`z^2\ne1`$ and the shifted arguments already belong to the convergence disk.

Taking the two simple-pole terms of $`F`$, which is invariant under $`z\mapsto1/z`$ by its recurrence, gives
```math
r_n^{(c)}
   =\sum_{\xi=z,z^{-1}}\xi^n
       \frac{(A/\xi,B/\xi,C/\xi;q)_\infty}{(\xi^{-2};q)_\infty}
       +O(\rho^n),\qquad |q|<\rho<1.                               \tag{11}
```
For example the coefficient of $`1/(1-zt)`$ is read from (9)–(10) by removing the first factor of $`(zt;q)_\infty`$. Multiplying back by $`(q,AB;q)_n`$ cancels the corresponding infinite factors up to $`O(|q|^n)`$. Cauchy's bound on the circle of radius $`1/\rho`$ gives the remaining error.

### The high Laurent coefficients

For $`m,j\ge0`$ the finite product expansion gives
```math
\frac{[x^m]P_{m+j}^{(c)}}{(-c)^m q^{m(m-1)/2}}
   =\sum_{i=0}^j c^{2i} q^{i(m+i)}
       {m+j\brack m+i}_q{m+j\brack i}_q
   =\frac1{(q;q)_j}+O(|q|^m),                                     \tag{12}
```
uniformly in $`j`$. Here $`{b\brack d}_q=(q;q)_b/((q;q)_d(q;q)_{b-d})`$. These binomial coefficients are bounded for fixed $`|q|<1`$, and the equality for the leading $`i=0`$ term uses $`(q^{m+1};q)_j=1+O(|q|^m)`$. The product expansion itself follows by multiplying by one linear factor at a time.

Apply (11) and (12) to the series for $`g_c`$. Summing the geometric-weight series in $`j`$ gives
```math
\frac{[x^m]g_c}{(-\lambda q)^m q^{m(m-1)/2}}
  =\sum_{\xi=z,z^{-1}}\xi^m
   \frac{(A/\xi,B/\xi,C/\xi;q)_\infty}
   {(\xi^{-2},b_c\xi;q)_\infty\,L_\infty^{(c)}}+O(\rho^m).          \tag{13}
```
Indeed $`\sum_{j\ge0}(b_c\xi)^j/(q;q)_j=1/(b_c\xi;q)_\infty`$ and $`|b_c|<1`$. All errors sum absolutely.

Multiplication by $`\kappa_c`$ makes the right-side leading coefficients in (13) independent of $`c`$. In the numerator the four resulting arguments are
```math
-c\sqrt q/\xi,\quad c\sqrt q/\xi,\quad -b_c/\xi,\quad b_c/\xi .
```
As a multiset they are $`\{\pm\eta\sqrt q/\xi,\pm\eta q/\xi\}`$, and the remaining denominator is independent of $`c`$. The coefficients are nonzero. By §3 the $`g_c`$ are proportional. The proportionality for $`\kappa_c g_c`$ must be one, since a combination $`d_+ z^m+d_- z^{-m}`$ tending to zero has both coefficients zero, by comparing two consecutive terms and $`z^2\ne1`$. Evaluating at $`1/c`$ proves (8).

## 5. The local ratio

Use $`J_H`$ from (3) of the joint-reflections note with the unnormalized $`H`$. Reflection changes $`\sqrt q/\eta`$ into $`x_0=\eta\sqrt q`$. At the latter argument only the pole in $`H(1/x)`$ contributes after multiplication by $`1-\lambda q/x^2`$. Thus
```math
J_H(\sqrt q/\eta)
    =\frac{1-\lambda^2q}{1-\lambda q}
        \frac{g(1/(\eta\sqrt q))}
               {(q^2,\lambda^2 q^4;q^2)_\infty}.
```
Here $`D(1/x)=(\lambda q/x^2,\lambda q^3 x^2;q^2)_\infty`$, so the vanishing factor cancels exactly. Write $`P(v)=1-a\eta v+\lambda v^2`$. By (8),
```math
g(1/(\eta\sqrt q))
          =\frac{1}{1+\lambda q}
                 \prod_{j\ge0}\frac{P(q^{j+1/2})}{P(q^{j+1})}.
```
Combining with (3) yields
```math
\boxed{\displaystyle
   \frac{K_p(q^{1/2})}{H_p(q)}
      =\frac{J_H(\sqrt q/\eta)}{H(1/\eta)}
      =\frac{(q,\lambda^2 q;q^2)_\infty}{(q^2,\lambda^2 q^2;q^2)_\infty}
            \prod_{j\ge0}\frac{P(q^{j+1/2})}{P(q^{j+1})}.}          \tag{14}
```
The ratio is independent of the constant-term normalization and has no zero or pole for $`0<|q|<1`$ with a chosen square root. This does not establish a boundary value of either normalized factor at $`q=1`$.

## 6. Positivity on the real parameter interval

Take $`0<q<1,\ u_0=\eta\sqrt q,\ b=\eta q`$ and $`x=\sqrt q\,v`$ with $`|v|=1`$. Then
```math
g(x)>0,\qquad H(x)>0,\qquad Z>0.                    \tag{15}
```
In particular the normalized solution has no poles in $`q`$ on this interval. Both $`h(\sqrt p)`$ and $`J(\sqrt{pq})`$ are strictly positive there.

For a proof give $`f`$ a probability distribution on the points $`\pm q^j`$, $`j\ge0`$, with masses proportional to
```math
|f|\,R(f),\qquad
          R(f)=\frac{(qf,-qf;q)_\infty}
                        {(-u_0 v f,-u_0 f/v;q)_\infty}.
```
These weights are positive and summable. With $`p_n(f)=\prod_{i=0}^{n-1}(f+q^i)`$, we claim
```math
\mathbb E_v[p_n(f)]
                 =\frac{(u_0 v,u_0/v;q)_n}{(-u_0^2;q)_n}.          \tag{16}
```
Indeed
```math
(1-q^2 f^2)R(q f)=(1+u_0(v+1/v)f+u_0^2 f^2)R(f).
```
For any polynomial $`U`$, telescoping along both branches gives
```math
\mathbb E_v\!\left[
   \frac{(1-f^2)U(f)-(1+u_0(v+1/v)f+u_0^2 f^2)U(q f)}{f}
             \right]=0.
```
The endpoint terms at $`\pm1`$ vanish, and the terms at zero cancel because $`R(0)=1`$ and $`|f|/f`$ has opposite signs. Use $`U(f)=p_{n+1}(f)/(1+f)`$, so $`U(q f)=q^n p_n(f)`$. After cancellation this reads
```math
\mathbb E_v\!\left[
       \big(1-f-q^n(1+u_0(v+1/v)+u_0^2 f)\big)p_n(f)\right]=0 .
```
Substitute $`fp_n=p_{n+1}-q^n p_n`$ to obtain (16) by induction.

Use the orthogonal measure identity (7) proved in [`half-step.md`](half-step.md) with parameters $`A=-u_0,\ B=-b,\ C=u_0,\ F=bf`$, in the notation of that identity. Permuting the three original parameters preserves the recurrence. The product side there is
```math
\mathcal W_f(a)=
    \frac{(u_0^2 b^2 f^2;q^2)_\infty}{(u_0^2 b^2;q^2)_\infty}
      \prod_{j\ge0}\frac{1+bq^j a+b^2 q^{2j}}
                         {1-b f q^j a+b^2 f^2 q^{2j}}.
```
It is positive since $`|a|<2`$. The expansion on the other side is
```math
\mathcal W_f(a)
      =\sum_{n\ge0}
        \frac{b^n p_n(f)(-u_0^2;q)_n\,r_n}
             {(q,-\lambda q,\lambda q^{3/2},-\lambda q^{3/2};q)_n}.
```
This identity, initially for sufficiently small $`q`$, continues throughout $`0<q<1`$ for each fixed $`f\in[-1,1]`$. Indeed the series converges normally on compact subsets in $`\sqrt q`$ of modulus less than one, by $`|p_n(f)|\le\prod_{j\ge0}(1+|q|^j)`$, the recurrence bound in §2 and $`|b|<1`$. The products are holomorphic there as well. This bound also permits averaging term by term. Equation (16) therefore gives the positive representation
```math
\boxed{g(\sqrt q\,v)=\mathbb E_v[\mathcal W_f(a)].} \tag{17}
```
The factors of $`D(\sqrt q\,v)`$ occur in conjugate pairs with positive product. Thus $`H`$ is strictly positive on this circle, which lies in the Laurent annulus containing the unit circle. Its mean there is $`Z`$, proving (15). This argument only uses the polynomial measure identity, whose proof in the half-step note does not use the solution of the reflection equations.
