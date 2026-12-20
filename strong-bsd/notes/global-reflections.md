# Two functional equations on one global series

We use the quadratic pencil, tests and lattice of [`pencil-reflection.md`](pencil-reflection.md). The local weights come from [`joint-reflections.md`](joint-reflections.md) and [`q-hahn.md`](q-hahn.md). The normalizing factor is chosen to leave the globally split specialization unchanged. We give a connected domain where both reflections are obtained from the same initial series. The comparison at $`w+s=1`$ lies on a different boundary.

## 1. Normalization

Let $`s'=s+2w-1,\ u=w+s-1`$. At each $`p\notin S`$ write
```math
x=p^{1/2-s},\quad q=p^{-2u},\quad t=p^{-2w}=\lambda q/x^2,
       \quad \lambda=1/p,\quad z=p^{-s}.
```
Use hats only for Fourier transforms. Denote the functions $`h,J,G`$ of the joint note divided by $`H_p(q)=h(\sqrt p)`$ by $`h^*,J^*,G^*`$. In terms of the series $`g`$ and denominator $`D`$ of the explicit series note,
```math
h^*(x)=D(\sqrt p)\,g(x)/D(x).
```
Thus any scalar normalizing zeros have canceled and $`h^*(\sqrt p)=1`$. The two scalar coefficients $`h^*(x),J^*(x)`$ are invariant under the Poisson reflection $`(w,s)\mapsto(1-w,s')`$.

Use the angular coefficients from the pencil note but center the first depth and extend all positive depths by zero off the primitive vectors. More precisely
```math
d_p(v)=\chi_p(F(v))+a_p/(p+1),\quad
 d_{p^j}(v)=R_j(v)-R_{j-1}(v)\quad(j\ge2)
```
for primitive $`v`$, and $`d_{p^j}(v)=0`$ for $`p\mid v,\ j\ge1`$. Set $`d_1=1`$ and extend multiplicatively. The sum of the first coefficient over projective lines is now zero. The finite Fourier proof of the pencil note therefore yields
```math
\sum_{v\bmod n} d_n(v)e(\det(v,y)/n)=n d_n(y)
                       \quad ((n,S)=1).                          \tag{1}
```

Let $`E_{\Psi,n}^d(w)`$ be the Mellin transform (4) of that note using $`d_n`$ in place of $`b_n`$. In particular for $`n>1`$ both constant terms vanish. Define
```math
\mathcal F_\Psi(w,s)=\sum_{(n,S)=1} n^{-s}E_{\Psi,n}^d(w)
             \prod_{p\mid n}h_p^*(x)\prod_{p\notin S,\,p\nmid n}J_p^*(x).
                                                                    \tag{2}
```
There is no division by the individual $`J_p^*`$. For $`\Re s,\Re s'>6`$ one has
```math
\boxed{\mathcal F_\Psi(w,s)=\mathcal F_{\widehat\Psi}(1-w,s').}
                                                                    \tag{3}
```
The test on the right is the transform of the actual input on the left, including any parameter dependence.

Here are convergence details. In the indicated region $`|q|<p^{-11}`$, and $`x,q/x`$ have modulus at most $`p^{-11/2}`$. From (1) of the explicit series note one has $`|T_n|\le (10|q|)^n`$ by induction in this range, uniformly in $`p`$, since $`|a|\le2`$. For $`g(x)`$ the two arguments of its finite products are $`p^{-s},p^{-s'}`$, so $`h^*(x)=1+O(|q|)`$. In $`g(1/x)`$ the only possibly large factor is the first $`1-\sqrt\lambda/x`$. All later factors use $`\sqrt\lambda q/x=p^{-s'}`$ or smaller. In $`D(1/x)`$ remove the first factor $`1-t`$, which cancels in $`J^*`$. The next argument $`tq^2=\lambda q(q/x)^2`$ is small. Thus $`(1-t)h^*(1/x)=1+O(|q|+p^{-\Re s'})`$ with the removable value understood. In
```math
J^*(x)=(1-t)(\mu(x)-C(x))h^*(x)+(1-t)C(x)h^*(1/x)
```
we have $`\mu-C=O(|x|)`$ and $`|tx|=\lambda|q/x|`$, whence $`J^*=1+O(p^{-5})`$. The products in (2) are bounded uniformly in $`n`$ and normally convergent. For $`\Re w>1`$ the original nonzero-vector integral bounds $`E_{\Psi,n}^d`$ by $`O(n^{1/2+\epsilon})`$ on compact subsets. For $`\Re w<0`$ use its coefficient reflection and $`\Re s'>6`$. In a neighborhood of $`0\le\Re w\le1`$, the split integrals of the pencil note give $`O(n^{3+\epsilon})`$ on compacta after removing the two elementary poles. This proves (3) from (1) and Poisson summation. For example, the residue at $`w=1`$, for a holomorphic test and $`\Re s>6`$, comes solely from $`n=1`$ and equals
```math
\frac12\widehat\Psi(0)\prod_{p\notin S} J_p^*(p^{1/2-s})
            =\frac12\widehat\Psi(0)\frac{K(s)}{H(s)}.              \tag{4}
```
In the formula the test is evaluated at $`w=1`$.

## 2. The primitive expansion

Now use the compactly supported split test of §3 of the pencil note,
```math
\Psi_\infty(v)=\rho_\infty([v])\psi(|F(v)|_\infty^{1/2}),\qquad
 \Psi_p(v)=\mathbf1_{\rm primitive}(v)\rho_p([v])|F(v)|_p^{-w/2}
                                    \quad (p\in S).
```
For $`\Re w>1,\ \Re s>6`$, sum the coefficients before the integral in (2). On primitive vectors the local value is $`J^*+h^*(\Phi_x-\mu(x))`$, and on imprimitive ones it is $`J^*`$. Summing over the common divisor of the two vector entries introduces the power $`p^{-2w}`$ per valuation step. Thus on each primitive direction the local value becomes
```math
\frac{J^*}{1-t}+h^*(\Phi_x-\mu(x))=G^*_x .
```
Therefore
```math
\mathcal F_\Psi(w,s)=\widetilde\psi(w)
              \sum_D \rho(D) H(D)^{-w}
                         \prod_{p\notin S}G^*_{x_p}(v_D).          \tag{5}
```
Here $`D`$ ranges over the reduced divisors on the support, $`H(D)`$ is the square root of the order discriminant, and $`v_D`$ is primitive up to sign. The symbol $`D(x)`$ in §1 is a local product unrelated to these divisors.

Set $`M(s)=\zeta(2s)\prod_{p\in S}(1+p^{-s})`$. With the radial transform divided out, the series
```math
\mathcal A_\rho(w,s)=\frac{M(s)}{\widetilde\psi(w)}
                                     \mathcal F_\Psi(w,s)
```
is initially
```math
\sum_D \rho(D) H(D)^{-w} Z_D(s)
                 \prod_{p\notin S} \frac{G^*_{x_p}(v_D)}{\Phi_{x_p}(v_D)}.
                                                                    \tag{6}
```
The formula defines the radial quotient also at zeros of $`\widetilde\psi`$. The factor $`M`$ restores the ideal normalization at good places and the omitted maximal split factors at $`S`$. Since $`G^*`$ and $`\Phi`$ have the same order reflection and $`q`$ is unchanged, each ratio in (6) is invariant under $`(w,s)\mapsto(w+2s-1,1-s)`$.

## 3. Order continuation, including the specialization at zero

For each fixed $`B>7`$, on $`-B<\Re s<1+B`$ and $`\Re u`$ sufficiently large in terms of $`B`$, the right side of (6) has meromorphic continuation by a normally convergent series after cancellation of the local denominators. Here and below normal convergence at poles means after clearing the indicated pole factors. In this region
```math
\boxed{\displaystyle
   \Gamma_{\mathbb R}(s)\mathcal A_\rho(w,s)
       =\Gamma_{\mathbb R}(1-s)\mathcal A_\rho(w+2s-1,1-s).}        \tag{7}
```
The region intersects the initial domain of (3) in an open set, for example $`6<\Re s<7`$ with $`\Re u`$ sufficiently large.

To check convergence write the ordinary quadratic character of the fiber as $`\chi_D`$ (the trivial character for a split fiber), with local value $`\chi`$. The product of $`Z_D`$ and the corrections in (6) equals
```math
L(s,\chi_D)\prod_{p\notin S}U_p,\qquad
 U_p=h^*(x) Q_k(z)+(1-\chi z)\frac{h^*(1/x)-h^*(x)}{1-x^2},
```
where $`p^k`$ is the local index and
```math
Q_k(z)=(1-\chi z)\sum_{i=0}^{k-1}x^{2i}+x^{2k}.
```
This follows by multiplying $`G^*`$ by $`(1-\chi z)/(1-z^2)`$ and using the finite geometric sum for $`\Phi`$. It removes possible zeros of $`\Phi`$ in individual correction denominators. The last difference quotient has removable singularities at $`x=\pm1`$.

For details let $`M=B+3`$, so the arguments $`x,1/x`$ lie well inside $`p^{-M}<|X|<p^M`$. For $`\Re u>10M`$ the series estimates in §1 applied to $`g(X)`$ in this whole annulus give $`g(X)=1+O(|q|p^M)`$: of the two finite products only the first factor of $`(\sqrt\lambda X;q)_n`$ can be large. The two arguments of $`D(X)`$ have modulus at most $`|q|p^{2M}`$. Consequently $`h^*(X)=1+O(|q|p^{2M})`$. The same bound holds for the difference quotient on the smaller annulus, by Cauchy's inequality on fixed disks about $`1,-1`$ and the direct bound elsewhere. Thus $`U_p=1+O(p^{-3})`$ for $`k=0`$, while the product over $`k>0`$ is bounded by a fixed power of $`H(D)`$ depending on $`B`$, since $`\prod p^k\le H(D)`$. The conductor of the primitive character is at most $`H(D)^2`$, and the classical Dirichlet functional equation and absolute convergence on the right give a polynomial conductor bound on any compact vertical segment after clearing the possible pole of $`\zeta(s)`$ at one. For example the same bound follows by writing the $`L`$-function as a finite sum of Hurwitz zeta functions and separating their first summands. On the compact angular support $`H(D)\asymp\|v_D\|^2`$, giving normal convergence for sufficiently large $`\Re u`$. The individual completed quadratic order equation now proves (7).

At $`s=0`$, all nonsplit terms vanish since the quadratic character is real even nonprincipal and its $`L`$-function vanishes there. For every globally split term $`Q_k(1)=p^k`$, the second term in $`U_p`$ vanishes, and $`h^*(\sqrt p)=1`$. Hence
```math
\mathcal F_\Psi(1+u,0)=
       2^{-|S|}\widetilde\psi(1+u)
                   \sum_{D\ {\rm split}}\rho(D) H(D)^{-u}.         \tag{8}
```
The argument proves (8) as an actual specialization of (2) by continuation for large $`\Re u`$, using $`M(0)=-2^{|S|-1}`$. The specialized function then continues independently to $`\Re u>0`$ by the point lattice bound. The residue (4) continues separately by the exact product of [`half-step.md`](half-step.md).

## 4. Consequences and domain limitation

The two quantities in the arithmetic limit (10) of the half-step note now come from the same global family. Equation (4) gives $`K/H`$ after removing the test integral. Equation (8) gives the split sum after dividing out its radial and exceptional factors and exhausting the angular cutoffs. They are obtained on different divisors in parameter space. The order equation preserves $`u`$ and the Poisson equation does too. The test class for (7) imposes splitting and support away from branch points, which the Fourier transform in (3) need not preserve. Thus these two identities alone give no iteration at arbitrary test functions near the endpoint.

Even allowing an enlargement of the test space, a meromorphic germ at the corner would fail for tests with nonzero integral at $`w=1`$. Its residue along $`w=1`$ would be a meromorphic germ in $`s`$ by local Laurent expansion along that divisor. Equation (4) and the genuine sequence of poles in (1) of the half-step note forbid such a germ. This argument concerns a germ compatible with the continued residue. It does not exclude asymptotic formulas on sectors or a comparison after additional normalization.
