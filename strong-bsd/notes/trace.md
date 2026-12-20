# Compatible products of logarithms on modular curves

The previous closed-period construction computes the limit along one path. Here there is a different construction with a precise transition law. Each of the $`r`$ factors can vary in its own sequence of modular curves. The trace of their product at every step equals the preceding product. There is a corresponding integral statement for products of Kummer classes. Neither result evaluates the specified path in terms of rational point heights.

## 1. A two-sided norm calculation

Fix $`N`$ and the weight-two newform $`f`$ as before. For $`N\mid k`$ set
```math
\Gamma[k]=\left\{\begin{pmatrix}A&B\\ C&D\end{pmatrix}\in
 \Gamma_0(N): k\mid C,\ k/N\mid B\right\}.
```
Writing $`z=(k/N)\tau`$ identifies its curve with $`X_0(k^2/N)`$. The Fricke operator $`W:z\mapsto -1/(Nz)`$ normalizes this group. In the following, actions of a matrix on weight $`w`$ forms use the slash operator with determinant to the power $`w/2`$. Put
```math
\theta_k(z)=\Delta(kz),\qquad
 D_k(z)=\frac{\theta_k(z)}{(\theta_k|_{12}W)(z)}
 =(\sqrt N z)^{12}\frac{\Delta(kz)}{\Delta(-k/(Nz))}.
```
These are rational modular units for the indicated group, as is seen from
```math
D_k((k/N)\tau)=(k/\sqrt N)^{12}
                               \Delta((k^2/N)\tau)/\Delta(\tau).
```

Let $`p`$ be a prime with $`p\mid k/N`$, and $`b`$ positive prime to $`p`$. For the covering from $`\Gamma[bpk]`$ to $`\Gamma[bk]`$ the degree is $`p^2`$, and for every divisor $`e\mid b`$ one has
```math
\operatorname{Norm}(D_{epk})=
                    (D_{ek}^{p+1}/D_{ek/p})^p.                    \tag{1}
```
In particular there is no undetermined multiplicative constant.

**Proof.** Coset representatives can be taken to be the products
```math
\begin{pmatrix}1&0\\bk u&1\end{pmatrix}
 \begin{pmatrix}1&(bk/N)v\\0&1\end{pmatrix}
 \quad (u,v\bmod p).
```
Indeed the off-diagonal entries divided by $`bk/N,bk`$, respectively, of a matrix in $`\Gamma[bk]`$ can be killed modulo $`p`$ by multiplying by the inverse of such a representative on the right, since both diagonal entries are units modulo $`p`$. The choices are unique.

In the variable $`w=ekz`$ the representative is a lower unipotent with entry $`(b/e)u`$ followed by an upper translation by a multiple of $`p`$. The $`p`$ distinct weight-twelve translates in the numerator, each repeated $`p`$ times, are
```math
\Delta(pw),\quad
                p^{-12}\Delta((w+j)/p)\quad(1\le j\le p-1).
```
For the latter assertion, factor the dilation by $`p`$ times the lower unipotent with entry $`c=(b/e)u\ne0\bmod p`$ as an integral determinant-one matrix times $`\left(\begin{smallmatrix}1&j\\0&p\end{smallmatrix}\right)`$, with $`cj\equiv1\bmod p`$. The $`q`$-product gives
```math
\prod_{j=0}^{p-1}\Delta((w+j)/p)
          =(-1)^{p-1}\Delta(w)^{p+1}/\Delta(pw).
```
Thus the product of all numerator translates is a constant times
$`(\theta_{ek}^{p+1}/\theta_{ek/p})^p`$.
The product in the denominator is the Fricke transform of this product because Fricke permutes the cosets and normalizes both groups. Constants cancel, giving (1).

## 2. Exact trace and the limit along the imaginary axis

Choose an auxiliary integer $`a>1`$ prime to $`p`$, and define
```math
H_{p,k}=D_k^p/D_{k/p},\qquad
 S_{p,k}=H_{p,k}^a/H_{p,ak},\qquad
 c_p'=12(p-1)(a-1).
```
The prime on $`c_p'`$ distinguishes this normalization from a Tamagawa number. With $`a\mid b`$, (1) gives
```math
\operatorname{Norm}_{\Gamma[bpk]/\Gamma[bk]} S_{p,pk}
                = S_{p,k}^{\,p^2}.                               \tag{2}
```
Indeed $`D_{ek}`$ pulled back from the lower level has norm $`D_{ek}^{p^2}`$, so taking the $`p`$-th power of (1) and dividing by this norm gives $`H_{p,ek}^{p^2}`$.

At $`z_\ast=i/\sqrt N`$ the Fricke involution fixes the argument, and $`D_k(z_\ast)=1`$. Along $`z=iy`$ every $`D_k`$ is positive. Define for a matrix $`\gamma`$ preserving the upper half-plane
```math
B_{p,k,\gamma}(z)=
       \frac1{c_p'}\int_{z_\ast}^{z}\gamma^*(dS_{p,k}/S_{p,k}).
```
The integral is single valued upstairs. For $`\gamma=1`$ it is $`(c_p')^{-1}\log S_{p,k}(iy)`$ on the imaginary axis. Using (3) of the closed-period note as a model, put
```math
A(u)=24\sum_{j\ge1}\log(1-e^{-2\pi j u}),\qquad t=\log(\sqrt N y).
```
Then
```math
\log D_k(iy)=12t-2\pi k(y-1/(Ny))+A(ky)-A(k/(Ny)).
```
In $`S_{p,k}`$ the term linear in $`k`$ cancels. All remaining errors are linear combinations of $`A(hy),A(h/(Ny))`$ with $`h=k,k/p,ak,ak/p`$. The elementary bound
```math
|A(u)|\ll u^{-1}e^{-\pi u}\quad(u>0)
```
follows by integral comparison for $`u\le1`$ and the geometric series for $`u\ge1`$. Thus $`B_{p,k,1}(iy)`$ tends to $`t`$ for each fixed $`y>0`$. Also $`S_{p,k}`$ has no zero or pole at either end of this path. In fact in the expression $`D_k(z)=(k/\sqrt N)^{12}\Delta(kz)/\Delta(Nz/k)`$, the difference of the exponents in $`H_{p,k}`$ is $`pk-k/p`$, and the corresponding term for $`S_{p,k}`$ is zero. Fricke exchanges the endpoints and inverts the unit.

## 3. Independent primes remove the product error

Take distinct primes $`p_1,\ldots,p_r`$, all prime to $`a`$, and $`k_i=N p_i^{n_i}`$, $`n_i\ge1`$. Let $`L=aN\prod_i p_i^{n_i}`$ and $`\mathbf n=(n_1,\ldots,n_r)`$. Work on the curve for $`\Gamma[L]`$, with the differential $`\omega_f=2\pi i f(z)\,dz`$. The following integrals are indexed by left cosets in $`\Gamma[L]\backslash\Gamma_0(N)`$:
```math
\mathcal I_{\mathbf n}(\gamma)=
  \frac1{r!}\int_{i\infty}^{0}
     \omega_f\prod_{i=1}^r B_{p_i,k_i,\gamma}(z).                   \tag{3}
```
The inner primitives have at most logarithmic growth in cusp parameters. Exponential decay of $`f`$ at both ends gives convergence. The lower endpoint of every primitive is the *same point upstairs*. This convention avoids branch ambiguities in the trace.

Increasing $`n_i`$ by one, take the $`p_i^2`$ representatives $`\alpha`$ for the finer group in $`\Gamma[L]`$. Then
```math
\boxed{\displaystyle
 \frac1{p_i^2}\sum_\alpha\mathcal I_{\mathbf n+\mathbf e_i}(\alpha\gamma)
                         =\mathcal I_{\mathbf n}(\gamma).}          \tag{4}
```
For $`j\ne i`$ the form $`d\log S_{p_j,k_j}`$ is already invariant by $`\Gamma[L]`$, so its primitive in this calculation stays exactly the same. For $`i`$, differentiate (2), apply $`\gamma^*`$, and integrate from the common starting point. This proves (4) before the outer integral is taken. In contrast, averaging the square of a single varying primitive would require its second moment.

For the identity cosets one has
```math
\boxed{\displaystyle
 \mathcal I_{\mathbf n}(1)
   = C_E+O_{E,a,\mathbf p}(\exp(-c\sqrt{\min_i k_i})).}             \tag{5}
```
Indeed, subtract $`t^r`$ from the product, telescope, and use the bound for $`A`$. Every error term contains a factor bounded by a polynomial in $`y,y^{-1}`$ times $`e^{-c_0 k_i y}`$ or $`e^{-c_0 k_i/y}`$. The remaining factors have polynomial growth in $`y,y^{-1}`$ uniformly in all the levels. Cusp decay bounds the measure by a fixed polynomial times $`e^{-c_1(y+1/y)}\,dy`$. Reserving half that decay for integration and using the arithmetic-geometric mean inequality gives (5) by Mellin transformation.

Thus the integrals, divided by the coset index, are compatible complex masses on the finite coset sets. The analytic coefficient is the limiting value **after multiplication by the index on the nested identity cosets**. Compatibility does not evaluate this local limit by the total mass. No bounded-variation assertion is implicit here.

## 4. Arithmetic transfer

Let $`Y_{\mathbf n}`$ be the open modular curve with the cusps deleted. One can use modular stacks or restrict to a torsion-free base level to avoid elliptic stabilizers. In the latter case impose a fixed full level $`M\ge3`$ prime to all the $`p_i`$. The same coset proof works with both off-diagonal entries multiplied by $`M`$, prior to taking the quotients, since $`M`$ is invertible modulo each $`p_i`$. Work over the corresponding cyclotomic field. On these opens the transition is finite étale.

For a coefficient prime $`\ell\notin\{p_1,\ldots,p_r\}`$ and each $`h\ge1`$ take the Kummer classes $`\delta_h S_i`$ of these units in étale $`H^1(Y_{\mathbf n},\mu_{\ell^h})`$. Abbreviate $`S_i=S_{p_i,k_i}`$. Then
```math
\mathcal C_{\mathbf n,h}=
 \delta_h S_1\smile\cdots\smile\delta_h S_r
 \in H^r(Y_{\mathbf n},\mu_{\ell^h}^{\otimes r}),\qquad
 p_i^{-2}\operatorname{cor}\mathcal C_{\mathbf n+\mathbf e_i,h}
       =\mathcal C_{\mathbf n,h}.                                \tag{6}
```
The projection formula moves every unchanged class outside the corestriction. For the remaining class Kummer transfer is the norm in (2). The same proof with the norm and projection formula for Milnor symbols in the function fields gives the identity for $`\{S_1,\ldots,S_r\}`$ after inverting the tower primes. These statements make no claim of nonvanishing. For instance over an algebraic closure the ordinary higher étale cohomology of an affine smooth curve with these coefficients vanishes above degree one.

One can also retain the separate logarithms. Here is a construction that avoids the alternating cup. On the finer cover write $`T_\alpha^{\,\ell^h}=S_{p_i,pk_i}`$ on the sheets, with $`p=p_i`$. For integers $`u,v`$ such that $`p^2u+\ell^h v=1`$, the map
```math
(T_\alpha)_\alpha\ \longmapsto\
                    S_i^v\left(\prod_\alpha T_\alpha\right)^u
```
takes these choices of roots to an $`\ell^h`$-th root of $`S_i`$, by (2). Different Bézout solutions give the same map. The sheets may permute, so the symmetric product descends. Multiplying a single root by $`\zeta\in\mu_{\ell^h}`$ multiplies the image by $`\zeta^u`$. Since $`u`$ is a unit modulo $`\ell^h`$, this is surjective on root choices. Adjoining the other coordinates pulled back from below gives the corresponding map in all $`r`$ coordinates. At successive transitions the exponents combine as normalized averages. More explicitly, a transition of degrees $`D_1,D_2`$ with inverse exponents $`u_1,u_2`$ has product exponent $`u_1u_2`$ and correcting exponent $`(1-D_1D_2u_1u_2)/\ell^h`$ on the lower unit. This proves compatibility for repeated averaging, as does reduction of the same equation for changing $`h`$.

The normalized real products in (3) involve primitives of the individual forms and a specified Betti path. They are not the ordinary cup in (6). In particular, identifying (6) with a height determinant would still leave a comparison of realizations and of the path. The integral arithmetic transfer retains the raw units. It does not invert $`12(p_i-1)(a-1)`$ at a coefficient prime dividing that integer.

## 5. Dependence on the chosen path

There is an explicit limit over any *fixed* $`\gamma\in\Gamma_0(N)`$:
```math
\lim_{\min n_i\to\infty}\mathcal I_{\mathbf n}(\gamma)
   =\frac1{r!}\int_{i\infty}^0 \omega_f
                         \left(\log\frac{\gamma z}{\gamma z_\ast}\right)^r .
                                                                    \tag{7}
```
The logarithm means the difference of two logarithms on the upper half-plane. To verify (7), use the holomorphic logarithm of $`\Delta(w)`$ given by $`2\pi i w+24\sum_{j\ge1}\log(1-e^{2\pi i j w})`$. The expression for $`\log D_k(w)`$ contains $`12\log w`$, a constant, a term linear in $`k`$, and two remainders bounded by $`|A(k\Im w)|`$ and $`|A(k\Im(-1/(Nw)))|`$. The linear terms cancel in $`S_{p,k}`$, and the constant cancels by subtraction at $`\gamma z_\ast`$. For $`w=\gamma(iy)`$ the two imaginary parts are bounded below by $`c_{\gamma,N}/(y+1/y)`$. This gives pointwise convergence and a polynomial majorant in $`y,y^{-1}`$ as in (5). The assertion follows by dominated convergence.

Equation (7) shows why an unrestricted passage from the arithmetic trace to its density at the identity requires care. Choose integers $`b_j\to\infty`$ divisible by $`a\prod_i p_i^j`$, and let $`\gamma_j z=z+b_j`$. At every fixed finite level these give the identity coset eventually. But the values of the right side of (7) tend to zero. Indeed the logarithmic difference tends pointwise to zero, and its absolute value is bounded by $`|\log(\sqrt N y)|`$ by integrating $`i/(b_j+iv)`$ on the vertical segment between $`1/\sqrt N`$ and $`y`$. The cusp-form majorant is integrable with all those logarithmic powers. At the identity the value of (7) is $`C_E\ne0`$. Thus the limiting values on these branches cannot extend to a continuous function on the inverse limit of the finite coset sets. Compatible finite traces alone give no such continuity.

## 6. A nonzero arithmetic class in rank two

Now take distinct primes $`p,q`$ prime to $`aN`$, $`i,j\ge1`$, and put
```math
S_p=S_{p,N p^i},\quad S_q=S_{q,N q^j},\qquad
       L=aN p^i q^j.
```
Assume $`N>1`$. At the cusp $`z=1/p^i`$ on the curve of $`\Gamma[L]`$, set
```math
m=(a^2-1)(p^2-1)p^{2i-1}q^j .
```
Then $`S_p`$ has order $`m`$ and $`S_q`$ has order zero. The boundary of the symbol is
```math
\partial_{1/p^i}\{S_p,S_q\}
           =\zeta\,N^{6(a-1)(q-1)m},                              \tag{8}
```
where $`\zeta`$ is a root of unity and $`\partial\{u,t\}=\bar u`$ for a unit and uniformizer. In particular the class is nontorsion.

To check (8), scale the cusp by the matrix with diagonal 1, upper-right 0 and lower-left $`C=p^i`$. The width is $`L`$, since it is the least positive integer $`w`$ with $`L/N\mid w`$ and $`L\mid C^2w`$. For $`x`$ a multiple of $`N`$, use
```math
D_x(z)=(x/\sqrt N)^{12}\Delta(xz)/\Delta(z/(x/N)).
```
The order divided by the width and the leading coefficient up to a root of unity are respectively
```math
\frac{\gcd(C,x)^2-N}{x},\qquad
       \left(\frac{\gcd(C,x)}{\sqrt N}\right)^{12}.
```
Indeed the first dilation factors at the cusp as in the closed-period calculation, contributing the scalar $`(\gcd(C,x)/x)^{12}`$. The second is the argument $`z/(x/N)`$ transformed by the lower unipotent of entry $`C(x/N)`$, so the weight factors cancel. For $`x=N p^i,N p^{i-1}`$ and their multiples by $`a`$, substitution yields
```math
\operatorname{ord} S_p/L
              =(a-a^{-1})(p^2-1)p^{i-1}/N .
```
For $`x=N q^j,N q^{j-1}`$ and their multiples by $`a`$, all four greatest common divisors are one. The two terms of each $`H`$ then cancel in the order and give the leading coefficient $`N^{-6(a-1)(q-1)}`$ for $`S_q`$. This proves (8).

At any prime of the cusp field over a prime dividing $`N`$, the additive valuation of (8) is nonzero. Its Kummer image is thus nonzero in $`H^1`$ of that field with $`\mathbb Q_\ell(1)`$ coefficients for every $`\ell`$. By compatibility of Kummer cup residues with tame symbols this detects the corresponding rational étale class on the open curve, for instance after passing to the fixed auxiliary full level of §4. Such a pullback only multiplies the residue valuation by nonzero ramification factors.

## 7. Why the obvious projection loses this class

At the first step for a prime $`p\nmid aN`$, the degree from $`\Gamma[aNp]`$ to $`\Gamma[aN]`$ is $`p(p+1)`$, not $`p^2`$. Reduction modulo $`p`$ is surjective onto $`\operatorname{SL}_2(\mathbb F_p)`$, by elementary unipotents, and the subgroup at the higher level reduces to the diagonal torus. In the orbit of the line determining $`\Delta(peNz)`$ for $`e\mid a`$, all $`p+1`$ lines now occur, each $`p`$ times. In the coordinates $`w=eNz`$ the distinct translates in the product calculation of §1 are $`\Delta(pw)`$ and $`p^{-12}\Delta((w+b)/p)`$ for **all** $`b\bmod p`$. This time their product is a constant times $`\Delta(w)^{p+1}`$. Dividing by the Fricke transform proves
```math
\operatorname{Norm}(D_{epN})=D_{eN}^{p(p+1)},\qquad
 \operatorname{Norm}(S_{p,Np})=(D_N^a/D_{aN})^{(p-1)p(p+1)}.
```

Independence by the Chinese remainder theorem holds at this step as well. The maps for the $`p`$ and $`q`$ conditions have the product of the degrees, since both elementary unipotents can be prescribed simultaneously. The unchanged factor in each projection is pulled back from below. Thus, writing $`\pi`$ for the map to the common curve of $`\Gamma[aN]`$, the projection formula and (2) give
```math
\frac1{\deg\pi}\pi_\ast
   \bigl(\delta S_p\smile\delta S_q\bigr)
  =(p-1)(q-1)\,\delta(D_N^a/D_{aN})\smile
                     \delta(D_N^a/D_{aN})=0                       \tag{9}
```
over $`\mathbb Q_\ell`$, by graded commutativity. The same calculation works in rational Milnor $`K`$-theory. One may work with the additional full level as in §4. In particular this unweighted trace followed by projection to the original elliptic curve cannot supply the missing regulator.

The analytic product is symmetric, and its normalized first-step trace is the square of a common logarithmic primitive. It does not vanish by this alternating argument. The combination of (5), (8), and (9) distinguishes three issues. There is an analytic approximation, its units support a nonzero arithmetic class, and the direct untwisted projection kills that class. A comparison would have to retain additional information.
