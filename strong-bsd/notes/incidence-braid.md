# Local reflection relations for a smooth bidegree (2,2) curve

> [Check of the finite pairing](adelic-translations-audit.md). Unitarity fixes the size of the finite Fourier matrix. Its realization by analytic continuation of the global series remains open.

We work over $`k=\mathbb R`$ or $`\mathbb Q_p`$ with the usual additive character and self-dual measure. The incidence curve $`F(v,w)=0`$ and the three variables $`(a,b,s)`$ are as in [`incidence-pair.md`](incidence-pair.md). The following calculations concern the actions on variable angular tests. The particular elementary divisor weight in that note need not be preserved by these actions.

## 1. The three reflections

Use the determinant pairing separately in two copies of $`k^2`$. For a function of the projective direction extend by $`\|w\|^{-2b}`$, with Euclidean norm over the reals and maximum norm over $`\mathbb Q_p`$. Denote the angular Fourier transform of this extension by $`T_b`$. At an ordinary complex parameter
```math
T_b f(y)=\gamma_k(2-2b)\int |[y,w]|^{2b-2}f(w)\,d\ell(w),
     \qquad
     \gamma_k(v)=Z_k(v)/Z_k(1-v),
```
on unit representatives, where $`Z_p(v)=(1-p^{-v})^{-1}`$ and $`Z_\infty(v)=\Gamma_{\mathbb R}(v)`$. Here $`d\ell`$ in an affine coordinate is $`dx/\max(1,|x|_p)^2`$ or $`dx/(1+x^2)`$ respectively. Thus it is unnormalized at finite places and has total mass $`\pi`$ at infinity. The formula follows by integrating over the scalar coordinate, with both signs included in that integral. Initially the angular kernel is locally integrable for $`\Re b>1/2`$, and one can use $`1/2<\Re b<1`$ for the scalar Fourier identity. We use its usual meromorphic interpretation on smooth tests.

The actions and the accompanying parameter changes are
```math
\begin{array}{c|c|c}
 &\text{action on angular functions}&\text{new parameters}\\ \hline
 X & T_a\text{ in }v &(1-a,b,s+2a-1)\\
 Y & T_b\text{ in }w &(a,1-b,s+2b-1)\\
 D & |F(v,w)|^{1-s}\text{ on unit representatives}
                       &(a+s-1,b+s-1,2-s).
 \end{array}
```
All preserve $`u=a+b+s-2`$. They are involutions with the changing parameters by Fourier inversion and the two opposite multiplication exponents. The two Fourier operations commute. For each quadratic fiber separately the braid relations are
```math
YDYD=DYDY,\qquad XDXD=DXDX.                    \tag{1}
```
These are the order-four braid relations in the affine Coxeter diagram with two commuting end nodes. We prove them as integral identities where the fiber is nondegenerate. At degenerate fibers we make no extension by pointwise evaluation.

## 2. An elementary change of variables for the braid

Fix the first direction and write $`Q(w)=F(v,w)`$, assumed nondegenerate. We have to show the equality of operators
```math
\begin{split}
 |Q|^{1-s} T_{b+s-1} |Q|^{2-s-2b} T_b
      =T_b |Q|^{2-s-2b} T_{b+s-1}|Q|^{1-s}.                       \tag{2}
 \end{split}
```
For the kernel evaluated at output $`y`$ and input $`w`$, the left side up to the common gamma factors is
```math
|Q(y)|^{1-s}
 \int |[y,x]|^{2b+2s-4}|Q(x)|^{2-s-2b}|[x,w]|^{2b-2}\,d\ell(x).
```
The right side interchanges $`y,w`$. Take distinct directions with nonzero $`Q`$ values, initially with real parts near $`b=3/5,\ s=1`$. All exponents at the separate singularities exceed $`-1`$. This equality of kernels gives (2) on smooth tests away from the branch points by absolute integration there, since the middle variable may be integrated after the two outside variables. In particular the diagonal of the two outside variables creates no extra mass. The formulas also agree under meromorphic continuation at fixed distinct nonbranch directions by splitting into neighborhoods of the finitely many singularities.

Identify $`k^2`$ with a quadratic étale algebra $`L`$ in which $`Q=cN`$, $`N`$ the norm. Use the linear change $`x\mapsto y w\bar x`$, of absolute determinant $`|N(y)N(w)|`$. It takes $`y`$ to $`N(y)w`$ and $`w`$ to $`N(w)y`$. Thus the first bracket acquires the factor $`|N(y)|`$ and becomes $`|[w,x]|`$. The other acquires $`|N(w)|`$ and becomes $`|[x,y]|`$. The norm acquires $`|N(y)N(w)|`$. The integrand is homogeneous of degree $`-2`$ in the integration variable, so projective normalization leaves only the Jacobian $`|N(y)N(w)|`$. Combining all powers gives the outer factor $`|Q(w)|^{1-s}`$, as required. The proof for the other coordinate is identical.

## 3. The order equation on a coordinate face

At $`b=1`$ the sequence $`D,Y,D`$ returns to $`b=1`$ and sends $`(a,s)`$ to $`(a+2s-1,1-s)`$. Let $`P`$ denote the angular integral in the second coordinate. The exact formula is
```math
\boxed{\displaystyle
       P\bigl[|Q|^{-s}\,T_s(|Q|^{1-s}f)\bigr]
                                      =\kappa_Q(s)\,P f.}          \tag{3}
```
For $`1/2<\Re s<1`$ this follows by Fubini and the quadratic Fourier identity
```math
\widehat{|Q|^{-s}}(y)=\kappa_Q(s)|Q(y)|^{s-1}.
```
On the projective line the symmetric kernel of $`T_s`$ can be moved to $`|Q|^{-s}`$. Simple zeros of $`Q`$ and local integrability of the bracket justify the interchange for bounded $`f`$ because $`|Q|^{1-s}f`$ is bounded. The two powers of $`Q`$ then cancel. The integral $`P`$ may equally be divided by its total mass. This computes the induced operator on the angular mean independently of the higher components of the input.

Let $`\Delta`$ be the polynomial discriminant of $`Q`$ in the chosen coordinates. At a finite prime, let $`d_L`$ be the discriminant of the maximal order and write $`\chi=1,-1,0`$ according as $`L`$ is split, unramified quadratic, or ramified quadratic. Then
```math
\kappa_Q(s)=
       |\Delta/d_L|_p^{1/2-s}
          \frac{\zeta_p(1-s)L_p(1-s,\chi)}
               {\zeta_p(s)L_p(s,\chi)},\qquad
   L_p(v,\chi)=(1-\chi p^{-v})^{-1}.                              \tag{4}
```
To prove it write $`Q(w)=c N(Aw)`$ in an integral basis $`1,\tau`$ of the maximal order. Such a basis exists for any quadratic étale algebra over the local field, including at 2. Put $`\delta=\tau-\bar\tau`$. In these coordinates the determinant pairing is the trace pairing with conjugation and a factor $`\pm1/\delta`$. The character of $`L`$ given by $`\psi(\operatorname{Tr}(\cdot/\delta))`$ has conductor the maximal order since the different is generated by $`\delta`$. The self-dual measure in this basis gives the order volume one. The Fourier transform of $`|N|^{-s}`$ with this pairing is $`\zeta_L(1-s)|N|^{s-1}/\zeta_L(s)`$ by the one-dimensional local integral, or by the product of the two such integrals for the split algebra. The ratio here uses residue cardinality $`p^f`$ for residue degree $`f`$. Hence $`\zeta_L(v)=\zeta_p(v)L_p(v,\chi)`$ in all three cases. The change by $`A`$ supplies $`|\det A|^{-1}`$ from the measure and $`|\det A|^{2-2s}`$ from the transformed norm. Along with $`c`$ this gives $`|c\det A|^{1-2s}=|\Delta/d_L|^{1/2-s}`$.

At the real place
```math
\kappa_Q(s)=|\Delta|^{1/2-s}
       \frac{\Gamma_{\mathbb R}(1-s)\Gamma_{\mathbb R}(1-s+\epsilon)}
            {\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+\epsilon)},
         \qquad \epsilon=\mathbf1_{\Delta<0}.                    \tag{5}
```
For $`Q=xy`$ use the two ordinary scalar Fourier integrals. For $`Q=x^2+y^2`$ the Gaussian Mellin integral gives
$`\pi^{2s-1}\Gamma(1-s)/\Gamma(s)`$, which equals (5) with $`\Delta=-4`$ by duplication. The same linear change of variables applies as in (4).

At a good prime and a primitive first direction, let $`p^j`$ be the index of its quadratic order in the normalization. Since $`|\Delta/d_L|=p^{-2j}`$, comparison with (1) of the joint note gives
```math
\kappa_Q(s)=
   \frac{\zeta_p(1-s)\zeta_p(2-2s)}{\zeta_p(s)\zeta_p(2s)}
             \frac{\Phi_{1/X_s}}{\Phi_{X_s}},\qquad X_s=p^{1/2-s}.
                                                                    \tag{6}
```
This is the same angular multiplier as for the order equation after extracting a scalar independent of the direction. It remains true with the joint weights in the last quotient by their order symmetry. The conductor exponent in (4) is needed for (6), including at a ramified prime. For a fixed rational nonsingular binary quadratic form the regularized product over all places of (4)–(5) is one: the rational discriminant cancels by the product formula, and the remaining maximal discriminant and completed local zeta factors cancel by the global functional equation of the quadratic étale algebra. This last calculation uses the same rational representatives at all places.

## 4. Restriction to the incidence curve

At $`s=0`$, $`Y,D,Y`$ sends $`(a,b,0)`$ to
```math
(a+2b-2,\ 2-b,\ 0).
```
Suppose now the quadratic at the first direction is split with two distinct roots $`P,P'`$, writing $`P,P'`$ also for their unit representatives in the second coordinate. Factor it as
```math
Q(w)=c[w,P][w,P'] .
```
Regard angular densities as distributions relative to $`d\ell`$, and write $`\delta_P`$ for the unit point mass. Then the induced operator on this mass is
```math
\boxed{\displaystyle
       T_{b-1}|Q|^{2-2b}T_b\delta_P
          =\frac{\gamma_k(2-2b)}{\gamma_k(2b-2)}
                       |c|^{2-2b}\delta_{P'}.}                    \tag{7}
```
Indeed $`T_b\delta_P=\gamma_k(2-2b)|[w,P]|^{2b-2}`$. Multiplication by the power of $`Q`$ leaves precisely the power $`2-2b`$ of the other bracket. The product is ordinary and locally integrable initially for $`1/2<\Re b<3/2`$ away from gamma poles. It is the scalar in (7) times $`T_{2-b}\delta_{P'}`$. Now use $`T_{b-1}T_{2-b}=1`$ by Fourier inversion, interpreted meromorphically. The identity is for the composite, and does not require assigning a value to $`|Q|^{2-2b}`$ at either root before the first transform.

For points of the incidence curve the interchange is exactly the involution over the first pencil. Choosing an origin over the algebraic closure and writing $`T_i`$ for the two Abel sums, the two three-step words give
```math
YDY:\ P\mapsto T_1-P,\qquad XDX:\ P\mapsto T_2-P.
```
The composition in this order is translation by $`T_2-T_1\in E(\mathbb Q)`$. This statement does not depend on the temporary choice of origin. The corresponding action on $`\alpha=a-1,\beta=b-1`$, with $`u=\alpha+\beta`$ fixed, is
```math
(\alpha,\beta)\mapsto(\alpha+2\beta,-\beta)
         \mapsto(\alpha-2u,\beta+2u).                              \tag{8}
```
Distributions given by integration over compact parts of the split incidence curve away from branch directions obey the same local rule by integration of (7) over the first variable. The two roots are taken with the same mass by an invariant differential because the involution acts as minus one on it.

## 5. Global heights and translation

For a rational point $`P`$, write $`L_i(P)`$ for the ordinary multiplicative projective height in the $`i`$-th pencil, with norms as at the start of §1. These heights include all places, unlike the order heights in the pencil series. Let $`P'=T_1-P`$ and take unit representatives locally in (7), including for the fixed first coordinate. Then
```math
\prod_v |c_v|_v=
               \frac{L_2(P)L_2(P')}{L_1(P)^2}.                   \tag{9}
```
Take any rational vectors for the first coordinate and the two roots. The scalar in their factorization is rational, with product of absolute values one. Passing to local unit representatives divides by the squared norm of the first vector and multiplies by the norms of the other two. This proves (9), and Gauss's lemma makes the scalar a unit at every prime of the good integral model. Equation (9) also holds at a double root, by factoring the square with the same primitive root twice.

Remove the scalar gamma ratio in (7) at each place. This is equivalent to regularizing its global product by the functional equation of the completed Riemann zeta function at the two arguments. The remaining action on a coefficient function $`f`$ on rational points sends
```math
f(P)\longmapsto f'(P')=
                 \left(\frac{L_2(P)L_2(P')}{L_1(P)^2}\right)^{-2\beta}
                                  f(P).
```
At double roots this last expression defines the extension, since $`|c|`$ is the continuous nonzero quotient from the factorization in a local chart with unit leading coefficient. We use only this arithmetic rule at such points. Define
```math
\Theta_{\alpha,\beta}(f)=\sum_{P\in X(\mathbb Q)}
                         L_1(P)^{-2\alpha}L_2(P)^{-2\beta}f(P).
```
If $`X(\mathbb Q)`$ is nonempty, choose a rational origin. Both $`\log L_i(P)`$ are $`h(P)+O(\sqrt{h(P)}+1)`$ in the canonical $`x`$-height $`h=2\widehat h`$. Indeed the degree-two height differs from the height of $`2O`$ by a degree-zero height, a linear form on the free point lattice up to a bounded error. Thus the sum converges absolutely for bounded $`f`$ and $`\Re u>0`$. The transformed functions grow at most exponentially in $`\sqrt{h(P)}`$ at fixed parameters by the same estimate. The involution and $`L_1(P')=L_1(P)`$ give exactly
```math
\Theta_{\alpha+2\beta,-\beta}(f')
                                =\Theta_{\alpha,\beta}(f).        \tag{10}
```
There is a second identity with the roles exchanged. On multiplying the two the transport is along (8). In particular there is no unknown height scalar at any good or exceptional prime in these arithmetic translations.

## 6. Removing the variable multiplier with canonical metrics

Write $`\iota_i`$ for the involution of the $`i`$-th pencil and $`T\in E(\mathbb Q)`$ for the translation $`\iota_2\iota_1`$. There are continuous functions $`\varphi_{i,v}`$ on $`X(\mathbb Q_v)`$ vanishing identically outside finitely many places, and real constants $`c_v^\circ`$ zero outside finitely many places, with
```math
\begin{split}
 \varphi_{i,v}(\iota_i P)&=\varphi_{i,v}(P),\\
 \log|c_{ij,v}(P)|_v+\varphi_{j,v}(P)+\varphi_{j,v}(\iota_iP)
                         -2\varphi_{i,v}(P)&=c_v^\circ\quad(i\ne j),\\
                    \sum_v c_v^\circ&=h(T)/2.                      \tag{11}
 \end{split}
```
Here $`c_{12,v}`$ is the scalar in (7), $`c_{21,v}`$ the corresponding scalar for the other pencil. The equality of the constants for the two orders of the pair is part of the normalization.

To see this, let $`D_i`$ be the pullback of infinity by the $`i`$-th map and choose a geometric ramification point $`A_i`$. Then $`D_i\sim2[A_i]`$ and $`2(A_2-A_1)=T`$. Equip $`D_i`$ with the canonical Néron metric giving the height
```math
h_i^\circ(P)=h(P-A_i).
```
This height is independent of the chosen geometric branch point because the possible changes are 2-torsion. Explicitly, over a finite Galois extension defining the branch points and the equivalences, one can use twice the canonical local height for the origin at $`P-A_i`$ minus the logarithm of the absolute value of a function with divisor $`D_i-2[A_i]`$. Take the Galois average to descend the metric, with the usual absolute height convention over extensions. The local heights for the origin sum to $`h/2`$. Equivalently the equivalence transports the canonical metric on $`2[O]`$, including its continuous metric on the fiber at the origin. The product formula cancels the rational functions used to change sections.

Let $`\varphi_{i,v}`$ be the difference between that local height function and the pullback of the standard projective metric used in $`L_i`$. In the affine chart the latter is the logarithm of the norm of $`(x_i(P),1)`$. The difference extends continuously across $`D_i`$ since the polar divisors agree. Both metrics come from the same integral models outside finitely many primes. Pullback by $`\iota_i`$ leaves the canonical local height unchanged up to a constant by functoriality and uniqueness of Néron functions up to constants for a fixed divisor. That constant is zero by squaring the involution. Thus $`\varphi_{i,v}`$ is invariant too.

For $`i=1,j=2`$ put $`r(P)=F((x_1(P),1),(1,0))`$, with $`x_1=x`$, $`x_2=y`$. Its divisor is
$`D_2+\iota_1^*D_2-2D_1`$. Indeed the leading coefficient is the norm along the first double cover of the section defining infinity on the second, after trivializing the degree-two line on the target. This formula also follows by pulling back the two roots of $`F(v,(1,0))`$ with multiplicities and subtracting twice the first pole divisor. The second left side of (11), initially away from the poles, is therefore
```math
\log|r(P)|_v+\lambda_{2,v}^\circ(P)
         +\lambda_{2,v}^\circ(\iota_1P)-2\lambda_{1,v}^\circ(P),
```
where $`\lambda_{i,v}^\circ`$ denotes the canonical local height. It is constant by the principal-divisor rule for Néron functions. This argument can first be made over the extension used for the metrics and then averaged. Summing over the places gives $`2h(A_2-A_1)=h(T)/2`$ by the parallelogram identity. To compute this sum one can use a geometric point outside the finitely many supports and average over its places, so no rational point on the torsor is needed. Interchanging the pencils gives constants with the same sum. If the two lists are $`C_{12,v},C_{21,v}`$, add $`(C_{21,v}-C_{12,v})/4`$ to the second local height. The global height is unchanged and both new constants equal their former average. This proves (11).

For $`u=\alpha+\beta\ne0`$, set
```math
f_{\alpha,\beta,v}(P)=\exp\left(
          -2\alpha\varphi_{1,v}(P)-2\beta\varphi_{2,v}(P)
                       +\frac{\alpha\beta}{u}c_v^\circ\right).
```
Equation (11) gives
```math
f_{\alpha+2\beta,-\beta,v}(\iota_1P)
          = |c_{12,v}(P)|_v^{-2\beta} f_{\alpha,\beta,v}(P),
                                                                    \tag{12}
```
and the interchanged equation. In particular the local incidence measure with this density relative to an invariant differential satisfies both three-step transformations with the scalar gamma ratios removed, off the branch points. These measures do not require a rational origin.

For the rational sum put $`f_{\alpha,\beta}=\prod_v f_{\alpha,\beta,v}`$. With a rational origin and $`\overline P`$ the vector of $`P`$ in the real free point space, write $`A_i`$ in that space as half the vector of the Abel sum $`T_i`$. Then completing the square gives
```math
\boxed{\displaystyle
  \Theta_{\alpha,\beta}(f_{\alpha,\beta})
      =\sum_{P\in E(\mathbb Q)}
         \exp\!\left[-2u\,h\!\left(\overline P-A_1-
                                     \frac{\beta}{2u}\overline T\right)\right].} \tag{13}
```
Here for complex coefficients the quadratic form is extended bilinearly. For real $`u>0`$ the right side is periodic in $`\beta`$ with period $`2u`$, exactly as in (8). The additive term $`\alpha\beta h(T)/(2u)`$ from (11) cancels the shift cost in the quadratic identity. On a nontrivial torsor the corresponding rational sum is empty.

## 7. Averaging the translations

Let $`T_1',\ldots,T_r'`$ be any $`r`$ independent rational points in positive rank. Keep the first pencil and for each $`T_j'`$ choose the second pencil by adding $`T_j'`$ in the degree-two Picard variety. The resulting translations generate a sublattice of finite index. For the theta function with independent real shifts along these directions one has exactly
```math
\int_{[0,1]^r}\sum_{P\in E(\mathbb Q)}
     \exp\!\left(-2u\,h\!\left(\overline P-A_1-
                                 \sum_j t_j\overline T_j'\right)\right)\,dt
    =\frac{d_E}{\sqrt{R_E}}\left(\frac{\pi}{2u}\right)^{r/2}.      \tag{14}
```
Indeed the shift parameters push forward uniform probability to Haar probability on the real point space modulo the free lattice, independent of the finite index. Unfold over that lattice and use the Gaussian integral in the height metric. The torsion multiplicity is $`d_E`$. For each single shift, including those of (13), Poisson summation gives the same leading term with a uniform relative $`O_E(e^{-c_E/u})`$ error for real shifts and some $`c_E>0`$ as $`u\downarrow0`$.

Thus the translation action fixes the shape of the rational theta sum and identifies its constant Fourier coefficient. Equations (7) and (12) also allow the local incidence measure to be multiplied by a scalar independent of $`\alpha,\beta`$ at each fixed $`u`$. A normalization linking the global incidence measure to the rational sum, including the multiplicity of the locally soluble classes, still has to be proved. In particular (14) is an arithmetic evaluation and does not involve $`C_E`$.
