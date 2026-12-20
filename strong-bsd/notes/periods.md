# Finite level changes in the harmonic pairing

This note uses the notation and unfolded identity (1) of the local comparison note. It studies one way of trying to extract the missing rational period. The conclusion is a restriction on that approach, with no claim of priority. I have not proved the regulator comparison.

The input is a normalized weight-two newform $`f`$ of an elliptic curve of conductor $`N`$, with real coefficients, and a primitive odd quadratic character $`\chi`$ of conductor $`M`$ coprime to $`N`$. Write $`H(z,u)`$ for the completed weight-one Eisenstein series used there, $`H_j=[u^j]H`$, and $`\theta=H_0`$. Use the index-normalized pairing
```math
J(h,a,b;u,v)=
 \frac{1}{[\mathrm{SL}_2(\mathbb Z):\Gamma_0(L)]}
 \int_{\Gamma_0(L)\backslash\mathbb H}
 \overline{f(hz)}H(az,u)H(bz,v)\,dx\,dy
```
for positive integers $`h,a,b`$, with $`L`$ any multiple of $`Nh,Ma,Mb`$. This average is unchanged on increasing the level. Write $`J_0=J(1,N,1;u,v)`$.

## Result

All the pairings $`J(h,a,b;u,v)`$ are $`J_0`$ times Laurent polynomials with rational coefficients in $`p^u,p^v`$ for primes dividing $`NMhab`$. In particular if $`r,s`$ are the two analytic ranks, the projection of every $`H_i(az)H_j(bz)`$ on every $`f(hz)`$ vanishes for $`i+j<r+s`$. At total degree $`r+s`$, for fixed $`i,j`$, all these projections are rational multiples of the one with $`(h,a,b)=(1,N,1)`$. The same holds if one uses the unnormalized integrals, since level indices are integers.

The assertion concerns oldforms obtained by dilations. It need not hold for other class group characters.

## Proof

Write $`F|_k g=\det(g)^{k/2}(cz+d)^{-k}F(gz)`$ and $`D_a=\mathrm{diag}(a,1)`$. For the descent use the normalized translates $`F|_k D_a`$. Their pairing is $`h\sqrt{ab}\,J(h,a,b;u,v)`$.

**Fricke and Hecke identities.** In the normalization of the comparison note,
```math
H(\cdot,u)|_1 W_M=-i M^{-u}H(\cdot,-u),\qquad
 W_M=\begin{pmatrix}0&-1\\M&0\end{pmatrix}.
```
To check this put $`w=(Mmz+n)/\sqrt{My}`$, $`w'=(dz-c)/\sqrt y`$, and write $`\Theta(t)=\sum_{m,n}\chi(n)\bar w e^{-\pi t |w|^2}`$ and $`\Theta'(t)=\sum_{d,c}\chi(d)\bar w' e^{-\pi t|w'|^2}`$. The prime here is a label. The two series $`H`$ and $`H|_1 W_M`$ are their Mellin integrals against $`t^u\,dt/(4\sqrt y)`$. Splitting $`d\bmod M`$ and applying plane Poisson summation gives
```math
\Theta'(t)=-i(Mt^2)^{-1}\Theta(1/(Mt)).
```
Indeed the dual vectors are $`-i(Mmz-n)/(M\sqrt y)`$, the Fourier multiplier for the conjugate-linear Gaussian is $`-it^{-2}\bar\xi`$, and the residue sum is $`i\sqrt M\chi(n)`$. Changing $`n`$ to $`-n`$ accounts for the odd sign. Mellin substitution proves the claimed formula.

For $`U_p F=p^{-1}\sum_{j=0}^{p-1}F((z+j)/p)`$, one has
```math
U_p H(z,u)=(p^{-u}+\chi(p)p^u)H(z,u)-\chi(p)H(pz,u),
 \qquad U_p f(z)=a_p f(z)-\mathbf1_{p\nmid N}p f(pz).
```
The first identity follows directly from the lattice sum. In rows $`c`$ divisible by $`p`$ one obtains $`p^{-u}H(z,u)`$ if $`p\nmid M`$. For the other rows, $`cj+pd`$ runs over the integers and $`\chi(d)=\chi(p)\chi(cj+pd)`$. Subtract the rows with $`p\mid c`$ to obtain the two remaining terms. If $`p\mid M`$, all rows have $`p\mid c`$. On writing $`c=pc'`$ the average of $`\chi(d-c'j)`$ is zero unless $`M\mid c'`$, by primitivity, and equals $`\chi(d)`$ otherwise. The second identity is the newform coefficient relation. The same identities hold with $`z`$ replaced by $`az`$ when $`p\nmid a`$, because multiplication by $`a`$ permutes the translation indices modulo $`p`$.

**Descent.** At each prime let $`n=v_p(N),m=v_p(M)`$. Attach to the three factors the intervals
```math
[v_p(h),v_p(h)+n],\quad [v_p(a),v_p(a)+m],\quad
 [v_p(b),v_p(b)+m].
```
Let $`D`$ be their total width, the largest right endpoint minus the smallest left endpoint. Divide out any common dilation. For normalized translates this leaves the average unchanged by change of variables. Here and below one may compute the average on any common finite-index subgroup. Conjugation preserves hyperbolic area, and the normalized slashes cancel the automorphy factors against $`y^2`$ in $`dx\,dy=y^2d\mu`$.

With the minimal common level $`L`$, applying $`W_L`$ simultaneously reflects *all* intervals. Indeed the new indices are $`L/(Nh),L/(Ma),L/(Mb)`$, respectively. The scalar is a sign times $`M^{-u-v}`$, and the variables become $`(-u,-v)`$, by Fricke for $`f`$ and the formula above. This transformation applied twice gives the identity. By the two completed functional equations and (1) of the comparison note, $`J_0(-u,-v)=(-1)^{r+s}J_0(u,v)`$.

Suppose $`D>\max(n,m)`$. No interval covers the full width, so some extreme endpoint belongs to only one interval. Reflect if necessary so that the unique endpoint is on the left at zero. Call the corresponding undilated-at-$`p`$ factor $`F`$, of weight $`k`$, leaving its other dilations implicit. Both other indices are divisible by $`p`$. Change variable to $`w=pz`$, divide those two indices by $`p`$, and average $`F(w/p)`$ over the translations $`w\mapsto w+j`$. The other two factors are periodic. To justify this averaging, intersect the finitely many translated period subgroups and use the invariance of the index-normalized integral under each change of variable. The replacement for the first factor is $`p^{-k/2}U_p F`$, conjugated for $`f`$.

The term proportional to $`F`$ has smaller width. A term with $`F|_k D_p`$ occurs only if this factor is unramified at $`p`$, and has coefficient of absolute value $`1/p`$ in normalized translates. If $`D>1`$ this term has smaller width as well. For $`D=1`$ all three forms are unramified at $`p`$. The second term then flips the three $`p`$-indices $`0,1,1`$ to $`1,0,0`$ and changes no other index. Reflecting all intervals and applying the same calculation once more to this term gives, after reflecting back, the original pairing with coefficient $`1/p^2`$, plus lower-width terms. The two Fricke scalars cancel. Divide by $`1-p^{-2}`$.

This is induction on the sum of excess widths. When using unnormalized translates, all changes have rational Laurent coefficients. For the $`U_p`$ calculation the direct prefactor is $`p^{-2}`$, and for simultaneous reflection the additional ratio of square roots is $`L/(Mab)`$. Removing a common dilation contributes its inverse square.

**Minimal widths.** Now $`D=\max(n,m)`$ everywhere. Since $`(N,M)=1`$, we have $`h\mid M`$, $`a,b\mid N`$, and $`L=NM`$. At $`p^n\Vert N`$, if neither of $`a,b`$ has exponent $`n`$, the product has level dividing $`L/p`$. Its pairing vanishes by newness. The trace of $`f(hz)`$ to this level is zero since the cosets map bijectively to those for $`N\to N/p`$ by conjugation by $`D_h`$ with $`p\nmid h`$. If neither exponent is zero, use simultaneous reflection first. Thus a nonzero answer requires opposite endpoints at every level prime, so $`a,b`$ are coprime and $`ab=N`$.

Use the partial Atkin–Lehner involution at $`P=p^n\Vert N`$ to reverse those two endpoints as needed. Explicitly take $`W=\left(\begin{smallmatrix}P\alpha&\beta\\L\gamma&P\delta\end{smallmatrix}\right)`$ with determinant $`P`$. Then $`D_h W D_h^{-1}`$ is an Atkin–Lehner matrix at $`P`$ for $`f`$. For $`a\mid N`$ prime to $`p`$, $`D_a W D_{aP}^{-1}`$ and $`P^{-1}D_{aP}W D_a^{-1}`$ are in $`\Gamma_0(M)`$. Thus the two $`H`$-indices flip at $`p`$ up to signs, and the $`f`$-factor contributes its Atkin–Lehner eigenvalue. The product $`ab`$ does not change.

It remains to unfold $`J(h,N,1;u,v)`$. The level correction of (1) works by the same trace argument. In the Dirichlet series the coefficient of the cusp form indexed by $`l`$ is now at $`hl`$, and the divisor sum $`\sum_{d\mid hl}\chi(d)d^{2v}`$ equals that for $`l`$ since $`h\mid M`$. Thus the result is $`h^{-1-u-v}J_0`$, as required.

## What survives in rank two

Suppose $`r=2,s=0`$. Let $`c_0=\sqrt M L(1,\chi)/(2\pi)`$, $`q_z=e^{2\pi iz}`$ and $`G=H_1+(\log M)\theta`$. Its constant mode is $`c_0(\log y+\eta)`$ with $`\eta=2\log M-\log\pi-\gamma+2L'(1,\chi)/L(1,\chi)`$. The positive coefficient formula of the comparison note has the exact convolution form
```math
G^+(z)=c_0\eta-\sum_{p^j}(1-\chi(p)^j)\log p\,[\theta(p^j z)-c_0].
```
Here $`G^+`$ includes only the constant independent of $`y`$ and the positive modes. Comparing coefficients on prime powers proves the identity by multiplicativity of the theta coefficients and the additive product rule for the logarithmic ones.

Let $`b_{p^j}=(1-\chi(p)^j)\log p`$, and put
```math
T_X(z)=-\sum_{p^j\le X} b_{p^j}\theta(p^j z)
       +\left(\eta+\sum_{p^j\le X} b_{p^j}\right)\theta((\lfloor X\rfloor+1)z).
```
These finite holomorphic forms agree with $`G^+`$ through every mode $`\le X`$, including the constant. They converge to it locally uniformly in the upper half-plane by exponential decay. However **every finite pairing** of $`T_X(Nz)T_Y(z)`$ against $`f`$ is zero at a common level. The mixed terms with one $`G`$ also vanish. It follows that replacing $`G(Nz)G(z)`$ by
```math
(G(Nz)-T_X(Nz))(G(z)-T_Y(z))
```
preserves the original nonzero index-normalized pairing exactly, for all $`X,Y`$. Locally the residual factor converges to the Green integral
```math
c_0\log y-\int_y^\infty\frac{\theta(-x+it)-c_0}{y+t}\,dt
```
by the incomplete-gamma expansion. The levels grow, so local convergence gives no exchange of the limit and the global averages. This identifies the problem with a direct termwise use of finite theta dilations.

Another obstruction applies to ordinary ideal-class theta series of the same field. At each inert prime $`p`$, a theta series weighted by arbitrary functions of integral ideals has zero $`q_z^p`$ coefficient, since there is no norm-$`p`$ ideal. Linear combinations, coefficientwise limits and differentiations of such weights preserve the zero. Here the coefficient in $`G^+`$ is $`-2\log p`$. Adding only finitely many fixed dilation indices leaves the same obstruction at every other inert prime.

## A finite-dimensional monodromy test

Even the holomorphic part $`F=G^+`$ fails a necessary condition for being a matrix entry of an algebraic period variation on a finite cover of the modular curve. This is a statement about the variable function. It gives no such conclusion about any single special value.

To see this write $`G=F+R`$, where
```math
R(z)=c_0\log y-\int_{-\bar z}^{i\infty}
       \frac{\theta(w)-c_0}{w+z}\,dw.
```
By the Fricke formula $`G|_1W_M=iG-i(\log M)\theta`$, so
```math
\psi=F|_1 W_M-iF+i(\log M)\theta=iR-R|_1 W_M.
```
An explicit expression is
```math
\begin{aligned}
 \psi(z)={}&ic_0\log\frac{i+z}{2i}
    +\frac{c_0}{\sqrt M z}\log\frac{2Mz}{i+z}\\
 &-i\int_i^{i\infty}\frac{\theta(w)-c_0}{w+z}\,dw
 -\int_0^i\frac{i\theta(w)+c_0/(\sqrt M w)}{w+z}\,dw .
 \end{aligned}
```
For the second logarithm use $`\log(2M)+\log z-\log(i+z)`$ with arguments between zero and $`\pi`$ on the upper half-plane. Indeed, substituting $`\tau=-1/(Mw)`$ in the transformed integral and using $`\theta(-1/(Mw))=-i\sqrt M w\theta(w)`$ produces the last kernel integrated from $`-\bar z`$ to $`0`$. Split both paths at $`i`$. On the common initial segment the difference is the integral of
```math
\frac{ic_0+c_0/(\sqrt M w)}{w+z}.
```
Its elementary antiderivative, added to $`ic_0\log y-(c_0/(\sqrt M z))\log(y/(M|z|^2))`$, gives the two displayed logarithms.

The kernels decay exponentially at the outer endpoints by the Fourier expansion and Fricke relation for $`\theta`$. Thus $`z\psi(z)`$ extends holomorphically across every nonzero real point, while along $`z=iy\to0`$ it equals $`(c_0/\sqrt M)\log z+O(1)`$. Here $`c_0\ne0`$. The translates $`(z+j)\psi(z+j)`$, $`j\in\mathbb Z`$, are linearly independent by taking vertical limits at their distinct singularities.

A matrix entry of a finite-rank period variation, in a single-valued algebraic de Rham frame, has finite-dimensional span under continuation of Betti cycles. A finite cover only adds finitely many branches. Hence if such an entry gave $`F`$, the functions $`F(\gamma z)`$ for $`\gamma\in\Gamma_0(M)`$ would span a finite-dimensional space. This remains true on adjoining Fricke because $`W_M`$ normalizes the group and squares to the identity on points. The translates of
```math
z\psi(z)=M^{-1/2}F(-1/(Mz))-izF(z)+i(\log M)z\theta(z)
```
would then span a finite-dimensional space by periodicity of $`F`$ and $`\theta`$. This contradicts the singularity calculation.

For comparison, the variable primitive $`\int_{i\infty}^z f(w)(\log(-iw))^r\,dw`$ for $`r\ge1`$ also fails this test. After integer translations its derivatives are $`f(z)(\log(-i(z+j)))^r`$. Divide a linear relation by $`f`$ and take the vertical limit at each $`-j`$ separately. Again every coefficient is zero. Rank one already shows why a variable-function obstruction cannot rule out a period formula at an endpoint.

## Scope of the December period result

The orbit bound in lines 184–205 of the monodromy paper starts with a polynomial relation among period-matrix entries of a specified realization system and propagates it along the connected monodromy orbit. It neither supplies the relation nor identifies this Green pairing with the required regulator. I have no such identification. The arithmetic comparison in (4) of the companion note remains open.

Local sources are [`comparison.md`](comparison.md) and [Monodromy / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex).

## A single geometric determinant with the required normalization

Here is a realization of the arithmetic period. It uses the real and finite height decomposition of the heights note. It does not assume the period-orbit theorem. We take $`r>0`$ and a full free basis $`P_1,\ldots,P_r`$ of $`E(\mathbb Q)`$ modulo torsion. Write $`B_{ij}=B(P_i,P_j)`$ for the Néron–Tate matrix in the full canonical $`x`$-height convention. Let $`U=E\setminus\{O,P_1,\ldots,P_r\}`$, and take $`\omega`$ minimal and $`\alpha_i`$ rational with residues $`1,-1`$ at $`P_i,O`$ and no other poles. Choose $`X`$ as in the heights note, and let $`b_j`$ run in $`U`$ from $`X`$ to $`X+P_j`$. Set $`\beta_j=(b_j+\bar b_j)/2`$.

Take an integral loop $`\delta_0`$ in $`U`$ at $`X`$ lifting the primitive positively oriented invariant homology generator of $`E`$, and put $`\delta=(\delta_0+\bar\delta_0)/2`$. Then
```math
P=\int_\delta\omega=\frac{\Omega_E}{c_\infty},\qquad
 c_\infty=\#\pi_0 E(\mathbb R).
```
The differential $`\alpha_i-P^{-1}(\int_\delta\alpha_i)\omega`$ has purely imaginary periods. Indeed its real coefficient forces purely imaginary integrals on anti-invariant cycles. The small loops are anti-invariant, and $`\delta`$ spans the invariant line. The height formula therefore yields
```math
B_{ij}=\int_{\beta_j}\alpha_i
   -\frac{\int_\delta \alpha_i}{P}\int_{\beta_j}\omega+F_{ij}
```
where $`F_{ij}`$ is minus the sum of the finite local pairings for divisors $`(P_i)-(O)`$ and $`(X+P_j)-(X)`$. It is a finite rational combination of logarithms of primes.

Take the Schur complement of the **single** period $`P`$. Then
```math
\boxed{
 \det\begin{pmatrix}
 P & (\int_{\beta_j}\omega)_j\\
 (\int_\delta\alpha_i)_i &
 (\int_{\beta_j}\alpha_i+F_{ij})_{ij}
 \end{pmatrix}
 =\frac{\Omega_E}{c_\infty}\operatorname{Reg}_E.} \tag{5}
```
No powers of inverse periods remain. In particular the strong formula asks for $`C_E`$ itself to equal (5) times $`c_\infty \#\text{Ш}(E/\mathbb Q)\prod c_p/\#E(\mathbb Q)_{\rm tors}^2`$.

**Relative cohomology.** Write $`F_{ij}=D^{-1}\log q_{ij}`$, with one positive integer $`D`$ and $`q_{ij}\in\mathbb Q_{>0}`$. Take the direct sum of the relative first cohomology of $`U`$ marked at $`X,X+P_j`$ for all $`j`$ and one copy of $`H^1(\mathbb G_m,\{1,q_{ij}\})`$ for each nontrivial correction. Extend row $`\alpha_i`$ by $`D^{-1}dt/t`$ on the copies for that row, and column $`\beta_j`$ by paths $`1\to q_{ij}`$ on the copies for that column. All other extensions by zero are understood. The matrix in (5) is the resulting period pairing. Its determinant is one rational Betti–de Rham period in the $`(r+1)`$-st exterior power of this direct sum, a system allowed by the December period theorem.

This realization can be pulled back to $`X_0(N)`$ by a modular parametrization. Avoid the finite branch locus when choosing the endpoints and the paths. The average of all the lifts of a relative chain, with multiplicities divided by the map degree, gives the same integrals of the pulled-back differentials. The first row then uses $`2\pi i c_\varphi f(z)\,dz`$. The other rows use algebraic differentials of the third kind with residues on the fibers of the rational points and the origin. These fibers supply rational-point classes absent from a construction using only trace-zero CM divisors.

**Geometric integral.** Let $`J`$ be the generalized Jacobian of $`E`$ for the reduced modulus $`O+\sum_i(P_i)`$. Use its Abel map $`A:U\to J`$ based at $`X`$. Then
```math
1\longrightarrow\mathbb G_m^r\xrightarrow{\iota}J
     \xrightarrow{\pi}E\longrightarrow0,\qquad
 \pi A(Z)=Z-X.
```
The invariant differentials $`\omega^J,\alpha_i^J`$ pull back to $`\omega,\alpha_i`$. On the torus they restrict to zero and $`dt_i/t_i`$, respectively. These are the usual Picard-with-trivializations description and duality by residues for a generalized Jacobian. More explicitly the rigidifications at the punctures modulo the diagonal scalar give the $`r`$ ratios to the rigidification at the origin. Their logarithmic differentials pair by the residues there. Choose the orientation of the ratios accordingly.

Real paths in $`J(\mathbb R)^0`$ from the identity are
```math
\begin{aligned}
 \gamma_0(t)&=A(\delta_0(t))+\overline{A(\delta_0(t))},\\
 \gamma_j(t)&=[D]\big(A(b_j(t))+\overline{A(b_j(t))}\big)
              +\iota(q_{1j}^{2t},\ldots,q_{rj}^{2t}),\qquad 0\le t\le1.
 \end{aligned}
```
The first is a loop, and each other endpoint is rational and projects to $`[2D]P_j`$. By additivity, integration of the invariant forms over these paths gives the matrix of (5) with its first column multiplied by $`2`$ and the rest by $`2D`$. If $`\Sigma:J^{r+1}\to J`$ is addition and $`\Xi=\omega^J\wedge\alpha_1^J\wedge\cdots\wedge\alpha_r^J`$, multilinearity and Fubini give
```math
\int_{\gamma_0\times\cdots\times\gamma_r}\Sigma^*\Xi
      =2(2D)^r\frac{\Omega_E}{c_\infty}\operatorname{Reg}_E .
```
This is a real logarithm covolume with a specified period loop. The relative-curve construction above certifies its period status without requiring any algebraicity of the chosen real parametrizations.

## Relation to the semiabelian Tamagawa reformulation

This is the classical construction associated with Bloch's reformulation of BSD. It also identifies exactly which volume is missing from a proposed evaluation by algebraic correspondences.

At each place $`v`$, let $`\ell_v:J(\mathbb Q_v)\to\mathbb R^r`$ be the continuous homomorphism extending componentwise $`\log|t|_v`$ on the torus. For existence choose a section $`s`$ on the compact base $`E(\mathbb Q_v)`$, measurable and bounded in local trivializations by a finite partition. Average the logarithms of the torus components of $`g+s(x)-s(\pi g+x)`$ over probability Haar measure in $`x`$. Translation invariance gives an additive locally bounded map, hence a continuous homomorphism. Uniqueness holds since a difference factors through the compact base. It vanishes on integral points at every prime of good integral models.

In the chosen orientation,
```math
\ell_{i,v}(A(X+P_j))
   =-\langle (P_i)-(O),(X+P_j)-(X)\rangle_v .
```
Indeed the $`i`$-th pushout of the Abel section is a rational section of a multiplicative torsor with divisor $`(P_i)-(O)`$ by the residue calculation. Its negative logarithm is a local Néron function up to a constant. To check this, the difference between the section at $`x+y`$ and the sum of the sections at $`x,y`$ after translating the base by $`X`$ is a rational torus coordinate. Its divisor is the pullback under addition minus the two projection pullbacks. Functoriality and the principal-divisor law for Néron functions thus give the same addition rule up to a constant. Subtracting the two functions and the constant gives a continuous additive function on the compact base, hence zero. Logarithmic singularities cancel in this subtraction by a local trivialization.

Use finite local measures $`L_p(E,1)|\omega|_p`$ on the elliptic quotient and $`(1-1/p)^{-1}|dt/t|_p`$ on each torus factor. At infinity use the unscaled measures. Haar measures on the extension are their product in quotient integration. Denote the resulting adelic measure by $`\mu`$, with counting measure on the rational subgroup. Then
```math
\boxed{\mu(J(\mathbb Q)\backslash J(\mathbb A_{\mathbb Q}))
   =\frac{\Omega_E\operatorname{Reg}_E\prod_p c_p}
           {\# E(\mathbb Q)_{\mathrm{tors}}}.} \tag{6}
```
Here $`\mu`$ has not been divided by the unknown leading coefficient.

For the computation first divide by the rational torus. Hilbert 90 gives surjectivity onto points of the elliptic quotient at all places and over $`\mathbb Q`$. At almost all primes integral surjectivity follows from the split torus model and triviality of line bundles over $`\mathbb Z_p`$. The sum $`\ell=\sum_v\ell_v`$ descends by the product formula. On each torus factor the idele class group is $`\mathbb R_{>0}\times\widehat{\mathbb Z}^{\,\times}`$ by choosing a positive real coordinate and finite units. The measure is Lebesgue measure in the log coordinate times probability Haar on the units. Hence the pushforward by $`\ell`$ after dividing by the rational torus is Lebesgue measure times the elliptic adelic volume $`\Omega_E\prod c_p`$. Indeed local elliptic volume at $`p`$ is $`c_p`$ in this normalization, by reduction and the formal group. The fibers over compact sets in the log coordinates are compact by the compact base and these torus descriptions.

The image of $`J(\mathbb Q)`$ in log coordinates is $`B\mathbb Z^r`$ by the local pairing formula and the product formula, since $`A(X+P_j)`$ lifts $`P_j`$. Its kernel modulo the rational torus is exactly the torsion of $`E(\mathbb Q)`$. A fundamental parallelotope and then division by this finite kernel give (6). The quotient is compact and the rational subgroup discrete by the same calculation and the discreteness of the rational torus in the ideles.

Finally $`\text{Ш}(J)\cong\text{Ш}(E)`$ by the exact cohomology sequence, Hilbert 90, and injectivity of Brauer localization over $`\mathbb Q`$. Strong BSD is equivalent to the assertion that the measure in (6) **divided by $`C_E`$** has total mass $`\#E(\mathbb Q)_{\rm tors}/\#\text{Ш}(J)`$. Compactness and the computation of the unscaled volume supply no proof of this normalization.

The companion derivations used here are [`heights.md`](heights.md) and [`comparison.md`](comparison.md).

## A dyadic tower with compatible Kummer classes

This section modifies the modular units of [`units.md`](units.md). The auxiliary multiplier is 3. The tower prime is 2, and the Kummer prime $`\ell`$ is any prime at least 5. Write $`Fz=-1/(Nz)`$, also using $`F`$ for the normalized Fricke slash on forms. For $`x`$ a multiple of $`N`$, put
```math
\Gamma(x)=\{\gamma\in{\rm SL}_2(\mathbb Z): x\mid c,\ x/N\mid b\},
 \qquad D_x=\frac{\Delta(xz)}{\Delta(xz)|_{12}F}.
```
Here $`b,c`$ are the upper-right and lower-left entries. This group is conjugate to $`\Gamma_0(x^2/N)`$ by $`z=(x/N)\tau`$, in which coordinates
```math
D_x=(x/\sqrt N)^{12}\Delta((x^2/N)\tau)/\Delta(\tau).
```
It is a rational modular unit inverted by $`F`$. The original $`V_k=D_k^2/D_{2k}`$ pulls back from $`\Gamma(2k)`$.

Let $`n=2^i,\ i\ge1,\ k=Nn`$. Write $`Y_i`$ for the open modular curve with group $`\Gamma(3k)`$, thus $`Y_0(9Nn^2)`$ in standard level notation. The maps from $`i+1`$ to $`i`$ use the same $`z`$, or $`\tau\mapsto2\tau`$. They have degree four. The two independent quadratic steps impose the extra factor 2 in the divisibilities on $`b,c`$ separately. Indeed the two parities of $`b/(3n),c/(3k)`$ are homomorphisms since the diagonal entries are odd. Both can be prescribed by the two elementary unipotents. The base level is divisible by 4 and 9, so there are no elliptic stabilizers on the open curve modulo the center. The two intermediate covers are defined over $`\mathbb Q`$ by the usual degeneracy maps, and $`F`$ interchanges them.

For $`x=k,3k`$ one has
```math
{\rm Nm}_{i+1/i}D_{2x}=(D_x^3/D_{x/2})^2.                       \tag{7}
```
For the numerator $`\Delta(2xz)`$ the upper unipotent of entry $`3n`$ fixes the form. Under the lower unipotent of entry $`3k`$, its weight-twelve transform is $`2^{-12}\Delta((xz+1)/2)`$. In fact $`b'=3k/x`$ is odd and
```math
\begin{pmatrix}2&0\\ b'&1\end{pmatrix}
 =\begin{pmatrix}2&-1\\ b'&(1-b')/2\end{pmatrix}
  \begin{pmatrix}1&1\\0&2\end{pmatrix}.
```
Each transform occurs twice. The product identity
$`\Delta(w)\Delta(w+1/2)=-\Delta(2w)^3/\Delta(4w)`$
follows from the Fourier product. Apply it at $`w=xz/2`$, then use $`F`$ for the denominator. The constants cancel, giving (7). The same argument with auxiliary multiplier 1 proves the recurrence on $`\Gamma(k)`$ itself.

Define units
```math
H_x=D_x^2/D_{x/2},\qquad J_x=D_x/D_{x/2},\qquad
 W_i=\frac{H_k^3}{H_{3k}}\left(\frac{J_{3k}}{J_k^3}\right)^n .
```
Under one step the norms of $`H_{2x},J_{2x}`$ are $`H_x^4,J_x^2`$ respectively. Thus
```math
{\rm Nm}_{i+1/i}W_{i+1}=W_i^4 .               \tag{8}
```
The two components $`H_k^3/H_{3k}`$ and $`(J_k^3/J_{3k})^n`$ separately satisfy (8). In each the auxiliary dilation cancels the growing linear term in the imaginary-axis logarithm. The first component carries the desired Mellin weight. The second provides ramification.

### Closed period approximation on the compatible tower

In the parameter $`z=3n\tau`$ the order of $`D_x`$ at infinity is $`3n(x-N/x)`$. Consequently $`W_i`$ has order $`-8n`$ at infinity and $`8n`$ at zero. For every $`d=\ell^h`$ the normalization of $`T^d=W_i`$ has degree $`d`$ and is totally ramified at both cusps. This holds geometrically, by the coprimality of $`8n`$ and $`d`$. Use the positive lift on the imaginary axis. In the closed-cycle prescription of [`units.md`](units.md) take
```math
m=\lceil\sqrt k\rceil,\qquad
 d=\text{the first power of }\ell\text{ greater than }24k^2m .
```
Replace $`2k\tau`$ by $`3n\tau`$, and replace $`d/12`$ by $`d/24`$ in the polynomial there. Write $`\mathcal I_i`$ for the resulting integral.

For the cusp estimate, use the notation $`e_h,w`$ of that note. The two dilates defining $`D_x`$ have indices $`3nx,3nN/x`$, so $`|{\rm ord}\,D_x|\le 2xw e_{3n}`$ for $`x=k,3k,k/2,3k/2`$. Now
```math
W_i=(D_k^3/D_{3k})^{2-n}(D_{k/2}^3/D_{3k/2})^{n-1}
```
gives $`|{\rm ord}\,W_i|\le18knw e_{3n}`$. Since $`18knm/d<1/N`$, each differential is holomorphic by the same order argument. The deck average integrates to zero since $`L(E,1)=0`$.

The analogue of the asymptotic in that note is
```math
\mathcal I_i-C_E\ \sim\
 \frac{12\pi(n-1)}{(r-1)!}\sqrt{\frac K2}
       \big(\log\sqrt{k/2}\big)^{r-1} e^{-4\pi K},
 \qquad K=\sqrt{k/(2N)}.                                         \tag{9}
```
Here are the changes in the estimates. Put $`t=\log(\sqrt N y)`$, $`b=\log W_i(iy)/24`$, and $`G_0(u)=\log\Delta(iu)+2\pi u`$. The Fourier product gives $`|G_0(u)|\ll1/u`$ and $`G_0(u)=-24e^{-2\pi u}+O_N(e^{-4\pi u})`$ for $`u\ge1/(2N)`$. The identity
```math
\log D_x(iy)=12t-2\pi x(y-1/(Ny))+G_0(xy)-G_0(x/(Ny))
```
shows cancellation of the linear terms. On $`1/\sqrt N\le y\le k`$ it gives
```math
b-t=3(n-1)e^{-2\pi K^2/y}
      +O_N\big(n(e^{-4\pi K^2/y}+e^{-\pi ky})\big).
```
In particular $`|b|\ll_N k`$, so the Taylor error is $`O_r(d^r(C_N k/d)^{m+1})`$. For $`y>k`$, $`|b|\ll_N 1+\log y+y`$, and the polynomial bound in the units note still gives an exponentially small integrated tail. Both $`b,t`$ are odd under $`y\mapsto1/(Ny)`$. In the reflected integral the linear term in $`b-t`$ gives (9) by the Gaussian integral there, centered at $`K`$. All remaining exponentials have decay at least $`e^{-4\pi\sqrt2 K}`$ or $`e^{-\pi k/\sqrt N}`$ up to polynomial factors in $`k`$. Thus (9) is a real limit of absolute holomorphic periods on this particular family.

### Integral transition on the Kummer torsors

For a unit $`u`$, let $`\mathcal T_h(u)`$ be the étale torsor of $`\ell^h`$-th roots. Set $`d=\ell^h`$. Over the four geometric sheets above a base point take a root $`T_j`$ of $`W_{i+1}`$ on each sheet. If $`4a+db=1`$, the rule
```math
(T_1,T_2,T_3,T_4)\longmapsto
             W_i^b\left(\prod_j T_j\right)^a                       \tag{10}
```
lands in $`\mathcal T_h(W_i)`$ by (8). The answer is independent of the Bézout coefficients. Equivalently it is the unique $`d`$-th root of $`W_i`$ whose fourth power is $`\prod_jT_j`$. The rule commutes with Galois, permutation of sheets, raising to the $`\ell`$-th power, and composition of levels, with 4 replaced by the total degree. It is surjective on geometric fibers. It uses the product over all sheets, so this construction does not assert a map from one individual root cover to the previous one.

For clarity, take the completed group ring $`\Lambda=\mathbb Z_\ell[[\mathbb Z_\ell(1)]]`$, with the Galois action on its group of translations. Use the inverse limit of the free $`\mathbb Z/\ell^h`$-modules on $`\mathcal T_h(u)`$, with transition by pushforward of basis elements. Its geometric fiber is a rank-one $`\Lambda`$-module. A choice of compatible roots trivializes it and changes of choice act by translations. Linearizing (10) gives a surjection from the completed tensor product over $`\mathbb Z_\ell`$ on the four sheets to the base module. These maps descend as maps of inverse systems of étale sheaves. In compatible root coordinates the group map is
```math
\mathbb Z_\ell(1)^4\longrightarrow\mathbb Z_\ell(1),
              \qquad (x_j)\longmapsto\tfrac14\sum_j x_j .
```
The associated graded map for the total augmentation filtration in degree $`s`$ is its $`s`$-th symmetric power, by the power series description of the completed group rings. At degree one the corresponding identity on Kummer classes is
$`{\rm cor}\,\kappa(W_{i+1})=4\kappa(W_i)`$.
These are integral comparisons in the auxiliary coefficient prime. They do not identify a limit of complex integrals with an $`\ell`$-adic regulator.

### Opposite quadratic intermediates and a primitive arithmetic residue

There is a splitting of the specific $`W_i`$ used in (9). Put
```math
A_x=\frac{\Delta(xz)^3}{\Delta(3xz)\Delta(z)\Delta(Nz)},\qquad
 X_i=2^{24(i-n)}A_k^{2-n} A_{k/2}^{n-1},\qquad
 P_i=(2^{24}A_k/A_{k/2})^n.
```
The denominator $`\Delta(z)\Delta(Nz)`$ is Fricke invariant in weight 24. Thus
```math
W_i=X_i/(F X_i),\qquad (J_k^3/J_{3k})^n=P_i/(F P_i).
```
The computation of (7) with constants retained gives
$`{\rm Nm}\,A_{2k}=2^{-48}A_k^6/A_{k/2}^2`$.
Substitution gives $`{\rm Nm}\,X_{i+1}=X_i^4`$ and $`{\rm Nm}\,P_{i+1}=P_i^4`$. The $`X,P`$ at the upper level descend to the quadratic intermediate which changes the condition on $`c`$ alone. Their Fricke transforms descend to the other one.

For $`U,V`$ each chosen from $`X,P`$, this gives
```math
{\rm cor}\big(\kappa(U_{i+1})\cup\kappa(FV_{i+1})\big)
        =4\,\kappa(U_i)\cup\kappa(FV_i)
       \quad\text{in }H^2_{\rm et}(Y_i,\mathbb Z_\ell(2)).         \tag{11}
```
In fact the full cover is the fiber product of the quadratic intermediates. By base change and the projection formula the left side is the product of the two separate quadratic transfers. Each is twice its lower Kummer class, by the fourth-power norm and invertibility of 2. The same proof applies to the symbols in Milnor $`K_2`$ of the function fields after inverting 2.

For $`U=V=P`$, the boundary at infinity can be computed before projecting to the elliptic curve. Write $`B_x=2^{12}\Delta(xz)/\Delta(xz/2)`$. Then $`P_i=(B_k^3/B_{3k})^n`$ and $`FB_x=\Delta(Nz/x)/\Delta(2Nz/x)`$. Thus $`P_i`$ has order zero and leading coefficient $`2^{24n}`$. Its Fricke transform has order $`-8n`$ and leading coefficient 1. In the tame-symbol convention $`\partial\{u,t\}=\bar u`$ for a unit and uniformizer,
```math
\partial_\infty\{P_i,FP_i\}=2^{-192n^2}.
```
The corresponding étale boundary is its Kummer class in $`H^1(\mathbb Q,\mathbb Z_\ell(1))`$. Applying $`v_2`$ gives an $`\ell`$-adic unit for every $`\ell\ge5`$. In particular this compatible system is primitive at each finite level. The boundary detects a cuspidal contribution and by itself says nothing about the cuspidal newform projection.

### The real regulator and its Eisenstein deformation

The scalar against a holomorphic cusp form in the ordinary real $`K_2`$ regulator of the pairs in (11) can be calculated. It vanishes for $`r>0`$. There is also an analytic deformation of this calculation in which the coefficient $`C_E`$ reappears. Define
```math
\mathcal E(z,s)=\tfrac12\sum_{(c,d)=1}\frac{y^s}{|cz+d|^{2s}},
 \quad E_2^*(z)=1-24\sum_{j\ge1}\sigma_1(j)e^{2\pi ijz}-\frac3{\pi y},
 \quad \Theta(z)=\log|\Delta(z)|+6\log y .
```
Use the same averaging convention as at the start of this note. With $`\Psi(N)=[{\rm SL}_2(\mathbb Z):\Gamma_0(N)]`$ the base identity is
```math
\begin{aligned}
 I(s)&=\frac1{\Psi(N)}
 \int_{\Gamma_0(N)\backslash\mathbb H}
          \mathcal E(Nz,s) E_2^*(z)\overline{f(z)}\,dx\,dy\\
 &=-\frac{24N^s\Gamma(s+1)}{(4\pi)^{s+1}\Psi(N)\zeta(2s)}
                   L(E,s+1)L(E,s).                               \tag{12}
 \end{aligned}
```
Indeed restrict the primitive sum to $`N\mid c`$, giving $`\mathcal E_\infty^N`$. Put $`\zeta^{(N)}(s)=\zeta(s)\prod_{p\mid N}(1-p^{-s})`$. Removing the common divisor away from $`N`$ and imposing $`(d,N)=1`$ gives
```math
\mathcal E_\infty^N(z,s)=
 \frac{\zeta(2s)}{\zeta^{(N)}(2s)}N^{-s}
  \sum_{h\mid N}\mu(h) h^{-s}\mathcal E((N/h)z,s).
```
The terms with $`h>1`$ vanish against $`E_2^*\bar f`$ by newness. Unfold the left side first for large real part of $`s`$. The constant and $`y^{-1}`$ terms of $`E_2^*`$ drop out. The remaining series is
```math
\sum_{j\ge1}\frac{a_j(f)\sigma_1(j)}{j^{s+1}}
   =\frac{L(E,s+1)L(E,s)}{\zeta^{(N)}(2s)}
```
by the good and bad Hecke recurrences. Integrating $`y^s e^{-4\pi j y}`$ gives (12), extended by continuation.

The descent at the start of this note applies with level-one factors $`\mathcal E,E_2^*`$ of weights 0 and 2. For completeness their translation averages are
```math
\begin{aligned}
 U_p\mathcal E(z,s)&=(p^{-s}+p^{s-1})\mathcal E(z,s)
                            -p^{-1}\mathcal E(pz,s),\\
 U_p E_2^*(z)&=(1+p)E_2^*(z)-pE_2^*(pz).
 \end{aligned}
```
The first follows from the unrestricted lattice sum, separating rows with $`p\mid c`$, and the second from $`\sigma_1`$ and the constant term. Both are invariant under the weight-appropriate slash by $`z\mapsto-1/z`$. After dilation normalization their reflected recurrences have the same back coefficient $`-1/p`$ used in the descent, with no variable change under reflection. At minimal widths the only nonzero possibilities have the two level-one indices at opposite endpoints at each $`p\mid N`$, and partial Atkin–Lehner operators bring them to $`N,1`$. Thus all the index-normalized integrals for arbitrary positive rational dilates of these three factors are $`I(s)`$ times functions regular at 1. One first clears denominators by common dilation.

The Kronecker limit formula in this normalization reads
```math
\mathcal E(z,s)=\frac{3}{\pi(s-1)}
          +\text{constant}-\frac1{2\pi}\Theta(z)+O(s-1),
 \qquad \partial_z\Theta=\pi i E_2^* .
```
The expansion can be integrated on common fundamental domains against the cuspidal factor, by polynomial growth of the Eisenstein coefficients at the cusps and exponential cusp decay of $`f`$. Vanishing of the pole coefficient gives orthogonality of $`E_2^*`$ dilates to the cusp factor. Since $`r>0`$, (12) then gives zero for the constant coefficient too. For modular units $`u,v`$ that are constants times products of rational dilates of $`\Delta`$ with total weight zero, $`\log|u|`$ is a sum of dilates of $`\Theta`$ and a constant. The $`(1,0)`$-part of $`d\arg v`$ is $`\partial\log|v|/i`$. It follows that
```math
\int \big(\log|u|\,d\arg v-\log|v|\,d\arg u\big)
                 \wedge\overline{f(hz)\,dz}=0                     \tag{13}
```
at any common level. This is the real regulator test on the open curve, including the pairs in (11). Cusp singularities of the logarithms are integrable against the cusp form.

In contrast, the degree-$`r`$ coefficient of $`I(1+s)`$ is
```math
-\frac{24 N L(E,2)}{(4\pi)^2\Psi(N)\zeta(2)}
                       C_E .
```
An arithmetic interpretation of this higher coefficient would need more than the finite ordinary regulator in (13). Neither the primitive étale boundary nor the transition (10) supplies that interpretation.

### Conditional test of the étale elliptic projection

For the unperturbed pairs in (11) one can also test the rational étale projection. This argument needs additional inputs. It is recorded separately because the parity of the character in this test matters. The local source is
[The / build/sections/04-siegel.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections/04-siegel.tex),
especially lines 143–193, 228–277, 462–570 and 572–688. The source treats coefficient prime 2 and states its final period formula for even characters. I use its norm and unfolding arguments, and explicitly require the following additional inputs at $`\ell\ge5,\ \ell\nmid N`$.

* Use the full-level inverse-Weil-root reciprocity formula for smoothed Siegel classes as in (K1)–(K2) at coefficient prime $`\ell`$, with $`\ell`$ dividing the square level. Only the proportionality to the product on each determinant component with a common scalar is needed.
* In both parities assume that for every sufficiently highly ramified character $`\nu`$ of the $`\ell`$-power cyclotomic tower the classes in $`H^1(\mathbb Q,V_\ell E\otimes\nu)`$ unramified outside the fixed support and with zero local dual exponential at $`\ell`$ vanish. The usual route to this input is cyclotomic nonvanishing and the rank-zero Selmer theorem for twists. At other finite places the rational local cohomology is zero, by the local Euler characteristic, duality and finiteness of local torsion after finite extension.

These are the particular external reciprocity and generic Selmer inputs for the deduction below. Their full scope has not been independently checked here.

Assume $`(N,6)=1`$, $`r>0`$, and these two inputs. Then the edge image of each class in (11) projected to
```math
H^1(\mathbb Q,V_\ell E(1))
```
is zero. Here one uses the pullback of $`f(z)\,dz`$ at the specified $`z`$, equivalently the projection from the modular curve to an elliptic isogeny quotient killing cusp differences as in the source. The Hochschild–Serre edge is available because geometric degree two of the open curve vanishes. A constant cupped with a rational modular unit has zero projection, since the latter's geometric Kummer class maps into $`H^0(\mathbb Q,V_\ell E)=0`$.

**Reduction to two axes.** Modulo constants put $`Q_x=\Delta(xz)/\Delta(Nz)`$ and $`D=\Delta(Nz)/\Delta(z)`$. Then
```math
A_x=Q_x^3Q_{3x}^{-1}D,\qquad
 FQ_x\sim\Delta(z/(x/N))/\Delta(z),\qquad FD\sim D^{-1},
```
where $`\sim`$ means equality up to a constant. In particular terms with two horizontal units containing $`D`$ reduce by Fricke to a horizontal and a vertical unit, since the elliptic projection is a Fricke eigenprojection. The term $`D\cup D`$ is zero rationally. It suffices to take
```math
\Delta(hz)/\Delta(z),\qquad \Delta(z/v)/\Delta(z),
        \qquad h\mid3k,\quad v\mid3n .
```
By the Tate product, the first is the product of the twelfth powers of the Siegel units at all nonzero multiples of $`1/h`$, up to a constant. Indeed multiplication of the factors $`1-\zeta_h^j q^m`$ over $`1\le j<h`$ gives $`(1-q^{hm})/(1-q^m)`$, and the initial factors give $`h^{12}q^{h-1}`$. Inversion gives the corresponding vertical statement at $`z/v`$. Split the products by exact order, denoting a pair of resulting orders again by $`h,v`$.

If $`N\nmid h`$, these two primitive products together have zero elliptic projection by newness. In detail take $`p\mid N`$ with $`v_p(h)<v_p(N)`$. The products are invariant modulo constants under $`h\mid c,\ v\mid b`$. They can be paired with the relative pullback at the intersection with $`\Gamma_0(N)`$. Relax the condition on $`c`$ from $`N\mid c`$ to $`N/p\mid c`$ there. The trace of the elliptic pullback is zero, since these cosets give the full trace at $`N\to N/p`$ by the Chinese remainder theorem and $`p\nmid v`$. This trace identity for the relative map follows by integrating the differential on paths and then using Betti–étale comparison. This is the step for which coprimality with 6 was imposed.

For $`N\mid h`$, the primitive pair is proportional after projection to the full trace of a Siegel pair at independent generators $`P,Q`$ of orders $`v,h`$ respectively, marked at $`(h/N)Q`$. To see this pull back to the space of ordered tuples with these orders and independence, using $`P=z/v,\ Q=1/h`$ on the chosen complex component. The rational trace includes every Weil determinant component. All choices of generators in the primitive products have the same push because multiplication by a unit permutes the tuples and changes the mark only by a diamond operator. The marked projection of the normalized newform has trivial diamond character. The covering degrees are nonzero rational factors. One may use the smoothed units with smoothing integers congruent to 1 modulo both orders, since at this initial level smoothing just raises each to a nonzero fixed power modulo roots of unity.

If a prime $`p\nmid N`$ occurs in only one order, reduce its exponent to one by ordinary distribution, keeping the mark fixed up to diamond. The sum over primitive $`p`$-division lifts is the sum over all lifts minus the unique lift of order prime to $`p`$. These have equal push by distribution and reindexing the generator. When the lower order is 1, the product over nonzero $`p`$-torsion is constant, by the same Tate product over all lines, and gives zero after projection. At a prime dividing both orders one can fill the smaller exponent to the larger one by ordinary distribution, since every lift is still independent at $`p`$. The remaining shape is horizontal order $`bM`$, vertical order $`M`$, with $`b=N`$, $`(b,M)=1`$, $`M`$ supported on 2 and 3. Indeed $`N\mid h\mid3Nn`$ and $`(N,6)=1`$. Choose the smoothing integers initially congruent to 1 modulo all these prime powers and prime to $`6\ell`$.

**Cyclotomic test.** Adjoin the fresh prime $`\ell`$ to both orders and trace, retaining the $`\ell`$-Weil determinant as the cyclotomic coordinate. At level $`\ell^j`$ write the resulting raw projected classes as
$`w_j\in H^1(\mathbb Q(\mu_{\ell^j}),T(1))`$, for a fixed isogenous Tate lattice $`T`$. Any fixed denominator of the starting projection can be cleared once. The classes are norm coherent for $`j\ge1`$, since independence of further lifts is automatic. Tracing the first level back to $`\mathbb Q`$ gives the original smoothed class times
```math
1-a_\ell(f)+\ell .
```
Indeed the two unrestricted division sets give the original cup, the subtracted lines give the Hecke operator at $`\ell`$, and the zero pair is added back $`\ell`$ times. This is the fresh-prime argument of the source without the inverse twist or a retained determinant coordinate. The multiplier is $`\#E(\mathbb F_\ell)>0`$.

Form the inverse cyclotomic twist $`z_j`$ of the coherent sequence, with values in $`T`$. At precision $`\ell^m`$ use a higher level containing $`\mu_{\ell^m}`$, multiply by the inverse of the chosen compatible primitive root basis, and corestrict. This is exactly the determinant moment (K1) up to a fixed choice of basis. After a finite character evaluation the missing prime powers of $`N`$ in the first row can be filled by the bad-prime calculation of the source. The factors
```math
1-a_p(f)\nu(p)/p,\qquad p\mid N ,
```
are nonzero. This filling uses the mark $`Q`$ alone, so the marked line at each bad prime is precisely the line excluded in that calculation. It uses no parity constraint.

At square level the mark has $`\xi=I`$. The reciprocity input and the positive-determinant unfolding in the source give a multiple of
$`L^{(M')}(f,\nu,1)\mathcal J_f(0,0)`$
where $`M'`$ is the square order. For negative determinants flipping the first row preserves this mark and contributes $`-\nu(-1)`$ times the same expression. A choice of inverse orientation for the Weil determinant only changes an overall sign for odd characters. In either part separately
```math
\mathcal J_f(0,0)
                  =\pi\,\overline{\int_0^{i\infty}f(z)\,dz}
                  =0 .
```
The last equality uses $`L(E,1)=0`$. This is why the odd-character calculation does not require a normalization of the imaginary period in this special case. Applying the source's even-character conclusion alone would miss the branch needed to recover the raw cup. By the second input all highly ramified character components of $`z_j`$ vanish rationally.

**Returning to the raw cup.** For an integral norm-coherent sequence this last assertion forces rational vanishing of every component. To verify it choose $`b_0`$ so all remaining characters factor through $`\mathbb Q(\mu_{\ell^{b_0}})`$. For $`j\ge b_0`$ the classes $`z_j`$ are invariant rationally over that field. The groups $`E'[\ell^\infty](\mathbb Q(\mu_{\ell^\infty}))`$ for the chosen isogenous curve $`E'`$ are finite. Indeed a positive corank would give a nonzero cyclotomic-kernel fixed subspace of $`V_\ell E'`$, which by irreducibility would make its Galois action abelian, contradicting the scalar commutant and dimension two. The scalar commutant and semisimplicity over $`\mathbb Q`$ follow by Faltings. Thus torsion in the degree-one cohomology at all these levels has bounded exponent. After a common multiplication the classes are invariant integrally and descend integrally by inflation–restriction, since the Tate lattice has no fixed vectors over a number field. Corestriction makes the class at $`b_0`$ divisible by every power of $`\ell`$, hence zero in the finitely generated cohomology with fixed ramification support. Restriction followed by rational comparison now kills all higher classes as well.

Undo the inverse-root twist at finite precision. The same uniform torsion bound on the twisted sequence $`z_j`$ implies rational vanishing of the $`w_j`$. The first trace multiplier is nonzero, which gives the asserted conditional vanishing. This argument concerns only the original dilation units and the indicated elliptic projection. It does not apply to units carrying additional character weights.
