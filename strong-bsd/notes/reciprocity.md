# Translation averages and Hecke correspondences

> [Check of the symbol identities](symbols-audit.md). An integral congruence does not control the real logarithm of a lift. The transfer result requires a fixed polynomial as the prime varies.

This is a calculation on the arithmetic side of [`mixed-tests.md`](mixed-tests.md). For every squarefree modulus there is an exact integral lift of the finite regulator by rational functions of degree at most two on $`E`$. Its real logarithmic average gives the real regulator with the point counts, exactly at each modulus. The Hecke correspondence gives a second construction of the entries, up to a degree factor and ratios of translates.

The main arithmetic identity is (17) in §6. One fixed tensor over $`\mathbb Q(E)`$ has real logarithmic integral $`(-b)^r\operatorname{Reg}_E`$ and simultaneous finite translation norms equal to the arithmetic tensors at every squarefree modulus under consideration. Sections 7–10 show that for fixed tensors a positive upper proportion of prime comparisons determines the complex Haar integral, and also the real integral when the supports are real. Equations (14)–(16) in §5 compare the real leading term with the arithmetic expression. The missing step is to evaluate this comparison or construct an appropriate fixed representative for the moving analytic data. These calculations do not assume the strong BSD formula.

## 1. One translation variable

Use the convention of [`rational.md`](rational.md). Write $`B_{ij}=B(P_i,P_j)`$ for the height matrix of a free basis and $`\operatorname{Reg}_E=\det B`$. The extension $`G_i`$ is the complement of the zero section of the rigidified degree-zero bundle with divisor $`D_i=(-P_i)-(O)`$. Use a rational section $`s_i`$ with this divisor, and the normalized lifts $`W_{ij}`$ over $`bP_j`$, so
```math
\ell_{i,\infty}(W_{ij})=-bB_{ij},\qquad
       \ell_{i,p}(W_{ij})=0\quad\text{at all finite }p .
```
Here the local homomorphism on the extension restricts to $`\log|\cdot|_v`$ on the torus. We write its group law additively, and the torus of rational functions multiplicatively. All primes of reduction below are good outside a fixed finite set for the curve, extensions and sections. For $`V\in G_i(\mathbb Q)`$ over $`Y`$ put
```math
L_i(V;X)=V+s_i(X)-s_i(X+Y)\in\mathbb Q(E)^\times .
```
The three terms have base sum zero. With $`t_YX=X+Y`$ one has
```math
\operatorname{div}L_i(V)=D_i-t_Y^*D_i,\qquad
 L_i(V+V';X)=L_i(V;X)L_i(V';X+Y).                              \tag{1}
```
In particular the degree of the function is at most two, independently of the point or its height.

Use probability Haar measure on the full real group and write
```math
m(f)=\int_{E(\mathbb R)}\log|f(X)|\,dX.
```
The logarithmic singularities are integrable to every finite power. The function $`g_i(X)=\ell_{i,\infty}(s_i(X))`$ has just such singularities. Thus
```math
\log|L_i(V;X)|=\ell_{i,\infty}(V)+g_i(X)-g_i(X+Y),
 \qquad m(L_i(V))=\ell_{i,\infty}(V).                            \tag{2}
```
This works also for Haar measure on any compact subgroup containing $`Y`$ on which the indicated logarithms are integrable. If $`V`$ is integral at $`p`$ and $`\bar Y=O`$, reduction at the generic point of the special fiber gives
```math
\overline{L_i(V)}=\bar V
             \quad\text{in }\mathbb F_p(E)^\times.                  \tag{3}
```
In particular this reduction is a constant with its actual sign. This construction needs no choice of a point avoiding a pole simultaneously at all places.

## 2. The exact squarefree determinant

Let $`M`$ be squarefree with prime factors off the fixed support. Put $`H_p=E(\mathbb F_p)`$, $`h_p=|H_p|`$, $`h_M=\prod_{p\mid M}h_p`$. Let $`U`$ be a positive column basis matrix of the relations on the $`P_j`$ in $`\prod H_p`$, and $`I_M=h_M/\det U`$. Work in the integral group ring of the subgroup of $`\mathbb Q(E)^\times`$ of generic units with nonzero constant reduction at every $`p\mid M`$. Write $`\delta(f)=[f]-1`$, and let $`\rho_M`$ be simultaneous reduction. The map $`\Phi_s([f])=\exp(s\,m(f))`$ is a ring homomorphism. Define
```math
\mathscr W_M= I_M\det\big(\delta(L_i((WU)_{ij};X))\big).
```
Then, with $`J_M`$ the augmentation ideal of the finite group ring and $`R_M`$ given by (3) in [`mixed-tests.md`](mixed-tests.md),
```math
\boxed{\quad
        \rho_M\mathscr W_M\equiv R_M\pmod {J_M^{r+1}},
       \qquad [s^r]\Phi_s(\mathscr W_M)=(-b)^r h_M\operatorname{Reg}_E .
       \quad}                                                       \tag{4}
```
Indeed the base point of every entry reduces to zero at every factor, so (3) gives the relation-lattice presentation of $`R_M`$ term by term. The real coefficient is $`I_M\det(-bBU)`$ by (2). No integer has been inverted on the finite side. One may replace each occurrence of $`m`$ in the determinant by integrating the product of the logarithms with an independent real translation variable per column, by Fubini.

This version has two norm properties. Changing the basis does not change the tensor in top degree after quotienting by translation ratios, by (1) and multilinearity. For $`M=pM'`$ the projection to $`M'`$ on the finite side gives $`h_p R_{M'}`$, and the real coefficient is exactly $`h_p`$ times the coefficient for $`M'`$. At rank two, the unscaled local entries used in the mixed determinant are represented by
```math
L_i([h_p]W_{ij};X)=
        \prod_{a=0}^{h_p-1} L_i(W_{ij};X+abP_j).
```
Their reductions are the toric elements in (7) of the mixed note before taking exponents. The four-term mixed determinant with logarithmic means in place of exponents equals $`2b^2h_ph_q\operatorname{Reg}_E`$ exactly.

## 3. An adelic norm from the modular curve

Let $`C=X_0(N)`$, $`\phi:C\to E`$ a modular parametrization of degree $`d`$ inducing the $`f`$-eigenquotient of the Jacobian. The Hecke correspondence $`T_p`$ is used as an operator on divisors, with both degeneracy maps, for $`p\nmid N`$. Define
```math
A_M=\prod_{p\mid M}\big((p+1)\operatorname{id}-T_p\big),\qquad
  D_{M,i}=\phi_* A_M\phi^*D_i,\qquad n=d h_M .
```
The factors commute on divisors by composition of cyclic isogenies of coprime degrees. On $`\phi^*\operatorname{Pic}^0(E)`$ the action of $`T_p`$ is $`a_p`$, by duality and self-adjointness. Hence $`D_{M,i}-nD_i`$ is principal. We may take
```math
\operatorname{div} f_{M,i}=D_{M,i}-nD_i
                 \quad\text{with }f_{M,i}\in\mathbb Q(E)^\times .
```
Indeed the corresponding difference $`A_M\phi^*D_i-h_M\phi^*D_i`$ on $`C`$ is already principal over $`\mathbb Q`$, by descent of a principal divisor or Riemann–Roch over $`\mathbb Q`$. Take the function field norm along $`\phi`$. The scalar choice of the function drops out below.

For every $`p\mid M`$ one has the **cycle** equality
```math
\operatorname{sp}_p D_{M,i}=0.             \tag{5}
```
For this use the Eichler–Shimura congruence for the correspondence itself on the smooth special fiber of $`X_0(N)`$, namely the graph of Frobenius plus its transpose, each with multiplicity one. The diamond action at level $`\Gamma_0(N)`$ is trivial. Equivalently the two components of $`X_0(Np)`$ map by the identity and Frobenius in opposite orders. This is the geometric form of the congruence, stronger than the equality on the Jacobian. To see its effect on a divisor, take its horizontal closure on the smooth integral model at $`p`$, pull back to the two-map correspondence and push down to the target. The degeneracy maps are finite, so no component of its special fiber maps to a point under the source map. Intersection with the special fiber therefore gives the two pullbacks on the components with their ordinary multiplicities, also over a supersingular point. The graph acts by Frobenius pushforward and the transpose by pullback. On a rational zero-cycle over $`\mathbb F_p`$ these are the cycle and $`p`$ times the cycle respectively. Apply this to the rational divisor $`A_{M/p}\phi^*D_i`$, then push down by $`\phi`$. Good integral models for $`\phi`$ and the smooth base curves suffice after a fixed finite exclusion. No splitting condition on the original points of $`C`$ is required.

Define a new lift over the translation variable
```math
V_{M,ij}(X)= L_i(W_{ij};X)^n
                 \frac{f_{M,i}(X)}{f_{M,i}(X+bP_j)} .
```
Then
```math
\boxed{\quad
    \operatorname{div}V_{M,ij}=(1-t_{bP_j}^*)D_{M,i},\qquad
    m(V_{M,ij})=-nbB_{ij},\qquad
    \overline V_{M,ij}=\operatorname{red}_p([n]W_{ij})\ (p\mid M).
      \quad}                                                       \tag{6}
```
The divisor formula and translation identity give the first two claims. For the third choose the scalar locally so $`f_{M,i}`$ has generic valuation zero. Its reduction has divisor $`-n\bar D_i`$ by (5). Thus
```math
\sigma(X)=[n]\bar s_i(X)+\bar f_{M,i}(X)
```
in the extension group is a nowhere-zero section over $`nX`$. One must still check its invariance under $`H_p`$-translation. A trivialized line bundle alone would not ensure invariance of a chosen trivialization under torsion translation.

For this, form $`\Sigma(X)=\sum_{R\in H_p}\bar s_i(X+R)`$ in the extension. It lies over $`h_pX+\sum_R R`$. Its divisor is zero since the two points in $`\bar D_i`$ are in $`H_p`$. Thus it extends over all $`X`$, and is invariant under $`H_p`$ by permutation. The section $`[n/h_p](\Sigma(X)-\Sigma(O))`$ is everywhere regular over $`nX`$, so its difference from $`\sigma`$ is a constant torus element by properness. This proves the required invariance. The quotient of sections at $`X`$ and $`X+bP_j`$ in $`\bar V_{M,ij}`$ therefore cancels. In particular (6) also works when the characteristic divides the point count. In (6) the factor $`d`$ is retained. Formula (4) uses the elementary lifts and avoids it.

## 4. What survives translation and reciprocity

Put $`\Gamma=\bigoplus_i\mathbb Z P_i\subset E(\mathbb Q)`$ and let $`\mathcal K`$ consist of rational functions in $`\mathbb Q(E)^\times`$ with divisor supported in $`\Gamma`$. Let $`\mathcal K_\Gamma`$ be the quotient by the subgroup generated by the ratios $`t_P^*f/f`$ for $`P\in\Gamma,\ f\in\mathcal K`$. If $`D_{M,i}`$ has support outside $`\Gamma`$, the functions of §3 are not asserted to lie in this subgroup. Their translation ratios have mean zero by the same argument.

Write $`\mathfrak a`$ for the augmentation ideal in $`\mathbb Z[\Gamma]`$. Identifying points with basis elements, the divisor map takes $`\mathcal K`$ onto $`\mathfrak a^2`$. Indeed degree zero gives $`\mathfrak a`$, and the Abel sum is precisely the quotient map $`\mathfrak a\to\mathfrak a/\mathfrak a^2=\Gamma`$. A divisor in its kernel is principal on the elliptic curve, over $`\mathbb Q`$ by descent. Translation ratios have divisors spanning $`\mathfrak a^3`$ integrally, since the action of $`t_P^*`$ is multiplication by $`[-P]`$. Therefore
```math
1\longrightarrow\mathbb Q_{>0}^\times
    \longrightarrow \mathcal K_\Gamma/\{\pm1\}
    \xrightarrow{\ \operatorname{div}\ }
           \mathfrak a^2/\mathfrak a^3
           \simeq \operatorname{Sym}^2\Gamma
     \longrightarrow0 .                                            \tag{7}
```
For injectivity on positive constants use $`m`$, which vanishes on every translation ratio. For surjectivity and an explicit splitting let $`Z_{ij}`$ be the original lifts over $`P_j`$ before normalization. Then
```math
\operatorname{div}L_i(Z_{ij})=-([-P_i]-1)([-P_j]-1).
```
These are a basis modulo $`\mathfrak a^3`$ for $`i\le j`$, by expansion in Laurent polynomial variables. Thus the integer coefficients $`n_{ij}(f)`$ in this basis are computed simply by the quadratic term of the divisor.

A normalized representative of $`b`$ times the same basis class, allowing a change of constant, is
```math
F_{ij}(X)=T_{ij} L_i(Z_{ij};X)^b,\qquad
    W_{ij}=[b]Z_{ij}+T_{ij},
```
with the $`T_{ij}`$ of the rational lift note. By (1), $`F_{ij}`$ and $`L_i(W_{ij})`$ agree in the translation quotient. Consequently every $`f\in\mathcal K`$ satisfies
```math
f^b=c_f\prod_{i\le j} F_{ij}^{\,n_{ij}(f)}
                     \quad\text{modulo signs and translation ratios}
                                                                          \tag{8}
```
for a unique $`c_f\in\mathbb Q_{>0}`$. In particular
```math
b\,m(f)=\log c_f-b\sum_{i\le j} n_{ij}(f) B_{ij}.
                                                                          \tag{9}
```
This identity separates a contribution determined entirely by the divisor and the normalized constant.

There is a finite realization on this whole group, without requiring the original function to have constant reduction. At a good $`q`$, let $`\tilde f`$ denote the reduction after removing the generic power of $`q`$. Regard
```math
\mathcal N_q(f)=\prod_{R\in H_q} t_R^*\tilde f
```
as a rational function on $`E_{\mathbb F_q}`$. It is a nonzero constant since the reduced divisor has degree zero supported on $`H_q`$. This norm is multiplicative and trivial on the translation ratios in (7). In particular
```math
\mathcal N_q(L_i(W_{ij}))
                       =\operatorname{red}_q([h_q]W_{ij}).
```
Indeed the section terms in (1) cancel in the product by permutation of $`H_q`$. Constants that are $`q`$-units give their $`h_q`$-th powers. If $`\ell`$ is odd, $`\ell\mid q-1`$, $`\ell\nmid h_q`$, and $`\lambda:\mathbb F_q^\times\to\mathbb F_\ell`$ is an additive exponent, (8) yields for $`q`$-unit $`c_f`$
```math
b\,h_q^{-1}\lambda(\mathcal N_q(f))
           =\lambda(\bar c_f)+\sum_{i\le j} n_{ij}(f) H_{ij}(q,\ell).
                                                                         \tag{10}
```
The coordinates $`H_{ij}`$ are those of [`transfer.md`](transfer.md). Thus (9) and (10) are the same linear form at the real and finite arguments of that note. At fixed degree the polynomial criterion there applies whenever the *resulting* polynomial and rational generators meet its size and uniformity hypotheses. The individual functions can contain arbitrarily many translation ratios, even ones varying with $`q`$. They disappear from both (9) and (10).

An important limitation already follows from (7). A product of function field norms of modular units under $`\phi`$ has divisor supported on images of cusps, hence on torsion points when $`\phi(\infty)=O`$, by Manin–Drinfeld. If that product belongs to $`\mathcal K`$ it is constant, since $`\Gamma`$ contains only the origin among torsion points. Even without this membership its real mean on the full **complex** elliptic torus is a rational multiple of a logarithm of a positive rational, as follows next. The assertion requires care with the real group, on which translation by a nonreal point need not preserve the averaging measure.

For the complex mean $`m_{\mathbb C}`$ take Haar probability on $`E(\mathbb C)`$. Work over a finite Galois field of definition of the cusp images and take the finite subgroup $`A`$ generated by their Galois conjugates. If $`u\in\mathbb Q(E)^\times`$ has its divisor supported on $`A`$, then $`\prod_{R\in A}t_R^*u`$ is a rational constant, by the same divisor calculation and Galois invariance. Thus
```math
|A|\,m_{\mathbb C}(u)=
                       \log\left|\prod_{R\in A}t_R^*u\right|.
```
All the arithmetic identities (2), (4), (6), (9) hold also with $`m_{\mathbb C}`$ since the translations preserve complex Haar measure and the archimedean local norm extends with the ordinary complex absolute value. In particular norms of modular units alone do not supply a nonzero quadratic free-point divisor class in (7). This does not exclude a real identity using mixed symbols or noncuspidal divisors.

## 5. A quantitative comparison on the same real curve

Assume the analytic rank equals $`r`$, and fix the positive multiplier $`c_\phi`$ by $`\phi^*\omega=c_\phi\,2\pi i f(z)\,dz`$ with $`\phi(\infty)=O`$. Put $`Y(y)=\phi(iy)`$ for $`y>0`$, and orient $`E(\mathbb R)`$ by $`\omega`$. For regular values $`X\ne O`$ define
```math
a(X)=-\frac{1}{c_\phi r!}\!
       \sum_{\substack{y>0\\Y(y)=X}}
       \operatorname{sgn}(\omega(Y'(y)))\,\log^r(\sqrt N y).
```
The sum is zero off the image. One has
```math
\int a(X)\,dX=C_E/\Omega_E .                    \tag{11}
```
Indeed $`\omega(Y'(y))=-2\pi c_\phi f(iy)`$ and $`dX=|\omega|/\Omega_E`$. Changing variables gives $`2\pi(\Omega_E r!)^{-1}\int_0^\infty f(iy)\log^r(\sqrt N y)\,dy`$, as claimed by the Mellin formula and the lower order vanishing. In rank two this is also the limit $`-D^{-1}[s^2]\Phi_s(Z_q)`$ of (7) in [`augmentation.md`](augmentation.md).

The function $`a`$ is piecewise of bounded variation away from $`O`$. To verify this, the primitive $`c_\phi F(iy)`$ is a real lift with finite variation and tends to zero at both ends by positive rank. Its derivative has finitely many zeros since it has constant nonzero sign sufficiently far into each cusp by Fricke symmetry and the first Fourier coefficient. Split its finitely many monotonicity intervals at the period crossings and at $`y=1/\sqrt N`$. Each branch of the displayed weight is monotone there. At the two infinite ends the distance to $`O`$ is comparable to $`e^{-2\pi y}`$ and $`e^{-2\pi/(Ny)}`$, respectively. In an arc of radius $`u`$ around $`O`$, the singularity is consequently bounded pointwise by $`O_E((1+\log\log(e^2/t))^r)`$ at distance $`t\le u\le 1`$, in circular coordinates of period 1. The total variation outside that arc is $`O_E((1+\log\log(e^2/u))^r)`$.

For even $`n\ge2`$, let $`a_n`$ be the average of $`a(X+T)`$ over $`T\in E(\mathbb R)[n]`$. This takes a shifted grid of $`n`$ points on each real component, with the components equally weighted. Write $`L_n=1+\log\log(e^2n)`$. For any fixed $`1\le k<\infty`$,
```math
\|a_n-C_E/\Omega_E\|_{L^k}
                         \ll_{E,k} L_n^r/n .                       \tag{12}
```
For the part outside the $`1/n`$-arc of $`O`$, the grid error is bounded by its total variation divided by $`n`$, including the cutoff jumps. Inside the arc only boundedly many grid points occur. In $`L^k`$ the contribution after averaging is bounded by a constant times
$`n^{-1}(n\int_0^{1/n}(1+\log\log(e^2/t))^{rk}dt)^{1/k}`$,
by translation invariance and the bound on the number of nonzero summands. This is $`O_{E,k}(L_n^r/n)`$ by substituting $`t=e^{-v}/n`$. The integral of the omitted arc satisfies the same bound. In particular the estimate holds pointwise, with a constant depending also on $`A`$, at all regular grids whose distance from the cusp is at least $`n^{-A}`$, for fixed $`A>1`$.

For $`r`$ distinct good primes $`\mathbf p=(p_1,\ldots,p_r)`$ in $`(X,2X]`$ and variables $`\mathbf x=(x_1,\ldots,x_r)`$ in the real group, put
```math
B_{\mathbf p}(\mathbf x)
   =\frac{1}{r!(-b)^r}\sum_{\sigma\in S_r}
       \det_{i,j}\left(
       \frac{\log|L_i([h_{p_{\sigma(j)}}]W_{ij};x_j)|}
            {h_{p_{\sigma(j)}}}\right).
```
For rank two this is exactly the mixed four-term expression with real local logarithms, divided by $`2b^2 h_{p_1}h_{p_2}`$. With independent Haar inputs,
```math
\mathbb E B_{\mathbf p}=\operatorname{Reg}_E,\qquad
           \|B_{\mathbf p}-\operatorname{Reg}_E\|_{L^k}\ll_{E,k}X^{-1}.
                                                                        \tag{13}
```
The mean follows by column independence and (2). Each entry differs from $`-bB_{ij}`$ by a difference of translates of $`g_i`$ divided by $`h_{p_{\sigma(j)}}\asymp X`$. Use (2), Hölder with exponent $`rk`$, and expansion of the determinant. On inputs at distance at least $`X^{-A}`$ from the finitely many poles and zeros of the sections appearing in (2), **including both translates**, the same estimate is pointwise with $`O_{E,A}((\log X)/X)`$ in place of $`O_{E,k}(X^{-1})`$.

For any fixed real scalar $`g`$, define
```math
D_{\mathbf p}(\mathbf x)=a_n(x_1)-gB_{\mathbf p}(\mathbf x),
     \qquad n=2\prod_j h_{p_j},\qquad
     \Delta=C_E/\Omega_E-g\operatorname{Reg}_E .
```
For $`r\ge2`$, (12) and (13) give the two-sided real inequality
```math
\boxed{\quad
      0\ \le\ \int D_{\mathbf p}(\mathbf x)^2\,d\mathbf x-\Delta^2
                                  \ \ll_{E,g}\ X^{-2}.
       \quad}                                                       \tag{14}
```
Indeed $`\mathbb E D_{\mathbf p}=\Delta`$, and the difference is its variance. The pointwise estimates give, uniformly on the regular grids and section inputs specified above,
```math
\big|D_{\mathbf p}(\mathbf x)-\Delta\big|
                               \ll_{E,g,A}(\log X)/X.               \tag{15}
```
Such inputs have measure $`1-o(1)`$ by the union bound over $`O(n)`$ grid translates and a bounded number of section singularities.

There is also a tail test independent of any exclusions on the input variables. For each fixed $`\epsilon>0`$,
```math
\Pr\big(|D_{\mathbf p}-\Delta|>\epsilon\big)
                       \ll_{E,g,\epsilon}e^{-c_{E,g,\epsilon}X}
             \quad\text{for some }c_{E,g,\epsilon}>0.               \tag{16}
```
Indeed remove the arcs of radius $`e^{-\delta X}`$ around every translated section singularity and every translated cusp. Their total measure is $`O_E((1+n)e^{-\delta X})`$. The entry errors in (13) are $`O_E(\delta+1/X)`$ on the complement, since the section singularities are logarithmic. For (12) the outer cutoff argument is unchanged, and the bounded number of inner grid terms cost $`O_{E,\delta}((1+\log X)^r/n)=o(1)`$. Taking a small fixed $`\delta`$ proves (16).

In particular, if $`\mathrm{Ш}(E)`$ is finite, take $`g=\#\mathrm{Ш}(E)\prod_p c_p(E)/|E(\mathbb Q)_{\rm tors}|^2`$. A proof that the two weak signs of $`D_{\mathbf p}`$ each occur on sets of measure at least $`\exp(-o(X))`$ along some unbounded sequence would prove the real formula. Even a pair of inputs of opposite weak signs meeting (15) would suffice along such a sequence. Neither sign assertion is established here. The finite norm and transfer identities alone do not determine the mean of the Mellin profile (11).

## 6. One universal tensor and simultaneous translation

There is a stronger form of (4). It takes the ordinary integral of a product at **one** real input, and the full unnormalized sum over simultaneous translations at every finite modulus. The starting tensor is fixed over $`\mathbb Q`$, independent of the primes or relation basis. The equations in this section retain torsion integrally.

Write $`A=\mathbb Z^r`$ with ordered basis $`e_j`$, and $`P(u)=\sum_j u_jP_j`$. For this construction use the functions $`F_{ij}`$ of §4, which implement the $`b`$-th power on the torus while keeping the translation by $`P_j`$. Put $`S_u=t_{P(u)}^*`$ and
```math
F_i(u;X)= L_i\!\left(\sum_j u_jZ_{ij};X\right)^b
                                 \prod_j T_{ij}^{u_j}.
```
By (1), $`F_i(u+v)=F_i(u) S_uF_i(v)`$. In the tensor product over $`\mathbb Z`$ of the multiplicative groups of rational functions define
```math
\mathscr C(u_1,\ldots,u_r)
   =\sum_{\sigma\in S_r}\operatorname{sgn}(\sigma)
       \bigotimes_{i=1}^r
         S_{\sum_{k<i}u_{\sigma(k)}} F_i(u_{\sigma(i)}),
       \qquad \mathscr C=\mathscr C(e_1,\ldots,e_r).
```
The shifts in every summand are by the preceding columns of that permutation. Define two operations, extended linearly to tensors,
```math
\begin{aligned}
 \mathcal I(f_1\otimes\cdots\otimes f_r)
      &=\int_{E(\mathbb R)}\prod_i\log|f_i(x)|\,dx,\\
 \mathcal D_M(T)
      &=\sum_{R\in\prod_{p\mid M}H_p}(t_R^*)^{\otimes r}
                    \operatorname{red}_M(T)
       \ \in\ \left(\prod_{p\mid M}\mathbb F_p(E)^\times\right)^{\otimes r}.
 \end{aligned}
```
Here $`t_R^*`$ translates separately by the specified point at each prime, using the **same** tuple $`R`$ in all tensor slots. Generic reduction after removal of the vertical powers is multiplicative. For the functions used here the vertical orders at these primes are zero. The inclusion of the constant groups remains injective on tensor powers since the quotient by constants embeds in a free divisor group and is free.

Let $`R_M^{\rm ten}`$ denote the relation-lattice tensor before multiplying the augmentation differences in (3) of the mixed note. Then
```math
\boxed{\displaystyle
       \mathcal I(\mathscr C)=(-b)^r\operatorname{Reg}_E,\qquad
       \mathcal D_M(\mathscr C)=R_M^{\rm ten}
       \quad\text{as a constant tensor}.}                           \tag{17}
```
In particular the finite norm in (17) involves neither division by $`h_M`$ nor an extra power of that integer.

**Cube identity.** We spell out the cohomology calculation. Let a group $`A=\mathbb Z^r`$ act on abelian groups and on their tensor product by simultaneous action. The inhomogeneous top cup cochain of the $`F_i`$ has value on a word $`(v_1,\ldots,v_r)`$ equal to the shifted tensor above in that order. It is closed since each $`F_i`$ is a 1-cocycle and the cup differential is a derivation. This follows also by expanding $`F_i(u+v)=F_i(u)S_u F_i(v)`$ in the consecutive internal faces, which cancel in pairs against each other and the two end faces. Its value on the oriented unit cube, triangulated by the $`r!`$ orders of the coordinate steps, is $`\mathscr C`$.

For a subgroup $`A'`$ of finite index with positive ordered basis $`u_1,\ldots,u_r`$, this gives
```math
\mathscr C(u_1,\ldots,u_r)
                \equiv\sum_{v\in A/A'} S_v^{\otimes r}\mathscr C
                               \quad\bmod (A'-1)\mathcal K^{\otimes r}. \tag{18}
```
For detail use the free bar resolution with homogeneous simplices $`[v_0,\ldots,v_r]`$ labelled by vertices in $`A`$, on which the cochain takes the translate by $`v_0`$ of its value on successive differences. Its quotient by $`A'`$ computes the homology of $`A'`$, since the full simplicial complex is contractible and the action free. One may map the vertices to the corresponding lattice points of $`\mathbb R^r`$ and each simplex affinely to compare to the torus $`\mathbb R^r/A'`$. This is a homotopy equivalence on quotients, since both covers are contractible and the map induces the identity on deck groups. Both the basis parallelepiped triangulation and the sum of translated unit-cube triangulations are cycles there. Opposite faces agree after translation with reversed boundary signs. Both map to the positive fundamental class, so their difference is a boundary. Evaluating the closed cochain in the $`A'`$-coinvariants proves (18).

For the finite formula use $`A'=\ker(A\to\prod H_p)`$, with image $`H'`$ for $`A`$, and $`U`$ the given relation basis. After reduction the $`A'`$-action is trivial, so (18) is an actual equality. Every $`F_i(u_j)`$ reduces to the torus element $`\operatorname{red}_M((WU)_{ij})`$ by (3) applied to the unscaled point lift and then the fixed power and translation. The left side thus reduces to the constant determinant in the tensor product. The right side is the sum over $`H'`$. Summing the translates over representatives for $`(\prod H_p)/H'`$ multiplies the left side by $`I_M`$ and gives exactly $`\mathcal D_M`$ on the right. This proves the second part of (17).

For the real formula, in the ring generated by functions $`g_i`$ and all their translates, considered almost everywhere, the logarithmic cocycles are
```math
\log|F_i(u)|=-b\sum_j B_{ij}u_j + b(g_i-S_u g_i).
```
Their difference from the constant cocycles is a coboundary. All finite products occurring here are integrable by Hölder. In cup products, replacing a closed factor by a cohomologous one changes the product by a coboundary, by the same differential rule. Integrating is invariant under the simultaneous translations, so this change evaluates to zero on the fundamental cycle for $`A'=A`$. The constant cocycles give the determinant $`\det(-bB)`$, proving (17). The argument also yields the factor $`\det U`$ on a positive basis of relations. Thus if one uses the indicated shifts of the factors $`F_i(u_{\sigma(i)})`$ in the signed product of augmentation differences, the **linear** rule
```math
[f]\longmapsto\int_{E(\mathbb R)} |f(x)|^s\,dx
```
gives the coefficient of degree $`r`$ in (4) with no independent variables. This linear rule agrees with the original rule on positive rational constants. Differentiation at zero is valid since only finitely many functions occur in each sum and orders of zeros and poles are finite.

The same calculation gives a one-variable variant of (13)–(16). For a fixed assignment of primes to columns use the vectors $`h_{p_j}e_j`$ and the preceding-column shifts in $`\mathscr C`$, divide the real integrand by $`(-b)^r\prod_j h_{p_j}`$, and average the assignments if desired. Its expectation is $`\operatorname{Reg}_E`$ by the constant-cocycle calculation. Each rescaled entry still differs from its constant by two translated logarithms divided by its point count. The estimates use the same argument with the enlarged finite list of translated singularities. In the mixed finite contraction, reduce each slot at its assigned prime. Every factor becomes constant there, so the preceding-column shifts leave all mixed finite terms unchanged.

## 7. Rigidity of the simultaneous norm

Write $`m^{\otimes r}(T)`$ for the linear functional on $`\mathcal K^{\otimes r}`$ multiplying the separate means. Generally $`\mathcal I(T)`$ differs from this product functional. There is a converse to the disappearance of correlations in (17).

**Fixed-tensor result.** Suppose $`T\in\mathcal K^{\otimes r}`$ is fixed and $`\mathcal D_q(T)`$ is a constant tensor for a positive upper proportion of primes. Then
```math
\mathcal I(T)=m^{\otimes r}(T).               \tag{19}
```
If on that set the finite norm is zero then $`\mathcal I(T)=0`$. In particular if for fixed integers $`B_0,L_0`$ the norm of $`B_0 T`$ equals $`L_0 R_q^{\rm ten}`$ on such a set, then
```math
B_0\mathcal I(T)=L_0(-b)^r\operatorname{Reg}_E. \tag{20}
```
The same assertions hold after passing to the degree-$`r`$ augmentation quotient of the group ring of $`\mathbb F_q(E)^\times`$. In this last version, constancy means lying in the image of the corresponding quotient for the constants. The result uses the fixed-data case of [`transfer.md`](transfer.md) and needs no ERH.

**Proof.** Choose a finite expression $`T=\sum_\nu d_\nu\bigotimes_j f_{\nu j}`$ with integral $`d_\nu`$. Let $`g`$ be a real logarithmic Green function for the origin of $`E(\mathbb C)`$, with local singularity $`+\log|z|`$, normalized to have zero integral on $`E(\mathbb R)`$. For instance take the negative of the archimedean Néron function and shift by a constant. For $`f\in\mathcal K`$, put $`m_P(f)=\operatorname{ord}_P(f)`$. Then
```math
\log|f(x)|=m(f)+\sum_{P\in\Gamma}m_P(f)g(x-P).              \tag{21}
```
The Green curvatures cancel by degree zero, and the difference after subtracting the singularities is harmonic on the compact complex torus, hence constant. Translation invariance of real Haar measure determines the constant.

Fix a subset $`S\subseteq\{1,\ldots,r\}`$. For $`S\ne\varnothing`$, group the tuples $`(P_j)_{j\in S}`$ occurring in (21) by their simultaneous translation orbits $`\mathcal O`$ under $`\Gamma`$. There are finitely many relevant orbits. Form the coefficients
```math
C_{S,\mathcal O}=
 \sum_\nu d_\nu
   \left(\sum_{(P_j)\in\mathcal O}\prod_{j\in S}m_{P_j}(f_{\nu j})\right)
                 \prod_{j\notin S} b\,m(f_{\nu j}).                 \tag{22}
```
Only tuples in the indicated supports contribute. For $`S=\varnothing`$ use the unique empty tuple, giving $`b^r m^{\otimes r}(T)`$. For every nonempty $`S`$, the integral of the corresponding product of translates of $`g`$ is constant on each orbit. Thus it suffices to show (22) vanishes for all nonempty $`S`$, and also for the empty tuple in the zero-norm case.

For all large $`q`$, distinct relevant tuple orbits remain distinct under simultaneous $`H_q`$-translation after reduction. Indeed an orbit is specified by the differences relative to a marked member. Distinct points among the finitely many differences remain distinct. The specialization of the divisor records precisely the coefficients $`m_P`$ summed at coincident reductions.

Fix a representative $`(P_j^*)_{j\in S}`$ of an orbit. On $`\mathcal D_q(T)`$ apply the valuation at $`\bar P_j^*`$ on each slot in $`S`$, and apply $`b h_q^{-1}\lambda(\mathcal N_q(\cdot))`$ on the other slots, with $`\ell,\lambda`$ as in (10). In this notation the norm on a reduced function is the product over the same $`H_q`$. It is defined on the subgroup of functions whose divisors are supported on $`H_q`$. Equality of tensors in the function field remains an equality on this subgroup, since the quotient embeds in the free divisor group on the complementary points and hence the inclusion splits.

If $`S\ne\varnothing`$, any constant tensor pairs to zero. For a contributing tuple there is exactly one translation carrying it to the marked tuple, so the result is exactly (22) with each $`b\,m(f_{\nu j})`$ replaced by (10). When $`S`$ is the full set the coefficient is an ordinary integer, and the valuation maps already show it is zero over $`\mathbb Z`$. When $`S=\varnothing`$ there is an extra factor $`h_q`$ from the sum over translations, invertible at the indicated $`\ell`$. In this case use the zero-norm hypothesis.

By (9)–(10), these are evaluations of the same homogeneous integer polynomial at the two sets of coordinates of the transfer result. Choose a basis for the finitely generated subgroup of $`\mathbb Q_{>0}^\times`$ generated by the $`c_f`$, to make the rational inputs independent. A nonzero polynomial of positive degree cannot vanish at all the indicated exponents on a positive upper proportion of primes. Therefore the real coefficients (22) vanish as asserted. This proves (19) and the zero-norm case. Apply the latter to $`B_0T-L_0\mathscr C`$ for (20).

To justify the version in augmentation quotients, for any abelian multiplicative group $`G`$ the linear map $`[x]\mapsto x^{\otimes r}`$ into $`G^{\otimes r}`$ kills the $`(r+1)`$-st augmentation power. Indeed inclusion-exclusion in the tensor expansion requires each of $`r+1`$ differences to occur among $`r`$ entries. On the product of $`r`$ differences it gives the sum over all permutations of the tensor. Apply the proof to this symmetrization, noting that both real functionals multiply by $`r!`$. Only the final real identity is divided by this factorial.

**Scale-dependent version.** The same argument works along scales $`X`$ under the ERH assumptions of the transfer result, with the following sufficient uniform conditions. Take one tensor $`T_X`$ per scale tested on a proportion bounded below of primes in $`(X,2X]`$. Require the polynomials in (22), expressed as above and including any fixed tensor subtracted, to satisfy the size conditions of §1 of the transfer result with common constants. Require that removing the primes where relevant tuple orbits collide or rational inputs fail costs $`o(X/\log X)`$ primes. Then the corresponding real identities hold exactly for all sufficiently large such scales. If a real identity fails, choose just one witness polynomial with nonzero real value at each offending scale and apply the uniform theorem, so a union over the number of coefficients is unnecessary.

For example, collisions cost this little if the total support has $`X^{o(1)}`$ points of canonical height $`O(X^{1-\delta})`$ for some $`\delta>0`$. A new coincidence of differences forces a nonzero signed sum of at most four such points to reduce to the origin. Its canonical height is $`O(X^{1-\delta})`$ by the quadratic form, and its ordinary logarithmic $`x`$-height differs from twice this height by $`O_E(1)`$. Thus the logarithm of the denominator is $`O_E(X^{1-\delta})`$. Sum this over the $`X^{o(1)}`$ possible quadruples and divide by $`\log X`$.

The fixed tensor in (17) supplies the arithmetic member of (20). The separate modular-symbol lifts at a varying modulus do not supply its analytic member. In particular testing functions that depend on each individual prime would invalidate the orbit and polynomial argument. Neither (17) nor (20) proves that a common tensor of the indicated kind with real integral $`C_E/\Omega_E`$ realizes the modular-symbol comparisons.

## 8. Nonrational torsion points and modular units

The previous proof has a useful extension which rules out a purely cuspidal construction on a modular Jacobian. Fix $`n\ge1`$ and allow all rational functions whose geometric divisors are supported on
```math
\Gamma+E[n]\subset E(\overline{\mathbb Q}).
```
Use complex probability Haar measure and the ordinary complex absolute value in $`\mathcal I_{\mathbb C}`$ and $`m_{\mathbb C}`$. Then (19) and (20) hold with these two functionals. If every support point is real, they hold for the original real measure as well. The arithmetic tensor in (17) gives the same real regulator for either measure.

Here is the additional argument. Denote by $`N_n`$ the function field norm along $`[n]:E\to E`$. We have
```math
(N_n f)([n]x)=\prod_{R\in E[n]} f(x+R),\qquad
   \operatorname{div}(N_n f)=[n]_*\operatorname{div}(f),\qquad
   m_{\mathbb C}(N_n f)=n^2m_{\mathbb C}(f).
```
The first identity uses the deck group, and the last uses invariance of Haar measure under translations and its pushforward by multiplication. The norm is in $`\mathcal K`$. At every sufficiently large good $`q`$ it commutes with generic reduction, by the determinant of multiplication for the finite étale map $`[n]`$ on the good model. Exclude any bad vertical primes of the fixed functions. The norm on the residue field is defined over $`\mathbb F_q`$, even when the torsion points do not split there, and it sends $`t_R^* f`$ to $`t_{nR}^* N_n f`$.

Use the slot functional $`b h_q^{-1}\lambda(\mathcal N_q(N_n(\cdot)))`$ on the complementary slots in the proof of (22). This is defined on the subgroup of functions with divisor supported on points carried by $`[n]`$ into $`H_q`$. Its inclusion again splits by the free group on the other geometric divisor points. It is invariant under $`H_q`$-translation. The matching real slot is $`b\,m(N_n f)=b n^2m_{\mathbb C}(f)`$, since $`N_n f\in\mathcal K`$ and (9) gives equality of its two means. For factors in the selected set $`S`$, use orders of vanishing at geometric points, choosing one prime above $`q`$ in a common field of definition. All distinct relevant differences still remain distinct after reduction for all large $`q`$. A geometric translation orbit of tuples may split into several orbits for the action of $`H_q`$. Apply the valuation test to one marked tuple in each of those orbits meeting the finite support and sum the identities. Each contributing tuple is counted exactly once, and tuples with different geometric differences do not enter. This recovers the full geometric orbit coefficient, with the factor $`n^{2(r-|S|)}`$ on the real side from the complementary slots. In the empty case the sum over translations still gives $`h_q`$. The transfer proof therefore gives all the required vanishings. For complex measure (21) uses the Green function normalized to have mean zero on the complex torus. If the points are all real, the means of $`f`$ on the real and complex groups are equal by the Green expansion, since the difference of the two Green normalizations multiplies the degree-zero divisor sum.

**Obstruction.** Suppose $`r\ge1`$ and every pure summand of a fixed tensor $`T`$ has at least one slot which is a constant times a product of translates of functions supported on torsion, with the other slots supported on $`\Gamma+E[n]`$. Take $`n`$ also divisible by the orders of the torsion points used in those special slots. A translated torsion divisor of degree zero is pushed to zero by $`[n]`$, so its function field norm is constant. The translations in these particular slots can even be arbitrary as long as the resulting functions are rational and the stated torsion-order bound holds. It is impossible that
```math
B_0\,\mathcal D_q(T)=L_0 R_q^{\rm ten},\qquad L_0\ne0,
```
on a positive upper proportion of primes, including in the augmentation-quotient version. In fact use just the empty-set polynomial test on $`B_0 T-L_0\mathscr C`$. Every summand on the left has at least one rational logarithm slot after applying $`N_n`$. Setting all rational-log variables to zero annihilates this side. On the arithmetic side the remaining polynomial is
```math
L_0(bn^2)^r\det(H_{ij}),
```
which is nonzero on the space of symmetric matrices. Indeed, on the right apply the empty-set functional directly to the constant tensor in (17). Applying $`N_n`$ to a constant raises it to power $`n^2`$ in each slot. The subsequent normalized norm on a constant simply takes its exponent, with the factor $`b`$. The projection of $`R_q^{\rm ten}`$ at the chosen exponents is $`h_q\det H`$ by the Schur complement, and the empty-set division by $`h_q`$ cancels that factor. For any extra translated factors on the left, use the larger subgroup on which the divisor of the **output** of $`N_n`$ is supported on $`H_q`$. Its quotient still embeds in the free group on the complementary points by applying the output divisor map. Symmetrization merely multiplies the polynomial by $`r!`$. This contradicts the fixed-data transfer result.

Thus even one factor per term coming solely from products and translates of norms of modular units, with the other slots as specified, cannot give the finite arithmetic comparison by this simultaneous translation operation. This restriction concerns the stated class of tensor constructions. It does not decide the comparison for integral modular symbols varying with the test prime.

## 9. Arbitrary fixed divisors, using primes split in a divisor field

There is a version with **no geometric support restriction** on a fixed tensor $`T\in(\mathbb Q(E)^\times)^{\otimes r}`$. Take a finite Galois extension $`K/\mathbb Q`$ containing the geometric divisor points of one expression for $`T`$ and all endomorphisms of $`E`$. Require the hypothesis of (19) or (20) on a positive upper proportion of primes splitting completely in $`K`$. In particular this is available if the proposed relation holds at a density-one set of rational primes. Then (19) or (20), respectively, holds for complex Haar probability, including for the augmentation-quotient tests. When the geometric supports are real it holds for real Haar probability as well. This fixed-data assertion is unconditional.

We give details because points over $`K`$ can have extra endomorphism relations and a single archimedean local height over $`K`$ need not be a global height. Symbols $`b,P_i,W`$ used locally in the following proof are new auxiliary data over $`K`$, independent of the fixed rational data of (17). One can always apply the zero-norm result over $`K`$ to the difference with the original rational tensor of (17).

### Choosing coordinates over the divisor field

In the non-CM case choose points $`P_1,\ldots,P_t`$ in $`E(K)`$ giving a rational basis modulo torsion. In the CM case choose a nonzero trace-zero endomorphism $`\alpha`$ with $`\alpha^2=-D<0`$, and use a basis $`P_1,\ldots,P_t`$ over the CM field of $`E(K)\otimes\mathbb Q`$. Let $`Q_a`$ be the list of the $`P_i`$, augmented in the CM case by the $`\alpha P_i`$. These points span a free subgroup $`\Lambda`$ of finite index in $`E(K)`$. Choose $`m\ge1`$ with $`mE(K)\subset\Lambda`$. Apply the norm $`N_m`$ of §8 to every complementary slot in (22). Thus its output $`u=N_m f`$ has divisor supported on $`\Lambda`$. It is still a rational function defined over $`\mathbb Q`$.

Use the symmetric rigidified Poincaré bundle $`\mathcal P`$ with the sign of §1. Write $`W_{ac}`$ for a nonzero vector over $`(Q_a,Q_c)`$ of $`\mathcal P^{\otimes b}`$ having zero local log norm at every finite place of $`K`$. Such choices exist for some common positive even $`b`$. Indeed start with arbitrary nonzero $`K`$-vectors. At each finite place the local log norm in units of the uniformizer log is rational, by the compact open subgroup argument of §2 of the rational lift note. Only finitely many terms are nonzero. Clear denominators and principalize the resulting fractional ideals by a common power using finiteness of the ideal class group.

Take symmetric choices under transposition. In the CM case arrange also the following rules, writing the fibers additively via the two partial group laws,
```math
\begin{aligned}
 W(\alpha P_i,\alpha P_j)&=D\,W(P_i,P_j),\\
 W(\alpha P_i,P_j)&=-W(P_i,\alpha P_j),\\
 W(P_i,\alpha P_j)&=-W(P_j,\alpha P_i).
 \end{aligned}                                                      \tag{23}
```
These equalities use the canonical adjunction
$`\mathcal P(\alpha x,y)=\mathcal P(x,\bar\alpha y)`$ and $`\bar\alpha=-\alpha`$, with negation interpreted as dualization. The isomorphisms preserve the canonical local metrics by their rigidified biextension property. For detail, choose $`W(P_i,P_j)`$ for $`i\le j`$ and $`W(P_i,\alpha P_j)`$ for $`i<j`$ freely subject to normalization. Use transposition, the adjunction and the partial law for multiplication by $`D`$ to define the other unequal slots. For the diagonal cross slot the unpowered line $`L=\mathcal P(P_i,\alpha P_i)`$ has a canonical isometric identification with $`L^{-1}`$ by transposition and adjunction. This trivializes $`L^{\otimes 2}`$ isometrically. Its unit vector to power $`b/2`$ gives the required slot. The identifications are compatible since they are those of the rigidified Poincaré biextension. In particular transposition on the $`P_i,P_j`$ block commutes with applying adjunction twice.

Let $`s_a`$ have divisor $`(-Q_a)-(O)`$ in the unpowered bundle of row $`a`$. Put
```math
F_{ac}(x)=W_{ac}+s_a(x)^{\otimes b}
                              -s_a(x+Q_c)^{\otimes b}
                 \quad\text{in the powered extension}.
```
Here addition and subtraction use its group law. As in §4, the divisor modulo the third augmentation power is $`-b\Delta_a\Delta_c`$, where $`\Delta_a=[-Q_a]-1`$. Using the free group $`\Lambda`$ in place of $`\Gamma`$, the divisor calculation gives an exact factorization of $`u^b`$ into a constant $`c_u\in K^\times`$, powers of the $`F_{ac}`$ with integer exponents $`n_{ac}`$, and translation ratios. No uniqueness of the constant is needed.

At each complex embedding of $`K`$ take complex Haar measure. The average over all embeddings of $`m_{\mathbb C}(\sigma u)`$ equals $`m_{\mathbb C}(u)`$, since $`u`$ is defined over $`\mathbb Q`$. By the global Poincaré height identity and the zero finite norms of the $`W_{ac}`$, the embedding average of $`m_{\mathbb C}(\sigma F_{ac})`$ is $`-bB(Q_a,Q_c)`$ for the absolute Néron–Tate pairing. In detail, (2) computes each mean as its local norm, and summing the canonical local degrees of the Poincaré fiber gives the polarization of the absolute canonical height, dividing the sum by $`[K:\mathbb Q]`$ and counting conjugate embeddings separately. Thus
```math
b\,m^2 m_{\mathbb C}(f)
       =\frac{\log|N_{K/\mathbb Q}c_u|}{[K:\mathbb Q]}
                             -b\sum_{a,c} n_{ac} B(Q_a,Q_c).         \tag{24}
```
The height entries have the relations (23), by the Rosati adjoint. The use of the embedding average is essential here.

At a completely split prime choose $`\mathfrak q\mid q`$ so that all reductions use $`\mathbb F_q`$. At odd $`\ell\mid q-1,\ \ell\nmid h_q`$, define
```math
H_{ac}=h_q^{-1}\lambda\big(\operatorname{red}_{\mathfrak q}
                              ([1,h_q]W_{ac})\big),
```
where $`[1,h_q]`$ multiplies the second variable in the biextension. These finite coordinates satisfy the same symmetric and CM rules. The rigidified isomorphisms commute with multiplication and restrict to the identity on the torus at the origin. Transposition exchanges $`[1,h_q]`$ and $`[h_q,1]`$, whose torus values agree after raising to $`h_q`$ by $`[h_q,h_q]`$, sufficient since $`\ell\nmid h_q`$. The diagonal cross entries vanish because $`\ell`$ is odd. As in (10), the complementary slot functional is therefore
```math
b h_q^{-1}\lambda(\mathcal N_q(\overline{N_m f}))
             =\lambda(\bar c_u)+\sum_{a,c}n_{ac}H_{ac}.             \tag{25}
```
The independent formal height variables here are the symmetric $`P_i,P_j`$ entries and, in CM, the strictly upper triangular $`P_i,\alpha P_j`$ entries. Equations (24) and (25) are the same linear form at their two arguments. For the constants take a basis for the subgroup they generate in $`K^\times`$ modulo roots of unity. Root factors are killed by both evaluations for large $`\ell`$. At infinity the linear form on this basis is the logarithm of the absolute field norm divided by the degree.

### Detection over $`K`$

We verify that a fixed nonzero homogeneous integer polynomial of positive degree in these variables cannot vanish at (25)'s finite arguments at all indicated exponents on a positive upper proportion of the split primes. We use only fixed finite extensions at a time.

For all large $`\ell`$, the image over $`K`$ on the residual elliptic plane is the full $`\mathrm{GL}_2`$ or the full CM Cartan, by the respective open image theorems. On the kernel of this action the Kummer columns of $`P_1,\ldots,P_t`$ cover the full $`t`$-fold plane. To see this, $`-1`$ annihilates the inflation obstruction as in §2 of [`order.md`](order.md). In the non-CM case use simplicity with scalar endomorphisms as there. For the CM case independence over the CM order holds modulo all sufficiently large $`\ell`$ because the span of these points over that order has finite index modulo torsion. In the nonsplit Cartan the module is a simple plane with commutant the quadratic residue field. In the split Cartan it is a sum of two distinct one-dimensional characters. In either case a proper submodule of $`t`$ copies is annihilated by a nonzero linear combination of the columns with coefficients in the residual CM algebra. In the split case the combination can use an idempotent of either factor. Such a relation contradicts the Kummer independence just proved. The columns of the additional $`\alpha P_i`$ are the images under $`\alpha`$ of those for $`P_i`$.

As in §2 of [`transfer.md`](transfer.md), for $`\chi=1`$ and $`T-I`$ invertible on the plane, $`H_{ac}`$ is the toric Schur complement of the Kummer action for the powered extensions. The finite-field proof is identical since the residue field at $`\mathfrak q`$ is $`\mathbb F_q`$. Commutators on the elliptic kernel do not change the constant Kummer coordinates. For two sets of columns $`x_i,y_i`$ at the $`P_i`$, the induced changes in the symmetric block are, up to a fixed nonzero factor,
```math
e(x_i,y_j)+e(x_j,y_i).
```
In the CM cross block they are
```math
e(x_i,\alpha y_j)-e(x_j,\alpha y_i)
```
by adjunction for the Weil form $`e`$. The formulas follow by taking the two products of the adjacent unipotent blocks in opposite orders. For $`i<j`$ take $`x`$ supported on $`i`$ and $`y`$ on $`j`$. In the CM case choose $`y_j`$ with $`y_j,\alpha y_j`$ independent, possible since $`\alpha`$ is nonscalar modulo large $`\ell`$. Varying $`x_i`$ now gives both indicated entries independently. The single-slot choice gives all diagonal entries by $`2e(x_i,y_i)`$. Thus the shifts cover the whole formal height space, including in CM.

The constant Kummer coordinates are uniform conditional on $`\chi=1`$. Their independence modulo $`\ell`$-th powers in $`K`$ for large $`\ell`$ follows by placing the fixed constants in a finitely generated group of $`S`$-units, then using saturation up to finite index. A root in $`K`$ of an $`S`$-unit is again an $`S`$-unit. The extension $`K(\mu_\ell)/K`$ has degree prime to $`\ell`$, so taking norms proves that independence persists there. Ordinary Kummer theory gives the assertion. Conditional on $`\chi=1`$, the singular elliptic condition has probability $`O_K(1/\ell)`$, by trace two in $`\mathrm{SL}_2`$ or by the identity in the norm-one Cartan. The exceptional constant tuples on which the polynomial in the height entries vanishes identically have probability $`O(1/\ell)`$ by a nonzero coefficient polynomial. For every remaining tuple the commutator shifts and the polynomial zero bound give probability $`O(1/\ell)`$ of a zero, even with the elliptic matrix fixed and nonsingular. This argument uses no joint independence of the constant and elliptic coordinates.

Multiply by $`\Pr(\chi=1)=1/(\ell-1)`$. Chebotarev over $`K`$ gives upper density $`O(1/\ell^2)`$ for this union of failures at a given large $`\ell`$. The set is conjugacy invariant because the finite coordinates rescale together under a change of root basis and the polynomial is homogeneous. For a finite block of large primes the density of prime ideals of $`K`$ missing all these cyclotomic conditions is $`\prod_\ell(1-1/(\ell-1))`$. Indeed the compositum of their cyclotomic fields is disjoint from $`K`$ after excluding primes ramified in $`K`$, by disjoint ramification and the absence of nontrivial everywhere-finite-unramified extensions of $`\mathbb Q`$. Sending the upper endpoint and then the lower endpoint to infinity proves density zero. Since $`K`$ is Galois, degree-one prime ideals outside the ramified primes lie above completely split rational primes, and higher-degree prime ideals have density zero. A positive upper proportion of split primes with the given simultaneous tests contradicts this estimate.

Finally apply this detection to (22), using $`N_m`$ on the complementary slots as in (25). At split primes all the divisor points used in (21) reduce into $`H_q`$, so no orbit refinement is needed. The products $`b\,m^2 m_{\mathbb C}(f)`$ per complementary slot in (24) supply a common nonzero scalar at each fixed subset size, which is harmless for a vanishing result. This proves the claimed extension. For all-real supports the same argument gives the real Haar version by the degree-zero Green expansion of §8. The argument does not require a rank conjecture for $`E/K`$.

## 10. Removing the splitting condition for fixed tensors

**Theorem.** For every fixed $`T\in(\mathbb Q(E)^\times)^{\otimes r}`$, the conclusions (19) and (20) hold with complex Haar probability under their original positive upper proportion hypotheses, without a splitting condition. This includes the augmentation-quotient version. The conclusions hold for real Haar probability if all the divisor support points are real. In particular two such fixed tensors with the same simultaneous finite norm in the augmentation quotient for a positive upper proportion of primes have equal complex logarithmic integrals. The result uses ordinary Chebotarev.

**Proof.** Take the field $`K`$ as in §9. Discard finitely many primes and retain one Frobenius conjugacy class occurring on a positive upper proportion of all primes in the test set, which is possible since there are finitely many classes. Fix a representative $`\sigma`$ of order $`s`$. Choose a prime above each retained $`q`$ with arithmetic Frobenius $`\sigma`$. Write $`L=K^{\langle\sigma\rangle}`$. The chosen prime restricts to a degree-one prime of $`L`$. We will use the calculation of §9 over $`L`$ only for the points defined over $`L`$. The other points give extra free variables through their divisors.

Choose a free lattice $`\Lambda\subset E(L)`$ of finite index as in §9, using the CM basis construction only when all endomorphisms are defined over $`L`$. Set $`\operatorname{Tr}=\sum_{a=0}^{s-1}\sigma^a`$ on $`E(K)`$. Take $`c`$ divisible by the torsion exponent of $`E(K)`$ and the exponent of $`E(L)/\Lambda`$. Put $`m=sc`$. Decompose
```math
mP=Y_P+Z_P,\qquad
      Y_P=c\operatorname{Tr}P\in\Lambda,\qquad
      Z_P=c(sP-\operatorname{Tr}P)\in V:=cE(K)\cap\ker\operatorname{Tr}.
```
The group $`V`$ is torsion free and $`V^\sigma=0`$.

For each $`f`$ appearing in $`T`$, write $`\operatorname{div} f=\sum_P d_P[P]`$. Its degree and Abel sum are zero. Define divisors
```math
D_0=\sum_P d_P[Y_P],\qquad
           D_Y'=\sum_{P:Y_P=Y} d_P\big([Z_P]-[O]\big).
```
The divisor $`D_0`$ is principal by the Abel sum. Each $`D_Y'`$ is defined over $`L`$ because $`Y_{\sigma P}=Y_P`$, $`Z_{\sigma P}=\sigma Z_P`$ and $`d_{\sigma P}=d_P`$. Its Abel sum is in $`V^\sigma`$, hence zero. Thus it too is principal. By the divisor norm formula
```math
\operatorname{div}(N_m f)
                              =D_0+\sum_Y t_{-Y}^*D_Y'.
```
Take a $`\mathbb Z`$-basis of the free abelian subgroup of divisors generated by the finitely many $`D_Y'`$ across all factors of $`T`$. Choose functions $`\psi_1,\ldots,\psi_a\in L(E)^\times`$ with these basis divisors. We obtain
```math
N_m f = f_0\prod_{Y,j}
                                   (t_{-Y}^*\psi_j)^{d_{f,Y,j}},
        \quad f_0\in L(E)^\times,\quad\operatorname{div} f_0=D_0.   \tag{26}
```
A constant multiplier has been absorbed into $`f_0`$. This separates the translated factors from the factors supported on $`\Lambda`$.

Write $`\langle u\rangle_L`$ for the average of $`m_{\mathbb C}(\tau u)`$ over embeddings $`\tau:L\hookrightarrow\mathbb C`$. Taking means in (26) gives
```math
b m^2 m_{\mathbb C}(f)=
             b\langle f_0\rangle_L+\sum_{Y,j}d_{f,Y,j}\,b\langle\psi_j\rangle_L .
                                                                         \tag{27}
```
Here $`b`$ is the auxiliary power in §9 over $`L`$. The left side uses rationality of $`f`$, whereas $`f_0`$ need only be defined over $`L`$. The calculation of (24) expresses $`b\langle f_0\rangle_L`$ in terms of the averaged constant logs and absolute heights for $`L`$. Regard $`b\langle\psi_j\rangle_L`$ as independent formal arguments before specialization.

At the chosen primes consider the product over all translations
```math
N_H(u)=\prod_{R\in H_q}t_R^*u,\qquad
             v_j=N_H(\bar\psi_j)\in\mathbb F_q(E)^\times .
```
Now the product need not be constant. For all sufficiently large retained primes, distinct points $`Z,Z'`$ of the fixed supports in $`V`$ reduce into distinct $`H_q`$-translation orbits. Otherwise $`(\sigma-1)(Z-Z')`$ reduces to zero, impossible for infinitely many primes since it is a fixed nonzero point. Therefore the orders of the $`v_j`$ at the geometric reductions of these $`Z`$ are exactly the coefficients of $`\operatorname{div}\psi_j`$ at $`Z`$. A translate contributing at such a point must be the identity. Choose a square nonsingular minor $`M_0`$ of the coefficient matrix, using points $`Z_1,\ldots,Z_a`$ for the rows and functions for the columns. Its determinant is independent of $`q`$.

For each indicated exponent $`\ell`$ outside the fixed prime factors of $`\det M_0`$, define a homomorphism
```math
J:\mathbb F_q(E)^\times\longrightarrow
                  (\mathbb F_\ell[y_1,\ldots,y_a],+)
```
whose value on constants is $`b h_q^{-1}\lambda`$, and with $`J(v_j)=y_j`$. To construct it, let $`J_0`$ apply $`b h_q^{-1}\lambda`$ to the leading coefficient at $`O`$ in a rational local parameter. This is multiplicative-to-additive. If $`\mathbf v(u)`$ is the column of orders at $`\bar Z_i`$, put
```math
J(u)=J_0(u)+\sum_j
                    (M_0^{-1}\mathbf v(u))_j\big(y_j-J_0(v_j)\big).
```
When $`a=0`$, simply take $`J_0`$. Apply $`J\circ N_H\circ N_m`$ to the complementary slots of the finite norm tensor in (22), using the finite field norm for $`N_m`$. This operation is $`H_q`$-translation invariant since $`N_m`$ takes a translate by $`R`$ to a translate by $`mR`$. In (26) each $`Y`$ reduces to an element of $`H_q`$ at the chosen prime. Hence the complementary value is
```math
b h_q^{-1}\lambda(N_H(\bar f_0))
                              +\sum_{Y,j} d_{f,Y,j}\,y_j .           \tag{28}
```
The first term has formula (25) over $`L`$ since $`f_0`$ is supported on $`\Lambda`$. The other variables are genuinely free. For the selected slots, take geometric orders of vanishing and sum over the orbit refinements as in §8. This gives the vanishing identities for (22) as **polynomials** in the $`y_j`$ over $`\mathbb F_\ell`$, for each test prime and every indicated large $`\ell`$.

The detection proof of §9 applies separately to each coefficient in the $`y_j`$. Here $`L`$ need not be Galois, but the chosen degree-one prime ideals form a positive upper proportion of its prime ideals by the prime ideal theorem. The estimate over $`L`$ in §9 already holds among all prime ideals. If the curve has CM not defined over $`L`$, the full Cartan over the endomorphism field and an element interchanging its two geometric eigenlines give absolute simplicity with scalar endomorphisms over $`L`$ for all large $`\ell`$. Use the ordinary free basis and symmetric-block argument of §9. Conditional on determinant one the Cartan component has singular probability $`O(1/\ell)`$, and the other component has trace zero and is nonsingular for $`T-I`$ at odd $`\ell`$. The same bound holds if the conditioning forces just one component. All other Kummer and density arguments over $`L`$ are unchanged.

Thus each coefficient polynomial is identically zero. For a nonzero integer coefficient of degree zero the same density argument applies with no polynomial zero event once the prime factors of the coefficient have been excluded. Specializing the formal arguments by (27) yields the required vanishing of (22). This proves the theorem. The conclusion for real supports follows from the Green expansion in §8.

The theorem is a uniqueness and transfer result. Its use for the real BSD formula would require constructing a fixed analytic tensor or proving a suitable uniform replacement statement for the actual moving modular symbols. The prime-dependent rational arguments of [`augmentation.md`](augmentation.md) do not satisfy this fixed-tensor hypothesis.
