# Selmer covers in the triple orbital integral

Continuation of [`ideal-reflections.md`](ideal-reflections.md) and [`triple-orbit.md`](triple-orbit.md). We compute the leading term of a family of local Kummer weights, including the change produced by the branch disks. A second choice of weights detects lifts on coherently oriented rational triples, up to a finite group measured in §6. The orbital integral and the rational sum still require a global comparison.

## 1. Lifts of the binary quartic

Use the minimal equation, differential $`\omega`$, binary quartic $`F`$ and map $`x:E\to\mathbb P^1`$ of the reflections note. Take $`k\ge2`$ and $`\xi\in\mathcal S=\operatorname{Sel}_k(E/\mathbb Q)`$. Choose the $`k`$-covering
```math
\pi_\xi:X_\xi\longrightarrow E
```
with $`\pi_\xi(R+T)=\pi_\xi(R)+[k]T`$. We label coverings so the image at each place is the coset $`c_{\xi,v}\in C_v=E(\mathbb Q_v)/kE(\mathbb Q_v)`$ corresponding to the localization of $`\xi`$ under the Kummer map. In particular a rational point $`P\in E(\mathbb Q)`$ lifts globally exactly when $`\kappa(P)=\xi`$, with $`\kappa`$ the global Kummer map. The sign convention can be fixed by taking the covering of the class $`\kappa(P)`$ to be $`[k]+P`$ on $`E`$. Put $`H_v=|C_v|`$.

Identify the invariant differential on the torsor by translation. Since $`\pi_\xi^*\omega=k\omega_{X_\xi}`$, the local pushforward is
```math
(\pi_\xi)_*|\omega_{X_\xi}|_v
      = H_v\,{\bf1}_{[P]=c_{\xi,v}}|\omega|_v .                  \tag{1}
```
Indeed the map on a locally trivialized torsor is multiplication by $`k`$ followed by translation. It has $`\#E[k](\mathbb Q_v)`$ preimages on its image. Change of variables and equality of total volumes give $`H_v=\#E[k](\mathbb Q_v)/|k|_v`$, including the real place.

At a split nonbranch direction $`u=x(P)`$ set
```math
\rho_{\xi,v}(u)=\frac{H_v}{2}
           \big({\bf1}_{[P]=c_{\xi,v}}+{\bf1}_{[-P]=c_{\xi,v}}\big).
                                                                    \tag{2}
```
Put $`\rho_{\xi,v}=1`$ on nonsplit directions. Branch values are immaterial for integration. Formula (2) is the average over the two orientations of (1). At the rank-one limit in the reflections note it preserves the angular mass exactly. Multiplication by this function at $`s=0`$ realizes the pushforward of Haar measure from $`X_\xi`$ under $`x\pi_\xi`$. A rational degree-two pencil on $`X_\xi`$ itself would require the torsor class to have order dividing two. The composite $`x\pi_\xi`$ has degree $`2k^2`$ and works for all levels.

For $`\boldsymbol\xi=(\xi_1,\xi_2,\xi_3)`$, the space of lifts of an ordered triple of distinct nonbranch directions, parametrized by $`g\in\operatorname{PGL}_2`$ as in the triple note, is the open subset of $`\prod_i X_{\xi_i}`$ on which all $`x\pi_{\xi_i}(R_i)`$ are distinct and nonbranch. The target triple determines $`g`$ uniquely. On the whole product the diagonal $`E`$-quotient is the product of two difference torsors, of classes $`[X_{\xi_2}]-[X_{\xi_1}]`$ and $`[X_{\xi_3}]-[X_{\xi_1}]`$. This follows by taking the two differences over an algebraic closure and descending by the translation cocycles. For three copies of one torsor the quotient is $`E^2`$. On the open subset the quotient description is only birational, since simultaneous translation can make two projections coincide through a sign. Taking this quotient can lose the original obstruction to a rational lift.

## 2. The marked local integrals

Let $`S`$ consist of the real place and all primes dividing $`2kN_E`$. Use the measure, reference directions $`i_1=\infty,i_2=0,i_3=1`$, functions $`U_v(a,s)`$, and unmarked integrals $`I_v(s)`$ of [`triple-orbit.md`](triple-orbit.md). For $`0<s\le\epsilon=1/32`$ and $`0\le\tau_v(s)\le1`$ put
```math
J_{\boldsymbol\xi,v}(s)=
 \int_{\operatorname{PGL}_2(\mathbb Q_v)}
 \prod_{\ell=1}^3 U_v(F^g(i_\ell),s)
       \big(1+\tau_v(s)(\rho_{\xi_\ell,v}(g i_\ell)-1)\big)\,dg .   \tag{3}
```
Use $`\tau_v=1`$ on $`S`$. We will take $`\tau_p=p^{-As}`$ with fixed $`A>1`$, or $`\tau_p=p^{-\sqrt s}`$, or $`\tau_p=p^{-1-s}`$ outside $`S`$. The last choice gives the rational selector of §6. For each fixed place $`J_{\boldsymbol\xi,v}/I_v\to1`$ in all three cases. In fact the limiting kernels after the scalar normalization in §2 of the triple note give independent angular measures from $`E(\mathbb Q_v)`$. Each factor has mean one there by (1). Dominated convergence follows from the integrated distance bound of that note since the marks are bounded at the fixed place. The operators and integrals at $`s>0`$ include the nonsplit directions as prescribed in (2).

At $`p\notin S`$ reduction identifies $`C_p`$ with $`E(\mathbb F_p)/kE(\mathbb F_p)`$, so $`H_p=\#E[k](\mathbb F_p)\le k^2`$. Use $`W_s,\mu_p,P_j`$ of the reflections note. Write
```math
z=p^{-s},\qquad z'=p^{s-1},\qquad
 W_i=W_s(1+\tau_p(\rho_{\xi_i,p}-1)),\qquad
 M_i=\langle W_i\rangle,\quad M=\langle W_s\rangle ,
```
where the brackets denote projective probability. Put
```math
\begin{split}
 A_{i,p}&=\#\pi_{\xi_i}^{-1}(E[2])(\mathbb F_p)-\#E[2](\mathbb F_p),\\
 B_{ij,p}&=\tfrac12\left(
      \#\pi_{\xi_i-\xi_j}^{-1}(O)(\mathbb F_p)+
      \#\pi_{\xi_i+\xi_j}^{-1}(O)(\mathbb F_p)\right)-1 .
 \end{split}                                                       \tag{4}
```
The finite fibers in (4) extend étale at these primes. This can be seen by local trivialization there, when the covering is $`[k]`$ followed by a translation, and $`2k`$ is invertible. Counts at $`O`$ are $`H_p`$ if the corresponding coset is zero and zero otherwise. In particular $`B_{ii,p}=H_p(1+{\bf1}_{2c_{\xi_i,p}=0})/2-1`$.

## 3. Exact mean change on the branch disks

For every $`p\notin S`$,
```math
\boxed{\displaystyle
 M_i-M=-\frac{\tau_p(1+z)(1-z^2)A_{i,p}}
             {2p(1+z')(1+p^{-1})(1-z^2/p)}.}                     \tag{5}
```
On a split direction away from the branch values, use $`\ell=v_p(F(u))/2`$ for a primitive representative. Then
```math
W_s(u)=\frac{1+z}{1+z'}p^\ell z^{2\ell},\qquad
 W_0(u)=\frac{2p^\ell}{1+p^{-1}} .
```
The pushforward of $`|\omega|_p`$ under $`x`$ is $`(1+p^{-1})^2W_0\,d\mu_p`$. By (1) the $`W_0`$-mean of $`\rho_{\xi_i,p}-1`$ is zero. In $`W_s/W_0`$ we may therefore replace $`z^{2\ell}`$ by $`z^{2\ell}-1`$ when computing the change in the mean. This vanishes outside the disks of the rational two-torsion reductions.

Each such reduction $`T`$ lifts uniquely to local two-torsion. Its residue disk on $`E`$ has $`|\omega|_p`$-mass $`1/p`$. There $`2\ell=v_p(F(u))`$ is twice the valuation of a local parameter at the lifted point. In the finite charts the square root $`2y+a_1x+a_3`$ is a parameter by smoothness and the simple root. At $`O`$ the chart $`u=(1,1/x)`$ gives a unit times $`1/x`$ for $`F(u)`$, of valuation twice that of the usual parameter at infinity. Hence conditional on this disk the law is
```math
\Pr(\ell=j)=(1-p^{-1})p^{1-j},\quad j\ge1,\qquad
         \mathbb E(z^{2\ell}-1)=-\frac{1-z^2}{1-z^2/p}.
```
For the local parameter $`t`$ used here, $`\omega`$ is a unit times $`dt`$ throughout that disk. On the disk $`\rho_{\xi_i,p}=H_p{\bf1}_{[T]=c_{\xi_i,p}}`$ since $`T=-T`$. The sum of these values minus one per disk is $`A_{i,p}`$. Combining the factors proves (5). In particular the correction at valuations at least two cannot be discarded at first order in $`1/p`$.

## 4. Pair collisions and the uniform ratio

For $`p\notin S`$ the following estimate holds uniformly for $`0<s\le\epsilon`$, and in fact for arbitrary choices $`0\le\tau_p\le1`$,
```math
\boxed{\displaystyle
 \frac{J_{\boldsymbol\xi,p}(s)}{I_p(s)}
 =1+\frac{(1-z^2)(1+z)}{2p}
    \left[-\tau_p \sum_i A_{i,p}
          +\frac{\tau_p^2(1+z)}{z^2}\sum_{i<j} B_{ij,p}\right]
      +O_{E,k}(p^{-3/2+6\epsilon}).}                              \tag{6}
```
The error for each fixed prime tends to zero for the choices in §2. This follows by the fixed-place limit there, or by the argument below. In estimates with denominators close to one we may leave aside finitely many primes depending on $`E,k`$.

By the determinant change of variables in §2 of the triple note, the ratio is the ratio of expectations
```math
\int \prod_{i=1}^3 W_i(u_i)
             \prod_{i<j}D_{ij}\prod_i d\mu_p(u_i),
      \qquad D_{ij}=|[u_i,u_j]|_p^{-2s},
```
and its unmarked version. The scalar normalizations cancel. Each $`W_i`$ is nonnegative and at most $`(1+k^2)W_s`$. From the disk estimate (6) of [`ideal-reflections.md`](ideal-reflections.md),
```math
\|P_1W_i\|_\infty\ll_k1,\qquad
 \int W_i(u)W_j(v){\bf1}_{|[u,v]|_p\le p^{-a}}
                    \,d\mu_p(u)d\mu_p(v)\ll_k (a+1)p^{-a}.
```
For the second inequality the exact expression is
$`p^{1-a}\langle P_aW_i\,P_aW_j\rangle/(p+1)`$ for $`a\ge1`$. The bounds also follow by summing the geometric valuation tails at the at most four simple roots and using $`W_s\ll p^{\lfloor v_p(F)/2\rfloor}`$.

Expand $`\prod D_{ij}`$ as $`1+\sum(D_{ij}-1)`$ plus the terms with at least two collisions. The remainder is supported where all three directions coincide modulo $`p`$. It is at most $`\sum D_{ij}^3/3`$ there by the arithmetic-geometric mean inequality. Integrating a term first in the third direction costs $`O_k(1/p)`$ by the $`P_1`$ bound. The pair costs $`O_k(p^{-1+6\epsilon})`$ by summing the preceding coincidence bound over depths $`a\ge1`$. Thus the remainder is $`O_k(p^{-2+6\epsilon})`$. For an individual $`D_{ij}-1`$ the depths beyond the first contribute $`O_k(p^{-2+4\epsilon})`$. The full integral equals
```math
\prod_i M_i+
 \frac{z^{-2}-1}{p+1}
     \sum_{i<j}\langle P_1 W_i\,P_1 W_j\rangle
                           \prod_{a\ne i,j}M_a
      +O_k(p^{-2+6\epsilon}).                                    \tag{7}
```

On $`E(\mathbb F_p)`$ the function $`r_i(P)=H_p({\bf1}_{[P]=c_i}+{\bf1}_{[P]=-c_i})/2`$, where $`c_i=c_{\xi_i,p}`$, has mean one. The covariance of $`r_i,r_j`$ is
```math
\frac{H_p}{2}
        ({\bf1}_{c_i=c_j}+{\bf1}_{c_i=-c_j})-1=B_{ij,p}.
```
Outside the branch residues the weights differ only on split directions, where $`W_s=(1+z)/(1+z')`$. Each such residue has exactly two preimages in $`E(\mathbb F_p)`$. The excluded branch residues contribute $`O_k(1/p)`$ by the $`P_1`$ bound. Thus the linear terms in $`\rho_{\xi_i,p}-1`$ here are $`O_k(1/p)`$, and the product term yields
```math
\langle P_1W_i\,P_1W_j\rangle-\langle(P_1W_s)^2\rangle
       =\tfrac12\tau_p^2(1+z)^2 B_{ij,p}+O_k(p^{-1/2}),
```
using $`\#E(\mathbb F_p)/(p+1)=1+O(p^{-1/2})`$. Finally $`M=1+O(p^{-1/2})`$ and $`M_i-M=O_k(1/p)`$ by (5). Subtract the unmarked version of (7) and divide by its value $`1+O_k(p^{-1/2})`$. This proves (6), including the sign of the branch contribution.

## 5. The prime product

For any finite étale scheme over $`\mathbb Q`$, let $`o(Y)`$ be the number of Galois orbits of its geometric points. Write $`\overline A_i,\overline B_{ij}`$ for (4) with each finite-field point count replaced by the corresponding $`o(Y)`$. These are the prime means by Chebotarev and the fixed-point formula for the number of orbits. Set
```math
\begin{aligned}
 U(A)&=\log\frac{(A+2)(A+3)}{A(A+1)},\\
 V(A)&=\log\frac{(A+1)(2A+1)^2}{(A-1)(2A-1)^2}.
 \end{aligned}
```
For $`\tau_p=p^{-As}`$, $`A>1`$, the ratio product is absolutely convergent at each fixed $`s>0`$ in the indicated range, and
```math
\lim_{s\downarrow0}\prod_v\frac{J_{\boldsymbol\xi,v}(s)}{I_v(s)}
 =\exp\left(
   -\tfrac12 U(A)\sum_i\overline A_i+
    \tfrac12 V(A)\sum_{i<j}\overline B_{ij}\right).               \tag{8}
```
For both $`\tau_p=p^{-\sqrt s}`$ and $`\tau_p=p^{-1-s}`$ the ratio product tends to one.

Indeed the square of the explicit correction in (6) is summably bounded and tends to zero pointwise. The error in (6) does so as well. We may therefore sum just the displayed correction to calculate the limit of the logarithm. For a bounded sequence $`a_p`$ with Chebotarev mean $`\bar a`$ and $`\alpha,\beta>0`$, partial summation gives
```math
\lim_{s\downarrow0}\sum_p\frac{a_p}{p}
              (p^{-\alpha s}-p^{-\beta s})=\bar a\log(\beta/\alpha).
```
One can first restrict $`s\log p`$ to a compact interval in $`(0,\infty)`$, where the limit is integration against $`\bar a\,dx/x`$. The omitted initial segment $`s\log p<\epsilon_0`$ costs $`O(\epsilon_0)`$ by $`\sum_{p\le Y}\log p/p\ll\log Y`$. The tail is bounded by the integral of an exponential against $`dx/x`$ using ordinary prime upper bounds. Apply this with the two functions of $`z`$
```math
(1-z^2)(1+z) z^A,\qquad (1-z^2)(1+z)^2 z^{2A-2}.
```
Their integrals after putting $`z=e^{-x}`$ are exactly $`U(A),V(A)`$. This proves (8). In the other two cases $`\tau_p\le p^{-\sqrt s}`$ and $`\tau_p^2 z^{-2}\le p^{-\sqrt s}`$ for small $`s`$, so the sum of absolute main terms is
```math
O_k\left(s\sum_p\frac{\log p}{p^{1+\sqrt s}}\right)
                      =O_k(\sqrt s).
```
The fixed-place limits handle $`S`$ and all excluded small primes.

For a single covering with $`\xi_i=\xi`$ the positive local eigenvalue $`\nu_{\xi,p}(s)`$ from the operator with weight $`W_i`$ also satisfies the comparison. In the ratio of the marked to the unmarked eigenvalue, the explicit correction of (6) is divided by three, with a summable error tending to zero pointwise. Indeed for three identical weights (3) is a cube trace with exactly the scalar of §2 of [`triple-orbit.md`](triple-orbit.md). The estimate there for the sum of cubes of the other eigenvalues remains $`O_k(p^{-3/2+6\epsilon})`$, since the squared Hilbert–Schmidt bound after subtracting the constant kernel uses only the coincidence estimate in §4. The leading eigenvalue is separated from the others by the same rank-one approximation and $`M_i=1+O_k(p^{-1/2})`$. At fixed places one can use kernel convergence on the fixed projective measure after putting square roots of the bounded marks on both sides. Taking the cube root proves the assertion. In particular the literal undeformed choice $`\tau_p=1`$ at every prime fails to give a convergent ratio product for any fixed sufficiently small $`s>0`$. In that case the variance term is asymptotic in (6) to $`3B_{11,p}p^{-1+2s}/2`$ up to $`o_k(p^{-1+2s})`$ as $`p\to\infty`$. It is nonnegative, and is bounded below by a positive constant times $`p^{-1+2s}`$ on a positive density of primes by taking identity Frobenius in the relevant splitting field. The negative terms are $`O_k(1/p)`$.

Use the scalar regularization of §3 of [`triple-orbit.md`](triple-orbit.md) for the unmarked integral and multiply by the convergent ratio in (8). In particular, with the last two choices of $`\tau_p`$,
```math
\lim_{s\downarrow0}s^{3r_{\rm an}}\prod_v^{\rm reg}
                          J_{\boldsymbol\xi,v}(s)
            = (b/C_E)^3,\quad b=\Omega_E\prod_p c_p.               \tag{9}
```
Here $`C_E`$ is the first nonzero Taylor coefficient at $`1`$ of $`L(E,s)`$ and $`r_{\rm an}`$ its order there.

## 6. A rational lift test from the same local weights

Take $`\tau_p=p^{-1-s}`$ outside $`S`$ and $`\tau_v=1`$ on $`S`$. For a rational point $`P\in E(\mathbb Q)`$ define the oriented weight
```math
m_{\xi,v}(P,s)=1+\tau_v\big(H_v{\bf1}_{[P]=c_{\xi,v}}-1\big),
 \qquad
 C_k(s)=\prod_{v\in S} H_v
        \prod_{p\notin S}\big(1+p^{-1-s}(H_p-1)\big).
```
The average of the two oriented weights at a split direction is exactly the factor in (3). On a rational triple with a choice of three **global** orientations, the product of the unmarked $`U_v`$'s equals one by the quadratic functional equation with the pointwise regularization in §4 of the triple note. Thus the remaining product for each direction is $`\prod_v m_{\xi,v}(P,s)`$. The normalization $`C_k(s)`$ is its maximum possible local product, independent of $`P,\xi`$. Both infinite products converge for $`s>0`$.

For clarity, $`C_k(s)\sim c(k,E)s^{1-o(E[k])}`$ for some positive constant. To prove this take the zeta function of the finite étale algebra of $`E[k]`$, a product of $`o(E[k])`$ Dedekind zeta functions, and divide by $`\zeta`$. Its local expansion at $`1+s`$ outside $`S`$ is $`1+(H_p-1)p^{-1-s}+O_k(p^{-2-2s})`$ by the fixed-point interpretation of $`H_p`$. The ratio defining the residual constant is absolutely convergent and positive at $`s=0`$. This argument uses no general Artin holomorphy assertion.

Define the finite defect group
```math
\mathcal D=\ker\left(H^1(\mathbb Q,E[k])
                       \longrightarrow\prod_v H^1(\mathbb Q_v,E[k])\right)
                 \subset\mathcal S .
```
Then
```math
0\le M_\xi(P,s)=C_k(s)^{-1}\prod_v m_{\xi,v}(P,s)\le1,\qquad
 \lim_{s\downarrow0} M_\xi(P,s)
          ={\bf1}_{\kappa(P)-\xi\in\mathcal D}.                    \tag{10}
```
The convergence is uniform in $`P,\xi`$. If the difference is locally zero everywhere, every local factor attains the maximum. At a failing place in $`S`$ the numerator is zero. At good primes outside $`S`$, the finite covering fibers over $`P`$ are unramified and the existence of a local lift is determined by the Frobenius conjugacy class in a fixed finite extension for this pair $`P,\xi`$. Indeed the smooth integral covering maps obtained by local translation of $`[k]`$ are finite étale there. A failed lift at one such prime forces failed lifts on a positive-density set of primes. On this set the ratio of local factors is
```math
\frac{1-p^{-1-s}}{1+p^{-1-s}(H_p-1)}
                    \le 1-p^{-1-s} .
```
Chebotarev implies the product tends to zero. Finally the weights depend only on $`P\bmod kE(\mathbb Q)`$ and $`\xi`$, a finite set of pairs, proving uniformity.

For squarefree $`k`$ the defect is zero. For each prime $`\ell\mid k`$, project a locally trivial class to $`E[\ell]`$. In a finite Galois extension defining its cocycle and the module, restriction is zero on every cyclic subgroup by Chebotarev. The kernel of the action on the module acts trivially, so the cocycle itself vanishes on this kernel. It descends to a subgroup of $`\operatorname{GL}_2(\mathbb F_\ell)`$, still with trivial cyclic restrictions. Its Sylow $`\ell`$-subgroup is cyclic since the full group order has $`\ell`$-valuation one. Restriction to this subgroup is injective on degree-one cohomology with these coefficients, by restriction and corestriction and the prime-to-$`\ell`$ index. This proves the claim. The same descent shows $`\mathcal D=0`$ if $`H^1(\operatorname{Gal}(\mathbb Q(E[k])/\mathbb Q),E[k])=0`$. No such vanishing is assumed at arbitrary levels.

## 7. The two sums over levels

Write $`\mathcal A=\kappa(E(\mathbb Q))\subset\mathcal S`$, $`t_k=\#E[k](\mathbb Q)`$, $`D=\#\mathcal D`$, $`D_0=\#(\mathcal D\cap\mathcal A)`$. Use the canonical logarithmic $`x`$-height $`h`$ and regulator $`R_E`$ in that metric, and let the algebraic rank $`r>0`$ and torsion order $`d`$ be fixed. For independent covering classes $`\xi_i`$, take the rational sum
```math
Q_{\boldsymbol\xi}(s)=t_k^3
    \sum_{\substack{P_i\in E(\mathbb Q)\setminus E[2]\\
                     x(P_i)\ \mathrm{pairwise\ distinct}}}
      \prod_{i=1}^3
          \exp\big(-\pi s h(P_i)/k^2\big)\,M_{\xi_i}(P_i,s).       \tag{11}
```
This indexes ordered split rational triples with coherent orientations. The $`t_k`$ factors count rational lifts when they exist. The scale $`k^{-2}`$ compensates for the degree of multiplication in the height form. Formula (11) can also be used at levels with a nonzero defect, where the weights may include locally soluble fibers without rational lifts.

For each coset of $`kE(\mathbb Q)`$, the Gaussian in (11) has total mass asymptotic to $`s^{-r/2}d/(t_k\sqrt{R_E})`$. Indeed the free lattice is multiplied by $`k`$, and each free vector in the coset has $`d/t_k`$ choices of torsion translate. The calculation is ordinary Gaussian lattice summation. The omitted coincidences $`P_i=\pm P_j`$ and the branch points have lower growth order by $`r>0`$. By (10) a single $`\xi`$ retains exactly $`D_0`$ cosets if $`\xi\in\mathcal A+\mathcal D`$, and none otherwise. There are $`|\mathcal A|D/D_0`$ classes of the former kind. Consequently
```math
\boxed{\begin{aligned}
 \lim_{s\downarrow0}s^{3r_{\rm an}}
       \sum_{\boldsymbol\xi\in\mathcal S^3}
                         \prod_v^{\rm reg}J_{\boldsymbol\xi,v}(s)
      &=|\mathcal S|^3(b/C_E)^3,\\
 \lim_{s\downarrow0}\frac{s^{3r}}{(D D_0)^3}
       \sum_{\boldsymbol\xi\in\mathcal S^3}Q_{\boldsymbol\xi}(s)^2
      &=|\mathcal A|^3(d^2/R_E)^3 .
 \end{aligned}}                                                   \tag{12}
```
The first equality uses (9) and the same $`p^{-1-s}`$ deformation. The second uses the preceding coset counts. The square is a pair of independent rational triples carrying the same three covering labels. Even with no defect, local orientation averaging in (3) and choosing coherent rational orientations in (11) are different operations. In particular (10) does not identify the two limits of (12).

The Kummer exact sequence gives $`|\mathcal S|/|\mathcal A|=\#\mathrm{Ш}(E)[k]`$. Thus with rank equality and finite Sha, equality of the two normalized coefficients at sufficiently divisible $`k`$ would give the full leading coefficient formula. The missing step is a relation between the regularized orbital measure and the squared rational sum with its Gaussian height and $`C_k(s)`$ normalizations. The pushforward establishes the factors on each side separately.

## 8. Removing the finite defect by increasing the level

We now attach subscripts to the level-dependent groups and maps. We use one classical input on Galois images, namely the scalar homothety theorem in the form that for each fixed prime $`\ell`$ the image on the $`\ell`$-adic Tate module of $`E/\mathbb Q`$ contains an open subgroup of the scalar units. Only the finitely many $`\ell\mid k`$ are needed. No open-image assertion for the full general linear group is needed.

There exists $`L_0`$ supported on the primes dividing $`k`$, divisible by each of them, such that every scalar $`1+L`$ for a positive multiple $`L`$ of $`L_0`$ occurs simultaneously in the Galois image on $`\prod_{\ell\mid k}T_\ell E`$. Indeed intersect the joint image with a product of sufficiently deep principal congruence groups. This open subgroup is a product of its projections. Each projection is pro-$`\ell`$, and for a tuple in the subgroup one can retain any chosen coordinate and kill all others in the limit by powering with integers tending $`\ell`$-adically to 1 in that coordinate and to zero at the other primes. The subgroup is closed and its projections have finite index in the corresponding original projections. Thus each contains all sufficiently deep scalar units by the stated theorem. Take $`L_0`$ to be a product of the corresponding prime powers.

From now on take $`L_0\mid L`$ with $`L`$ supported on these same primes, and $`n=kL`$. Let $`q_{n,k}`$ denote the map on cohomology induced by $`[L]:E[n]\to E[k]`$. It carries $`\mathcal S_n`$ into $`\mathcal S_k`$ and is compatible with the rational Kummer maps. Then
```math
q_{n,k}(\mathcal D_n)=0.                 \tag{13}
```
Indeed a class in $`\mathcal D_n`$ has trivial restriction to every cyclic subgroup of a finite Galois group defining the cocycle and the action. As in §6 it descends to the torsion image $`\Gamma_n`$, with the same cyclic triviality. For a representative $`u`$, at the central scalar $`c=1+L`$ we may subtract a coboundary so $`u(c)=0`$. Commutativity with $`c`$ gives
```math
L u(g)=(c-1)u(g)=(g-1)u(c)=0
```
for every $`g\in\Gamma_n`$. This is vanishing already at the level of the projected cocycle. For comparison, a class that descends to $`\Gamma_n`$ without the cyclic triviality hypothesis is killed in $`H^1(\mathbb Q,E[n])`$ by $`L_0`$, by the same identity using $`1+L_0`$ and retaining the coboundary on the right. This latter conclusion alone would not prove (13).

In particular the positive rational selector
```math
\frac{1}{|\mathcal D_n|}
   \sum_{\substack{\eta\in\mathcal S_n\\q_{n,k}\eta=\xi}}
             M_{\eta,n}(P,s)
       \ \longrightarrow\ {\bf1}_{\kappa_k(P)=\xi}               \tag{14}
```
is exact in the limit at this single enlarged level, uniformly in $`P,\xi`$. For fixed $`P`$ precisely the $`\eta`$'s in $`\kappa_n(P)+\mathcal D_n`$ survive (10), and (13) projects all of them to $`\kappa_k(P)`$. Empty fibers of $`q_{n,k}`$ are allowed. Replacing the single-point selectors in (11) by (14), keeping $`t_k`$ and the scale $`k^{-2}`$, removes the factor $`(D D_0)^3`$ from the rational normalization in (12).

## 9. Positive finite prime products on the projective line

This section connects (1)–(8) with [`split-sign.md`](split-sign.md). Fix any level $`n\ge2`$ and $`\eta\in\mathcal S_n`$. Use its local groups, marks and exceptional set $`S`$ as above. For $`0<s\le\epsilon`$ define
```math
D_s^*=\exp(s^{-2}),\qquad X_s=\exp(s^{-8}),\qquad
  \tau_p=
     \begin{cases}
        p^{-\sqrt s},&p\le D_s^*,\\
        p^{-As},&p>D_s^*
     \end{cases}
       \qquad(1<A<2,\ p\notin S),                               \tag{15}
```
and $`\tau_v=1`$ on $`S`$. The ratio of the products of the marked and unmarked leading eigenvalues tends to one, both for the entire ratio product and for the finite primes through $`X_s`$ together with infinity. Indeed the initial part is controlled in §5. The explicit terms of (6) on the tail are bounded by a constant times
$`\sum_{p>D_s^*}p^{-1-cs}=o(1)`$
for $`c=\min(A,2A-2)>0`$, even summing over integers. The summable error has vanishing tail. The same holds for the one-operator comparison there. This placement of the change in parameter keeps the eigenvalue constant and allows the long prime interval to test the marked directions.

Let $`g_{\eta,p,s}`$ be the positive eigenfunction with projective mean one of $`D_s\big(W_s(1+\tau_p(\rho_{\eta,p}-1))\,\cdot\,\big)`$, where $`D_s`$ is the angular operator of the reflections note, with eigenvalue $`\nu_{\eta,p}(s)`$. At fixed places compactness and rank-one convergence follow as in §2 of that note. Indeed the new measure is bounded by a fixed multiple of the original one and has the same limiting mass. The finite-rank conditional averages map integrable weights to continuous functions, so no continuity of the indicator at the branch points is required. For sufficiently large $`p\notin S`$ the rank-one approximation and operator norm estimate there give, uniformly in the chosen mark,
```math
\nu_{\eta,p}(s)=1+O_{E,n}(p^{-1/2}),\qquad
 \|g_{\eta,p,s}-1\|_\infty\ll_{E,n}
                \min(1,s\log p)p^{-1+4s}.                       \tag{16}
```
For the second estimate, bound the nonconstant operator part by
$`\ll_n\beta\sum_{j\ge1}R^jp^{\lfloor j/2\rfloor}\ll_n\beta p^{-1+4s}`$,
where $`R=p^{2s-1}`$, $`\beta=(1-z^2)/(1-(z')^2)`$. The normalized eigenfunction equals one plus this part applied to itself divided by the eigenvalue. This proves the estimate after absorbing its small operator norm. At the fixed exceptional primes use $`g_{\eta,p,s}\to1`$ uniformly.

At any sufficiently large good prime, on a unit discriminant residue disk the marked weight is constant, say $`W`$. Indeed the splitting type and, on a split disk, the two cosets are determined by reduction. The eigenfunction there is also constant. Subtracting the disk mean leaves an operator of norm at most $`\beta R W`$ on that subspace, smaller than the principal eigenvalue. Using the constant term in $`D_s`$ as in §2 of the split-sign note gives
```math
g_{\eta,p,s}(u)=
            \frac{(1-\beta R)\nu_{\eta,p}(s)}
                         {\nu_{\eta,p}(s)-\beta R W}.             \tag{17}
```
The maximum possible value of $`W`$ on such disks is
```math
W^*=\frac{1+z}{1+z'}
       \left(1+\tau_p\left(\frac{H_p}{|\{c_{\eta,p},-c_{\eta,p}\}|}
                                -1\right)\right).
```
Indeed each coset has $`\#E(\mathbb F_p)/H_p`$ rational reduction points, eventually more than the four branch points. Define $`g^*_{\eta,p,s}`$ by (17) with $`W=W^*`$ beyond a sufficiently large fixed prime threshold, and by 1 at all remaining primes. Put
```math
G_{\eta,n,s}(u)=
                \prod_{p\le X_s}\frac{g_{\eta,p,s}(u)}{g^*_{\eta,p,s}}.
                                                                    \tag{18}
```
The quotient in (18) is taken at every prime inside the product. We claim the following for primitive rational directions up to sign, $`h_0(u)=\log\max(|u_1|,|u_2|)\le s^{-2}`$, $`F(u)\ne0`$.

* If $`F(u)`$ is nonsquare over $`\mathbb Q`$, then $`G_{\eta,n,s}(u)\ll\exp(-c_1 e^{1/s})`$ with $`c_1>0`$ depending on the fixed data.
* If $`u=x(P)`$ is rationally split, then $`G_{\eta,n,s}(u)`$ equals $`1+o(1)`$ exactly in the case
```math
[P]_p\in\{c_{\eta,p},-c_{\eta,p}\}
               \quad\text{for all }p\notin S,                    \tag{19}
```
and is $`o(1)`$ otherwise. All these estimates are uniform in the height range at fixed level.

For the proof, the primes dividing the nonzero integer $`F(u)`$ contribute $`o(1)`$ in the logarithm, by (16) both for the numerator and the normalizing values. Indeed there are $`O_E(1+s^{-2})`$ such primes, and summing the bound over all integers through $`s^{-4}`$ costs $`O_{E,n}(s\log^2(1/s))`$. The larger prime divisors cost $`O_{E,n}(s^{-2}s^{4-16s})`$. The finitely many exceptional primes have logarithmic contribution $`o(1)`$.

At a remaining prime the logarithm of the ratio is nonpositive. Its negative is at least a constant times $`\beta R(W^*-W)`$ by (17). On nonsplit residues $`W=(1-z)/(1-z')`$, so $`W^*-W\gg z`$. On split residues failing the coset test $`W^*-W\gg\tau_p`$. Thus in $`D_s^*<p\le X_s`$ the respective costs are
```math
\gg_{E,n} e^{1/s}/p,\qquad
             \gg_{E,n} e^{(2-A)/s}/p .
```
For a nonsquare, §3 of [`split-sign.md`](split-sign.md) gives a lower bound $`\gg\log(1/s)`$ for the reciprocal mass of the nonsplit primes in the interval, after deleting the prime divisors of $`F(u)`$. This deletion costs $`O_E((1+s^{-2})/D_s^*)`$ in reciprocal mass. For split $`u`$ the property of failing (19) depends only on a finite collection of cosets $`P\bmod nE(\mathbb Q)`$. A failure occurs on a positive-density set of primes by Chebotarev applied to the two preimage torsors over $`P,-P`$. Each is unramified outside $`S`$. Thus if the test fails, the same interval has reciprocal mass $`\gg_{E,n}\log(1/s)`$ of failures, with the same harmless deletion. If (19) holds the remaining ratios are identically one. This proves both claims.

## 10. Resolving the independent signs

In (19) the sign may vary with the prime. Return to $`L_0`$ of §8 and take the two enlarged levels
```math
n'=kL_0,\qquad L=n',\qquad n=kL=k^2L_0 .
```
For $`P\in E(\mathbb Q)`$ and $`\xi\in\mathcal S_k`$ we have an exact equivalence at this fixed level,
```math
\boxed{\quad
   \exists\,\eta\in\mathcal S_n\text{ satisfying (19) with }q_{n,k}\eta=\xi
        \quad\Longleftrightarrow\quad \xi=\pm\kappa_k(P).
       \quad}                                                     \tag{20}
```
The implication from right to left uses $`\eta=\pm\kappa_n(P)`$ with the indicated sign.

Here is the finite group argument for (20). In one finite Galois group $`G`$ through which all the data factor, take cocycles $`u,v`$ for $`\eta-\kappa_n(P),\eta+\kappa_n(P)`$ respectively. Let $`N`$ be the kernel of the action on $`E[n]`$, so $`G/N=\Gamma_n`$. By Chebotarev, (19) implies that for each $`g\in G`$ at least one of $`u(g),v(g)`$ belongs to $`(g-1)E[n]`$. Indeed this is the fixed-point test on the corresponding two torsors of preimages. On $`N`$ the two cocycles are homomorphisms and the union of their kernels is all of $`N`$. A group cannot be the union of two proper subgroups. Replacing $`P`$ by $`-P`$ if necessary, assume $`u|_N=0`$.

Now $`u`$ descends to $`\Gamma_n`$. Suppose its projection $`q_{n,k}[u]`$ is nonzero. At the two central scalars $`c=1+L,\ c_0=1+L_0`$ of $`\Gamma_n`$ this implies
```math
u(c)\notin L E[n],\qquad
                   u(c_0)\notin L_0 E[n].
```
Indeed if either membership held we could subtract a coboundary making the cocycle zero on that scalar. Commutativity would then show the whole resulting cocycle is killed by $`L`$ or $`L_0`$, hence by $`L`$ in either case, contrary to the nonzero projection.

Take lifts $`g,g_0`$ of $`c,c_0`$ to $`G`$. Since $`u`$ descends, the first obstruction applies to $`u(gh)`$ for every $`h\in N`$. The local sign condition therefore forces $`v(gh)\in L E[n]`$ for all such $`h`$. Subtracting $`v(g)`$ gives $`v(N)\subset L E[n]`$. Likewise the second obstruction forces $`v(g_0)\in L_0 E[n]`$.

Project $`v`$ to $`v'=[k]v`$ with values in $`E[n']`$. Since $`kL=n`$, it kills $`N`$ and descends to $`\Gamma_n`$. It is enough to descend to this group, even if $`v'`$ has not descended to $`\Gamma_{n'}`$. Now $`v'(c_0)\in L_0 E[n']`$. Subtract a coboundary on $`\Gamma_n`$ making $`v'(c_0)=0`$. Commutativity with $`c_0`$ gives $`L_0 v'=0`$ for the adjusted cocycle. Its projection from $`n'`$ to $`k`$ therefore vanishes. As $`[L_0][k]=[L]`$, this proves $`q_{n,k}[v]=0`$. We have shown that one of the projected classes always vanishes, exactly the other implication of (20).

For a rational direction $`u`$ define a nonnegative function by the finite maximum
```math
\mathcal G_{\xi,k,L,s}(u)=
       \max_{\substack{\eta\in\mathcal S_n\\q_{n,k}\eta=\xi}}
                   G_{\eta,n,s}(u),
```
with empty maximum zero. Use
```math
B_{\xi,k,L}(s)=\frac{2t_k}{|\{\xi,-\xi\}|}
       \sum_{\substack{u\in\mathbb P^1(\mathbb Q),\ F(u)\ne0\\
                         h_0(u)\le s^{-2}}}
                 e^{-\pi s h_0(u)/k^2}\mathcal G_{\xi,k,L,s}(u).
                                                                    \tag{21}
```
This expression requires no rational square test. For $`r>0`$ one obtains
```math
\boxed{\displaystyle
   \lim_{s\downarrow0}
                 s^{r/2}B_{\xi,k,L}(s)
               =\frac{d}{\sqrt{R_E}}\,{\bf1}_{\xi\in\mathcal A_k}.} \tag{22}
```
Here $`L=kL_0`$ is fixed throughout. There are finitely many lifts. In the height range there are $`O(\exp(2s^{-2}))`$ candidate directions, so nonsquares contribute $`o(1)`$ to (21) by §9. By (20) the accepted split directions are precisely those with $`\kappa_k(P)=\pm\xi`$, up to uniform $`o(1)`$ in the weights. For each such direction exactly $`2/|\{\xi,-\xi\}|`$ of its two orientations have Kummer class $`\xi`$. The naive height satisfies $`h_0(x(P))=h(P)+O_E(1)`$, and the cutoff discards an exponentially small tail on the free point lattice. Omitting the branch points has negligible effect. Thus (21) gives exactly the single-coset leading term of §7.

## 11. Common cutoff and the remaining comparison

At the original level $`k`$, let $`A_{\xi,k}(s)`$ be the product of the marked leading real eigenvalue and the marked finite eigenvalues through $`X_s`$, divided by $`4\zeta(2)^2`$, using (15). Assume the elliptic prime estimate of §5 of [`split-sign.md`](split-sign.md) and rank equality. The ratio proof of §9 and the unmarked estimate there give
```math
\lim_{s\downarrow0}s^r A_{\xi,k}(s)=b/C_E .
```
Summing this identity and (22) over the finite group $`\mathcal S_k`$ gives
```math
\lim_{s\downarrow0}
      \frac{\sum_{\xi\in\mathcal S_k} B_{\xi,k,L}(s)^2}
           {\sum_{\xi\in\mathcal S_k} A_{\xi,k}(s)}
      =\frac{d^2 C_E}{R_E\, b\,\#\mathrm{Ш}(E)[k]}.                    \tag{23}
```
The prime cutoff in both sums is the same. The arithmetic sums use the enlarged level $`kL`$ to test the classes at level $`k`$, while the eigenvalues in the denominator use every original class, whether or not it lifts. These level choices matter. With finite Sha, showing that the left side of (23) equals one for sufficiently divisible $`k`$ remains open. The positive tests prove the support and leading powers on the two sides separately.
