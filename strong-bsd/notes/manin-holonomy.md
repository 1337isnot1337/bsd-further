# Manin paths and the prime phases in the common character law

This note studies the comparison in [`character-holonomy.md`](character-holonomy.md) §§7–8. All symbols are those of the actual elliptic newform. The Poincaré lifts, the finite group, the group-ring elements and the Manin relations are unchanged. We examine two possible approaches.

First, the canonical unitary holonomy of a fixed real Poincaré extension is trivial on the conjugate sum of a Manin path. Even arbitrary additive maps through the projected plus lattice cannot supply a nonzero determinant in augmentation degree $`r\ge2`$.

Second, we vary only the prime phases in the probability law. On the prime support of the rational section quotients the analytic leading term is insensitive to changes large enough to vary the arithmetic determinant. A relative change of order $`1/m`$ already suffices for permitted choices of the sections, whereas $`o(1/m)`$ cannot do so in the class below. This gives a lower bound for expressions by products of augmentation differences. These results do not evaluate the comparison for the original phases.

## 1. Pullback of the extension along genuine Manin paths

Take a modular parametrization $`\varphi:X_0(N)\to E`$ defined over $`\mathbb Q`$ with $`\varphi(\infty)=O`$, and write
```math
\varphi^*\omega_E=c_\varphi\,2\pi i f(z)\,dz,\qquad
  F(z)=2\pi i\int_{i\infty}^z f(w)\,dw,\qquad
  S(x)=\frac{F(x)+F(-x)}{2\Omega_E}.
```
Assume positive analytic rank. Then $`\varphi(0)=O`$ by $`F(0)=0`$. For $`q\nmid N`$ and $`a\ne0\bmod q`$, the cusp $`a/q`$ is equivalent to zero on $`X_0(N)`$, so the image under $`\varphi`$ of the path from $`\infty`$ to $`a/q`$ is a closed path $`\gamma_a`$ in $`E(\mathbb C)`$. Complex conjugation carries the original geodesic to the one ending at $`-a/q`$. In the period lattice the sum of the two image paths is
```math
2c_\varphi\Omega_E S(a/q)
                   \ \in H_1(E(\mathbb C),\mathbb Z)^+
                    \simeq\mathbb Z .                              \tag{1}
```
Here the identification with periods uses the real differential $`\omega_E`$. The positive generator is the real period along the identity component. No assumption of one real component is needed.

For $`P\in E(\mathbb R)`$ restrict the rigidified Poincaré line to $`E(\mathbb C)\times\{P\}`$ and use its canonical unitary connection. The metric is conjugation invariant by the real rigidification and uniqueness, and its curvature vanishes on this slice. Indeed the canonical metric on the degree-zero bundle has translation-invariant curvature of total degree zero, hence zero. Parallel transport along the conjugate path is the complex conjugate of the original transport in the rigidified fiber at $`O`$. As both have modulus one, their product is exactly one. Consequently the character of the fundamental group so obtained sends **every conjugate sum in (1)** to one. For a real degree-zero line a possible sign on the full invariant lattice is immaterial here. This argument also explains why the ordinary log norm cannot record a height along such a closed horizontal transport. The arithmetic log norms in the character law are those of specified rational points over nonconstant base points.

There is a more general algebraic obstruction in rank $`r\ge2`$. Let $`\Lambda^+=H_1(E(\mathbb C),\mathbb Z)^+`$, let $`G`$ be any abelian group, and choose any homomorphisms $`u_i:\Lambda^+\to G`$ and elements $`\delta_j\in\Lambda^+`$. They may all vary with the level. With $`I`$ the augmentation ideal of $`\mathbb Z[G]`$,
```math
\det([u_i(\delta_j)]-1)\in I^{r+1}.           \tag{2}
```
Indeed for a generator $`\delta`$ write $`\delta_j=n_j\delta`$. Modulo $`I^2`$ the entries are $`n_j([u_i(\delta)]-1)`$. In determinant degree $`r`$ these columns are proportional over the integers and the determinant vanishes. The same calculation works on the full image lattice of the plus paths, even if it is a proper sublattice.

This vanishing genuinely differs from the arithmetic degree-$`r`$ tensor. For a fixed large prime $`\ell>r`$ avoiding the fixed multipliers, the finite-group argument of [`transfer.md`](transfer.md) §2 gives positive-density primes $`q\equiv1\bmod\ell`$ with $`\ell\nmid h_q=\#E(\mathbb F_q)`$ and $`\det H(q,\ell)\ne0`$. This is also (3) of [`unit-transfer.md`](unit-transfer.md) with empty rational Kummer constraints. Extend the toric exponent $`\lambda`$ to the common group $`\mathcal G_q`$ of the character note by
```math
x\longmapsto h_q^{-1}\lambda([h_q]x).
```
The quotient by the common torus has exponent dividing $`h_q`$, so the formula is defined. On each $`W_{ij}`$ its value is $`H_{ij}(q,\ell)`$. Denote by $`\Psi`$ the group-ring map $`[x]\mapsto(1+z)^{h_q^{-1}\lambda([h_q]x)}`$ into $`\mathbb F_\ell[z]/(z^{r+1})`$. Then
```math
[z^r]\Psi\!\left(\det([ [m] W_{ij}]-1)\right)= m^r\det H(q,\ell).
```
An exponent is well-defined modulo $`\ell`$ since $`(1+z)^\ell=1`$ there. One can require $`\ell\nmid m`$ along infinitely many of these primes. The intervals on which $`m=\lfloor(\tfrac14\log\log q)^{1/(16r)}\rfloor`$ takes prescribed large integer values contain dyadic intervals tending to infinity, and the good Frobenius set is given by fixed Chebotarev conditions. This proves nonvanishing in augmentation degree $`r`$ on that sequence. Thus a determinant built by applying additive row maps to the same list of projected plus cycles cannot account for the finite regulator. This argument does not address correspondences before projection, iterated integrals or heights on nonclosed relative paths. In particular the marked relative chains of [`periods.md`](periods.md) (5) carry additional endpoint data.

## 2. Varying the prime phases

Use the hypotheses and notation of the character note, including its choices of $`L,Y,t,m,H,J,g`$. In particular $`t m^2\to1,\ mt\to0`$. The symbol $`S`$ in (1) remains fixed. Write
```math
w_{ij}=[m]W_{ij}-Z_{ij}\in\mathbb Q^\times,\quad
 V_p=(v_p w_{ij})_{ij},\quad
 \mathcal P_q=\{p:V_p\ne0\}.
```
From (1) of the character note,
```math
\sum_{p\in\mathcal P_q}\|V_p\|\log p\ll_E m^2,\qquad
  \sum_p V_p\log p=-bm B+O_E(1),\qquad
                \mathcal P_q\subset[2,\exp(O_E(m^2))]\subset[2,Y].  \tag{3}
```
Use any fixed matrix norm. The analytic estimate uses the bound
```math
\sum_{p\in\mathcal P_q}\frac{\log p}{\sqrt p}
                                 \ll_E m .                         \tag{4}
```
Indeed the sum up to $`m^2`$ is $`O(m)`$ by the elementary Chebyshev bound and partial summation. Above that threshold divide the first bound in (3) by $`m`$, since a nonzero integral matrix has norm bounded below.

Let $`d_p`$ be arbitrary real numbers supported in $`\mathcal P_q`$ with $`\max|d_p|\le D`$ for fixed $`D`$. Replace only the prime factors of the original law (2) by
```math
\prod_{p\le Y}
                      F_H(\chi(p);p^{i(\theta+t d_p)}),
                           \qquad \theta=t+u/L.
```
Write $`\mathbb E^{d}_q`$ for expectation. The conditional extensions, the Fejér factors on $`Z_{ij}`$ and the density of $`u`$ are the original ones. The proof of exact mean one is unchanged since the monomial supports are unchanged and the constant coefficient is one. Define
```math
T_q^d(K)=\frac{\mathbb E_q^d\chi(U_q(K)\Theta_q)}{(it)^r},
   \qquad B_q^d=B-\frac{1}{bm}\sum_p d_p V_p\log p .
```
In the rest of this note $`i`$ in an exponential or a scalar denominator is the imaginary unit. In the arithmetic matrix $`D_{ij}=(1-\chi_i([m]W_{ij}))/(ibmt)`$ the indices are the row and column.

**Comparison under the perturbed law.** Uniformly in the phases above, for $`s>3/2`$,
```math
\begin{aligned}
 \left\|T_q^d-\frac{C_E}{\Omega_E}(\delta_0-dx)\right\|_{H^{-s}}
            &\ll_{E,s,g,D} t+tm\max_p|d_p|,\\
 \mathbb E_q^d\,|\det D_{ij}-\det B_q^d|^2
            &=o(1) \quad\text{if }\|B_q^d\|\text{ stays bounded}.
 \end{aligned}                                                     \tag{5}
```
The error in the second assertion is uniform with a fixed bound on that norm. Here and below the determinant notation means the determinant of the matrix with the displayed entries.

For the analytic assertion put
```math
\rho(n)=\exp\left(it\sum_p d_p v_p(n)\log p\right)
                    \qquad(n\in\mathbb Q^\times).
```
In the calculation of (15) in the character note with zero output array, the prime monomial at $`c=N|j|/n`$ acquires the factor $`\rho(c)^{-1}=\rho(n)/\rho(N|j|)`$. Thus for $`1\le |j|\le e^{\alpha L},\ 0<\alpha<1/2`$, one obtains
```math
\mathbb E_q^d \chi(U_q(e_j)\Theta_q)
    =\frac{(-1)^r}{\Omega_E\,\rho(N|j|)}
       \int_{\mathbb R} g(u)(N|j|)^{-i\theta}
             L(E,1-i\theta)\,A_d(1-i\theta)\,du
                      +O_{E,g,\alpha}(e^{-L}),                     \tag{6}
```
where
```math
A_d(s)=\prod_{p\in\mathcal P_q}
                      \frac{L_p(E,s-it d_p)}{L_p(E,s)} .
```
Indeed the modified series on the absolutely convergent line has exactly these local factors. All the additional monomial phases have modulus one and do not involve $`u`$, so the truncation by $`\widehat g`$ and all the absolute errors there are unchanged. The local logarithmic derivatives on $`\Re s\ge1`$ are bounded by $`O(\log p/\sqrt p)`$, by the Euler polynomials at good and bad primes. Thus $`A_d`$ is holomorphic on a neighborhood of the shifted strip and
```math
\sup_{\Re s\ge1}|A_d(s)-1|
                         \ll_{E,D} t m\max_p|d_p|
```
by (4). This also justifies the contour argument with these factors. Since the order of vanishing of $`L(E,s)`$ is $`r`$, the integral with absolute values and with $`A_d`$ omitted is $`O(t^r)`$ by Taylor expansion and the Schwartz tail. The replacement of $`A_d`$ by one therefore costs $`O(t m\max |d_p|)`$ after normalization. The outside factor satisfies
```math
|\rho(N|j|)^{-1}-1|\le t\max|d_p|\log(N|j|).
```
The low-frequency errors in (16) of the character note are consequently $`O(t\log(2|j|)+t m\max|d_p|)`$ relative to $`C_E/\Omega_E`$ in absolute difference. The zero mode is identically zero. For the remaining modes the polynomial bound $`O_{E,g,\eta}(|j|^{1+\eta})`$ used there is unchanged, since it took absolute values and the frequency support did not change. Summing squares as for (14) of that note proves the first part of (5).

On the arithmetic side the deterministic phase becomes $`e^{it\log|w_{ij}|}\rho(w_{ij})`$. Its mean-square approximation error is unchanged, since the finite Fourier coefficient calculating $`\mathbb E_q^d\chi(w_{ij})`$ acquires precisely $`\rho(w_{ij})`$. By (3) the new phases are
```math
\exp\left(-ibmt(B_q^d)_{ij}+i\,O_E(t)\right).
```
The determinant estimate of §3 of the character note first replaces all characters by these phases, at squared error $`O_E(L^{-1/4})`$ after scaling. That estimate uses bounded entries before scaling. When $`B_q^d`$ is bounded, expansion of the deterministic entries after scaling gives $`B_q^d+O_E(1/m+mt)`$. This proves (5).

In particular $`d_p=\lambda-1`$ on $`\mathcal P_q`$ gives $`B_q^d=\lambda B+O_{E,\lambda}(1/m)`$ for every fixed real $`\lambda`$. The resulting distribution in (17) of the character note converges to
```math
\frac{C_E}{\Omega_E}\delta_0+
                   \left(g_E\lambda^r R_E-\frac{C_E}{\Omega_E}\right)dx .
                                                                     \tag{7}
```
This uses the same $`U_q`$, the same $`Z_{ij}`$ and the actual modular symbols with all their Manin relations. It also applies to both integral kernels in (18)–(19) there by their uniform $`H^2`$ bound. The probability law has changed, which is why (7) does not settle the value for the original law.

## 3. The scale $`1/m`$ and the choice of sections

The upper bound in (3) shows that $`\max|d_p|=o(1/m)`$ cannot change the limit of the determinant. We now show that for allowed choices of sections a change of order $`1/m`$ can change that limit by an amount bounded away from zero, still with the $`O(t)`$ analytic error in (5). We construct a perturbation separately at each $`q`$, keeping exactly the same sections for the comparison of the two laws at that $`q`$.

Use the covers in [`rational.md`](rational.md) §4. For row $`i`$ the three possible divisors are
```math
(S-P_i)-(S),\qquad S=2P_i,4P_i,6P_i .
```
Their supports are pairwise disjoint, so we can choose disjoint open neighborhoods of the three supports in the real group and take the corresponding complements as compact sets. At every point there are then at least two admissible sections. The bounds used in (3) are uniform over them.

Fix all entries except $`(1,1)`$ and take two available choices there. For these choices let $`V_p^{(1)},V_p^{(2)}`$ be the valuation matrices of (3). With $`X=mbP_1`$,
```math
V_p^{(1)}-V_p^{(2)}
                  =\pm v_p(f(X))\,E_{11}
```
where $`f`$ is the ratio of the two rigidified sections, a rational function of degree two. The sign depends only on ordering. Uniformly over the finitely many ratios,
```math
\sum_p |v_p(f(X))|\log p
            \ \ge\ \log\operatorname{ht}(f(X))\gg_E m^2 .
```
Indeed any degree-two map is a fixed projective linear change of the $`x`$-coordinate of $`X-Q`$ over a finite extension, with $`2Q`$ equal to the sum of the poles in the group law. This follows by translating its complete linear system to $`|2O|`$. Consequently the absolute logarithmic height is $`2\widehat h(X-Q)+O_E(1)=2m^2b^2\widehat h(P_1)+O_E(m)`$, where $`\widehat h`$ denotes the usual Néron–Tate height. This estimate avoids a bound for the gcd of two sequences of point denominators.

Since $`(B^{-1})_{11}>0`$, by the triangle inequality at least one of the two choices gives
```math
\sum_p |\operatorname{tr}(B^{-1} V_p)|\log p
                                 \gg_E m^2 .                        \tag{8}
```
Use this choice at $`(1,1)`$. Set $`\sigma_p=\operatorname{sgn}\operatorname{tr}(B^{-1}V_p)`$, with zero sign at zero, and
```math
A_q=\frac1{bm^2}\sum_p\sigma_p V_p\log p,\qquad
                         d_p=\frac{\epsilon}{m}\sigma_p .
```
Then $`\|A_q\|\ll_E1`$ and $`\operatorname{tr}(B^{-1}A_q)\gg_E1`$. Hence
```math
\det B_q^d=\det(B-\epsilon A_q)
              =R_E\big(1-\epsilon\operatorname{tr}(B^{-1}A_q)\big)
                         +O_E(\epsilon^2)
                       \le R_E-c_E\epsilon                          \tag{9}
```
for all large $`q`$ and any fixed sufficiently small positive $`\epsilon`$, with $`c_E>0`$. The entries of $`B_q^d`$ need not be symmetric. The uniform Taylor bound uses only boundedness of $`A_q`$. One can pass to a subsequence on which $`A_q`$ converges. Along it the two determinant limits are distinct. The analytic limits are the same, with the same order of error in $`H^{-s}`$, by (5).

The relative changes here are relative to the coefficient $`t\log p`$ in the phase center. We claim no smallness in total variation of the resulting probability laws. In absolute terms the change of each phase argument is at most $`O_E(t m)=o(1)`$, since $`\log p=O_E(m^2)`$ on the support.

## 4. What fixed rational observations miss

One can impose $`m=n!`$ along a sequence with $`n\to\infty`$. Indeed each interval giving that value of $`m`$ contains arbitrarily large dyadic intervals as $`n`$ increases. For any fixed prime $`p`$, $`X_j=mbP_j\to O`$ in $`E(\mathbb Q_p)`$, since this compact totally disconnected group is profinite. For all the sections used in §3 the valuation formula of the rational note gives
```math
v_p w_{ij}=v_p d_{X_j-S}-v_p d_{X_j+P_i-S}
                            +v_p d_{P_i-S}-v_p d_S ,
```
where $`d_R`$ is the $`x`$-denominator in the convention $`x(R)=a_R/d_R^2`$. The valuation of $`d_R`$ is locally constant away from $`O`$, and all of $`S,S-P_i`$ are nonzero. Thus $`v_p w_{ij}=0`$ eventually, simultaneously for all the possible sections and all entries. In particular the perturbations in §§2–3 eventually avoid every prescribed finite set of primes.

For this sequence the following agreement is exact for each fixed character monomial at rational points, for all sufficiently large $`q`$ depending on the monomial. In row $`i`$ choose a fixed rational point $`Q_i\in G_i(\mathbb Q)`$, allowing a toric point. Then
```math
\mathbb E_q^d\prod_i\chi_i(Q_i)
                  =\mathbb E_q^0\prod_i\chi_i(Q_i).                 \tag{10}
```
Indeed the section average vanishes if any projected point $`\overline Q_i\in E(\mathbb Q)`$ is nonzero. A contribution would require
```math
\overline Q_i+\sum_j e_j mbP_j=O\bmod q,\qquad
                              |e_j|\le J .
```
The height is $`O_{E,Q_i}(1+m^2J^2)=o(\log q)`$, so equality would hold over $`\mathbb Q`$. This is impossible for large $`m`$, by projecting to the free lattice first and then considering torsion. If every $`Q_i`$ is toric, the product is $`\chi(c)`$ for a fixed rational $`c\ne0`$, and the exact Fourier coefficient in the proof of (5) differs by $`\rho(c)=1`$ eventually. This proves (10) for any fixed powers or finite products too, since they can be combined in each row.

If one inserts the same monomial into the analytic moment, any nonzero projected point still makes the average zero. In the toric case formula (6) for a fixed mode $`j\ne0`$ instead has the factor
```math
(|c|/(N|j|))^{i\theta}\rho(c)/\rho(N|j|)
```
in place of $`(N|j|)^{-i\theta}/\rho(N|j|)`$. This follows by replacing the total monomial by $`c`$ times the old one before extracting the integral terms, with fixed $`|c|`$ not affecting the support bounds. The same leading coefficient follows. These observations leave open tests involving points or exponents growing with the character sample.

## 5. A lower bound for products of augmentation differences

Take the two laws of §3 with $`d=0`$ and $`d=\epsilon\sigma/m`$, and use the same sections for both. Assume rank equality and finite Sha, and let
```math
X_q=\frac{\mathcal C_q}{q^3(bm)^r}
         = q^{-3}V_q^{\rm op}\Theta_q+
             \frac{g_E h_q}{q(bm)^r}\det(1-[[m]W_{ij}])
```
in the complex group ring of $`\mathcal G_q`$, where $`V_q^{\rm op}`$ is either of the positive integral operators in §8 of the character note. One can instead take $`U_q(1-\cos(2\pi x))`$ for $`q^{-3}V_q^{\rm op}`$. This $`X_q`$ is the same element under both laws. By (5), (9) and $`h_q/q\to1`$,
```math
\max_{\nu=0,d}|\mathbb E_q^\nu\chi_\bullet(X_q)|
                                       \gg_{E,\epsilon} t^r.        \tag{11}
```
Indeed the two analytic terms agree up to $`o(t^r)`$, while the two arithmetic terms differ by at least a positive constant times $`t^r`$. In particular (11) does not assume failure of the desired comparison under the original law.

Here is a cost for group elements that allows cancellation in the ordinary logarithm of a rational number. Give a toric reduction of a rational $`q`$-unit $`a`$ cost
```math
1+|\log|a||+m^{-1}\log\operatorname{ht}(a).
```
Give each $`Z_{ij}`$ and its inverse cost one. For $`x\in\mathcal G_q`$ let $`\ell_q(x)`$ be the infimum of the sum of costs over product representations, capped at $`1/t`$, also using this cap if there is no representation. Thus $`[m]W_{ij}`$ has cost $`O_E(m)`$ by (3). For either law,
```math
\|1-\chi_\bullet(x)\|_{2(r+1)}
                                \ll_{E,r,\epsilon}t\,\ell_q(x).     \tag{12}
```
To prove this it suffices to check the generators, since characters have modulus one, and the cap is immediate. For $`Z_{ij}`$ the squared second moment of the difference is $`2/(J+1)`$. Raising to the power $`2(r+1)`$ costs only a bounded extra factor pointwise compared to the square. For a rational unit of cost below the cap put $`h=\log\operatorname{ht}(a)`$. Then $`h<m/t=O(m^3)=o(L)`$. All its prime factors occur in the Fejér law with exponents below $`H`$, and the exact Fourier coefficient gives
```math
\mathbb E_q^\nu\left|\chi(a)-e^{it\log|a|}
                         \rho_\nu(a)\right|^2
                              \ll_g h^2/L^2+h/H ,
```
where $`\rho_0=1,\ \rho_d=\rho`$. We used even smoothness of $`\widehat g`$ at zero and $`\sum_p|v_p a|\log p\le2h`$. The $`1/(2r+2)`$-powers of $`J^{-1}`$ and of this last bound are $`O(t)`$ by the indicated choices of the scales. The deterministic phase differs from one by at most $`t(|\log|a||+2\epsilon h/m)`$. This proves (12).

For every finite identity
```math
X_q=\sum_j A_j\prod_{k=1}^{r+1}([x_{jk}]-1),
        \qquad A_j\in\mathbb C[\mathcal G_q],
```
we therefore have
```math
\boxed{\displaystyle
    \sum_j\max_{\nu=0,d}
          \|\chi_\bullet(A_j)\|_{L^2(\mathbb E_q^\nu)}
                \prod_{k=1}^{r+1}\ell_q(x_{jk})
                              \gg_{E,\epsilon} 1/t .}               \tag{13}
```
Apply Cauchy–Schwarz on $`A_j`$, then Hölder and (12) on the $`r+1`$ differences, and use (11). Thus a proof relying on a smaller cost uniformly for these two laws is impossible, irrespective of whether the expression comes from genuine Manin relations. The lower bound does not exclude cancellation between the summands or a proof that uses a special feature of the original phases. It also does not imply or refute the finite congruence (12) in the character note.
