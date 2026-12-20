# Incidence over splitting fields and a Gaussian ratio for arbitrary-period torsors

Let $`E/\mathbb Q`$ be an elliptic curve. Use $`h=2\widehat h`$ with the absolute canonical height as in [`affine-residues.md`](affine-residues.md). Write $`r=\operatorname{rank}E(\mathbb Q)`$, $`d=|E(\mathbb Q)_{\rm tors}|`$, and $`R_E`$ for the determinant of the height pairing with squared length $`h`$ on the free group. Put
```math
V=\Omega_E\prod_p c_p,\qquad \Omega_E=\int_{E(\mathbb R)}|\omega_E|
```
for a rational minimal differential and the usual Tamagawa numbers. Write $`A=\mathrm{Ш}(E/\mathbb Q)`$. No finiteness of $`A`$ is required in the volume calculation.

For a finite extension $`K/\mathbb Q`$ let
```math
Y_K=\operatorname{Res}_{K/\mathbb Q} E_K,\qquad
        B_K=Y_K/E_{\rm diag},\qquad \pi:Y_K\to B_K .
```
Let $`q_K`$ be the quotient squared length on $`B_K(\mathbb Q)`$ defined in §2. The fiber $`X_b=\pi^{-1}(b)`$ is a genus-one curve. Let $`I_K(b)`$ be its adelic coarea obtained from the local split incidence residues in §1. Define
```math
\begin{split}
 D_K(t)&=\sum_{b\in B_K(\mathbb Q)}e^{-2t q_K(b)} I_K(b),\\
 N_{K,m}(t)&=\frac1{m^{r+2}}
   \sum_{\substack{P,P'\in E(K)\\{}[m](P-P')\in E(\mathbb Q)}}
                   e^{-t(h(P)+h(P'))}.
 \end{split}                                                        \tag{1}
```
Both sums converge for $`t>0`$. The field $`K_m`$ specified in §3 uses just $`E,m`$ and ramification data. Its definition needs neither a list of torsors nor their orders.

**Volume identities.** For each fixed $`t>0`$, along $`m=n!`$ with $`n\ge2`$,
```math
\boxed{\displaystyle
       \lim_{n\to\infty}\left(\frac{t}{\pi}\right)^r
             \frac{N_{K_m,m}(t)}{D_{K_m}(t)}
                  =\frac{d^2}{R_E V |A|}.}                        \tag{2}
```
The right side means zero for infinite $`A`$. For finite $`A`$, once $`mA=0`$, the relative error is nonnegative and $`O_E(\exp(-c_E m^2/t))`$ for $`m^2/t\ge1`$ with some $`c_E>0`$. No estimates for the ranks or regulators over $`K_m`$ are required. There is also a fixed-scale formula without division grids in the numerator. With $`\Theta(t,a)`$ the rational Gaussian translated by $`a`$ on the real Mordell–Weil torus $`T_E`$, and probability Haar measure there,
```math
\boxed{\displaystyle
          \inf_K \frac{N_{K,1}(t)}{D_K(t)}
                =\frac1{V|A|}\int_{T_E}\Theta(t,a)^2\,da .}        \tag{3}
```

When ranks agree and $`A`$ is finite, strong BSD asserts that (2) equals $`1/C_E`$, where $`C_E`$ is the leading Taylor coefficient of $`L(E,s)`$ at $`1`$. Section 6 compares (3) to the quotient of the three analytic residues. Its independent identification with that quotient remains open.

## 1. Two involutions through the inverse torsor

Choose $`T\ne0`$ in $`E(K)`$. For positive rational rank take $`T\in E(\mathbb Q)`$. The two pencils $`2[0]`$ and $`[0]+[T]`$ embed $`E_K`$ as a smooth bidegree $`(2,2)`$ curve. Indeed their involutions are $`P\mapsto-P`$ and $`P\mapsto T-P`$. They cannot identify the same distinct pair of points or have a common ramification point, so their product separates points and tangent vectors. On $`Y_K`$ the two coordinatewise involutions carry the fiber labeled $`b`$ to those labeled $`-b`$ and $`\pi T-b`$, respectively. Composed in this order they carry $`X_b`$ to $`X_{b+\pi T}`$ by translation by $`T`$. If $`T`$ is rational both interchange $`X_b`$ and $`X_{-b}`$, and their composition is translation by $`T`$ on $`X_b`$. This is the point operation in (7)–(8) of [`incidence-braid.md`](incidence-braid.md) on the product of split incidence curves. There is no requirement of a rational degree-two class on $`X_b`$. If $`E(\mathbb Q)=0`$, the fields of §3 still supply $`T`$ over $`K`$, and $`\pi T`$ translates between labels of the same torsor class. For (3) we can restrict to fields admitting $`T`$, or define the coarea on every field using the invariant measure in (4) below.

Choose a single equation $`F`$ of the split model over $`K`$ and write $`\omega_F=\operatorname{Res}(dv\wedge dw/F)=u_F\omega_E`$ on that model, $`u_F\in K^\times`$, using affine coordinates in the two pencils. The expression is a regular nonvanishing differential by adjunction. At every completion $`K_w`$ use absolute values normalized by the residue cardinality at finite places, the ordinary real absolute value and the squared modulus at complex places. For a differential the corresponding local measures in a coordinate $`z`$ are induced by unit-volume integers at finite places, $`dz`$ at real places and $`2\,d\Re z\,d\Im z`$ at complex places.

At finite places the leading face of the local three-reflection weight gives $`|\omega_F|_w`$ by (11) in [`incidence-bad.md`](incidence-bad.md). If $`F`$ has to be scaled to an integral equation locally, restore the measure for $`F`$ by multiplying the residue for $`cF`$ by $`|c|_w`$. Equivalently one uses the leading series $`\sum_{l\ge0}\mathbf1_{v_w(F)\ge l}C^l`$ for an integral model and multiplies by $`1-C/q_w`$ at $`C=q_w`$, where $`q_w`$ is the residue cardinality. The residue calculation itself follows by taking $`F`$ as one local coordinate near its zeros.

For completeness the construction of this leading face with the three equations in §§1–7 of that note extends to finite extensions of $`\mathbb Q_p`$. Use a uniformizer $`\varpi`$, $`\lambda=1/q_w`$, and an additive character of conductor the local integers. The lattice and Fourier calculations use the index $`q_w`$ at each step. For residue size greater than two, evaluation at three distinct residue parameters gives integral interpolation, and every nonconstant affine image modulo a uniformizer power has at least three elements. For residue size two, a quadratic $`f(t)`$ over the local field taking integral values on the integers has the form
```math
a+bt+c(t^2-t)/\varpi
                  \qquad(a,b,c\ \text{integral}).
```
Indeed subtract the affine interpolation at $`0,1`$ and evaluate at $`\varpi`$. Thus the exceptional case again has both nonconstant coefficients of valuation $`-1`$ in the ordinary power basis, and the infinity-chart valuation in §4 of that note is unchanged. The sign test in §3 is pure depth one or two in the ball coordinate. If $`c`$ is a unit, translation by $`\varpi`$ reverses the sign, since
$`((t+\varpi)^2-(t+\varpi)-(t^2-t))/\varpi\equiv-1\bmod\varpi`$.
Otherwise the nonconstant sign is affine modulo $`\varpi`$. The remaining orbit and derivative arguments use only discrete valuations, smoothness on the generic fiber and integral quadratic remainders.

At infinity take the normal residue of $`|F|_w^{s-1}`$ on unit representatives against the projective angular measures. In an affine chart use $`dz/(1+z^2)`$ over $`\mathbb R`$ and $`2\,d\Re z\,d\Im z/(1+|z|^2)^2`$ over $`\mathbb C`$. Multiplication by $`s/2`$ at a real place or $`s/(2\pi)`$ at a complex place and passage to $`s\to0^+`$ gives $`|\omega_F|_w`$. In fact the unit-representative factors at $`s=0`$ cancel the two angular denominators. The normal integrals in $`F`$ have residues $`2`$ and $`2\pi`$ by one-dimensional integration and polar coordinates, respectively. This uses only the normal residue and the algebraic point transformations at complex places.

Choose an integral basis of $`K`$ and the rational invariant top form $`\omega_Y`$ on $`Y_K`$ given at the origin by the determinant in that basis in the tangent coordinate dual to $`\omega_E`$. At a rational place $`v`$,
```math
\prod_{w\mid v}|\omega_F|_w
       =s_v |\omega_Y|_v,\qquad
       s_v=\left(\prod_{w\mid v}|u_F|_w\right)
       \begin{cases}
          1,&v<\infty,\\
          \sqrt{|\Delta_K|},&v=\infty .
       \end{cases}                                                 \tag{4}
```
For finite $`v`$ the integral basis identifies the two unit lattices, both of volume one in the specified coordinates. At infinity the determinant of the real coordinate embedding of the integral basis has absolute value $`2^{-r_2}\sqrt{|\Delta_K|}`$, with $`r_2`$ complex places, and each complex measure contributes a factor two. In particular $`\prod_v s_v=\sqrt{|\Delta_K|}`$ by the product formula.

Choose the rational invariant form $`\omega_B`$ on $`B_K`$ by $`\omega_Y=\omega_E\otimes\omega_B`$ in the determinant sequence of tangent spaces. Define the local coarea $`I_v(b)`$ as the density of the pushforward under $`\pi`$ of $`s_v^{-1}\prod_{w\mid v}|\omega_F|_w`$ relative to $`|\omega_B|_v`$, at $`b`$. The image of $`Y_K(\mathbb Q_v)`$ is an open and closed subgroup by smoothness of $`\pi`$ and compactness. On it the density is constant by translation, equal to $`\int_{E(\mathbb Q_v)}|\omega_E|_v`$ by local product coordinates of the submersion and the determinant sequence. Outside the image it is zero. Equivalently it is the limit of the ratio of the mass above a shrinking neighborhood of $`b`$ to the $`\omega_B`$-volume of that neighborhood.

With the convergence factors for the one-dimensional fiber this gives
```math
\begin{split}
 I_K(b)&=I_\infty(b)\prod_p \bigl(L_p(E,1) I_p(b)\bigr)\\
       &=V\,\mathbf1_{\{b\in\pi Y_K(\mathbb Q_v)\ \text{for all }v\}} .
 \end{split}                                                        \tag{5}
```
The finite local volume is $`c_p L_p(E,1)^{-1}`$ on the image by the minimal differential computation in (12) of the bad-prime note. At good unramified places the quotient extends to an abelian scheme quotient by the diagonal elliptic scheme. Every residue fiber has a point by Lang's theorem over finite fields, and smooth lifting gives surjectivity on local points. Thus (5) entails only finitely many nontrivial factors for fixed $`K`$.

## 2. The quotient lattice and the trace torus

Let $`n_K=[K:\mathbb Q]`$, $`M=E(\mathbb Q)/E(\mathbb Q)_{\rm tors}`$, $`W=M\otimes\mathbb R`$, and $`T_E=W/M`$. Embed $`W`$ in $`W_K=E(K)\otimes\mathbb R`$ with its absolute height inner product. The orthogonal projection to $`W`$ is
```math
p_0(P)=\operatorname{Tr}_{K/\mathbb Q}(P)/n_K
```
in the real vector space. Indeed the height pairing is invariant under field embeddings and pairing against a rational point commutes with this average.

The exact sequence of abelian varieties and Shapiro's lemma give
```math
B_K(\mathbb Q)/\pi E(K)
     \simeq\ker\bigl(H^1(\mathbb Q,E)\longrightarrow H^1(K,E)\bigr).
```
The connecting class of $`b`$ is the class of the torsor $`X_b`$, using $`\sigma P-P`$ at a geometric lift $`P`$. The kernel is killed by $`n_K`$ by restriction and corestriction. It is finite by finite generation of $`B_K(\mathbb Q)`$. Write
```math
\Lambda=\pi E(K),\qquad
 \Lambda_{\rm loc}=\{b\in B_K(\mathbb Q): b\in\pi Y_K(\mathbb Q_v)
                                      \text{ for all }v\}.
```
It follows that
```math
\Lambda_{\rm loc}/\Lambda
       \simeq A_K:=\ker(A\to\mathrm{Ш}(E/K)).                            \tag{6}
```
Thus every globally trivialized class in $`A_K`$, of any period, occurs as an actual incidence fiber, with the same local coarea (5).

The quotient $`W_K/W`$ identifies with $`B_K(\mathbb Q)\otimes\mathbb R`$. Endow it with the quotient squared length $`q_K`$, characterized by
```math
q_K(\pi P)= h(P)-\|p_0(P)\|^2.
```
This determines the value on all rational labels by finite index. It is positive definite modulo torsion. For $`b=\pi P\in\Lambda`$ write $`\alpha(b)=p_0(P)\bmod M`$. This homomorphism to $`T_E`$ is independent of the lift. It takes values in $`(1/n_K)M/M`$.

For a subgroup or coset $`U\subseteq B_K(\mathbb Q)`$ put
```math
Z_U(t)=\sum_{b\in U} e^{-2t q_K(b)},\qquad
        \mu_{K,t}=Z_\Lambda(t)^{-1}
           \sum_{b\in\Lambda}e^{-2t q_K(b)}\delta_{\alpha(b)} .
```
This notation counts every torsion point separately. We need three elementary facts.

1. For any label $`b'`$, $`Z_{b'+\Lambda}(t)\le Z_\Lambda(t)`$, with equality if $`b'`$ is torsion. After factoring out the common multiplicity $`|\Lambda_{\rm tors}|`$, this is Gaussian Poisson summation on the free lattice. All dual coefficients are positive, and the shift multiplies them by phases.
2. All Fourier coefficients of the probability $`\mu_{K,t}`$ are real and nonnegative. A character of $`T_E`$ gives a character on $`\Lambda`$. If nontrivial on the torsion subgroup its sum is zero. Otherwise Gaussian Poisson summation expresses the twisted sum as a positive constant times a sum of positive Gaussians on a translate of the dual lattice.
3. The measure is invariant under $`\alpha(\Lambda_{\rm tors})`$, by translating the summation variable by torsion.

Consequently
```math
1\le \frac{D_K(t)}{V Z_\Lambda(t)}
             =\frac{Z_{\Lambda_{\rm loc}}(t)}{Z_\Lambda(t)}
             \le |A_K| .                                           \tag{7}
```
The lower bound improves whenever torsion labels realize more cosets in (6).

## 3. A finite field containing every degree-$`m`$ contact scheme

For $`m\ge2`$ let $`F_m=\mathbb Q(E[m])`$. Let $`S`$ consist of all finite places of $`F_m`$ over primes dividing $`mN_E`$, where $`N_E`$ is the conductor. Set
```math
U_m=\{a\in F_m^\times:v(a)\in m\mathbb Z\text{ for all finite }v\notin S\}
                                      /F_m^{\times m},
 \qquad K_m=F_m\bigl(\sqrt[m]{a}:[a]\in U_m\bigr).
```
This is finite. Sending $`a`$ to the $`S`$-ideal whose $`m`$-th power is $`(a)`$ off $`S`$ gives a map into the $`m`$-torsion of the $`S`$-class group, with kernel represented by $`S`$-units modulo $`m`$-th powers. Both groups are finite. The Weil pairing gives $`\mu_m\subset F_m`$.

For every $`\xi\in\operatorname{Sel}_m(E)`$, restriction to $`F_m`$ gives a homomorphism to $`E[m]`$ unramified outside $`S`$. Indeed at good places away from $`m`$ the local Kummer condition is unramified. Under a choice $`E[m]\simeq\mu_m^2`$ over $`F_m`$, both Kummer classes are in $`U_m`$, since outside $`S`$ unramified Kummer classes have valuation divisible by $`m`$. Thus each Selmer class restricts to zero in $`H^1(K_m,E[m])`$. In particular $`E(K_m)`$ contains the full inverse image under $`[m]`$ of every rational point.

We need an additional fact about the actual rational labels. For every $`a\in A[m]`$ there is a torsion label $`b\in B_{K_m}[m](\mathbb Q)`$ with $`X_b`$ of class $`a`$. In fact, choose a Selmer lift $`\xi`$. The diagonal quotient on $`m`$-torsion gives the exact sequence
```math
0\to E[m]\to Y_{K_m}[m]\to B_{K_m}[m]\to0.
```
Surjectivity follows by subtracting from any geometric lift an $`m`$-division point of its $`m`$-fold multiple in the diagonal. Under Shapiro the map on $`H^1`$ induced by the first arrow is restriction to $`K_m`$. Thus $`\xi`$ is the boundary of such a $`b`$. Passing to the sequence of abelian varieties gives the desired class $`a`$. The torsor of lifts inside $`Y_{K_m}[m]`$ is the contact scheme of the fiber for this Selmer class. Indeed using one of these lifts as origin gives the invariant degree-$`m`$ class $`m[0]`$ on the fiber, descending because the fiber has points everywhere locally. All such lifts are its contact points.

These torsion labels give the lower bound
```math
|A[m]|\le \frac{D_K(t)}{V Z_\Lambda(t)}
                    \le |A_K|\le |A| \qquad(K\supseteq K_m),        \tag{8}
```
by the first fact in §2, since the restriction argument remains valid after further extension. If $`mA=0`$ equality holds throughout. The same inequality with $`|A[m]|`$ is useful without knowing any exponent of $`A`$.

There is a second source of torsion independent of these labels. Whenever $`K\supseteq K_m`$, one has
```math
|\Lambda[m]|=m^{r+2},\qquad
             \alpha(\Lambda[m])=(1/m)M/M.                          \tag{9}
```
For the count, $`\Lambda[m]`$ is $`\{P\in E(K):[m]P\in E(\mathbb Q)\}/E(\mathbb Q)`$. Its map by multiplication by $`m`$ onto $`E(\mathbb Q)/mE(\mathbb Q)`$ has kernel $`E[m]/E(\mathbb Q)[m]`$. The sizes are $`m^r|E(\mathbb Q)[m]|`$ and $`m^2/|E(\mathbb Q)[m]|`$. For the second assertion $`p_0(P)=[m]P/m`$ in the real space whenever $`[m]P`$ is rational. This gives the complete division grid. With $`m=1`$, (9) holds over every $`K`$.

## 4. Exact Gaussian averaging

Let $`M^*`$ denote the dual lattice in $`W`$ for the height pairing, and $`\mathbf e(z)=e^{2\pi i z}`$. On $`T_E`$ let
```math
\Theta(t,a)=d\sum_{P\in M}\exp(-t\|P+a\|^2),\qquad
 c(t)=\frac{d}{\sqrt{R_E}}\left(\frac{\pi}{t}\right)^{r/2}.
```
The choice of representative of $`a`$ is immaterial. Let $`\Theta_m`$ be the average over translates by the complete $`m`$-division grid. Poisson summation gives
```math
\Theta_m(t,a)
      =c(t)\sum_{\nu\in mM^*}
       e^{-\pi^2\|\nu\|^2/t}\mathbf e(\langle\nu,a\rangle).         \tag{10}
```
In particular $`\Theta_1=\Theta`$ and the series converge absolutely and uniformly.

The rational Gaussian mass above $`b\in\Lambda`$ is exactly
$`e^{-t q_K(b)}\Theta(t,\alpha(b))`$, since the lifts form one translate of $`E(\mathbb Q)`$. In the pair sum (1) the two labels differ by $`\Lambda[m]`$, so their quotient lengths coincide. For $`K\supseteq K_m`$, or any $`K`$ if $`m=1`$, (9) and translation invariance under torsion give
```math
\begin{split}
 \frac{N_{K,m}(t)}{Z_\Lambda(t)}
         &=\int_{T_E}\Theta(t,a)\Theta_m(t,a)\,d\mu_{K,t}(a)\\
         &=\int_{T_E}\Theta_m(t,a)^2\,d\mu_{K,t}(a).              \tag{11}
 \end{split}
```
In the second equality average the first factor over the grid while the second is invariant. This is an integral on the real torus of trace components of $`E(K)`$. It involves all heights on the quotient and all conjugates in the trace.

There is also a direct torus integral over the large Mordell–Weil group. Let $`\widehat\Lambda`$ be the compact group of unitary characters of $`E(K)/E(\mathbb Q)`$, with probability Haar measure including its finite components. Put
```math
\theta_{Y,t}(\chi)=
              \sum_{P\in E(K)}e^{-t h(P)}\chi(\pi P).
```
For every $`m\ge1`$ and $`K`$, even before imposing (9), one has
```math
\begin{split}
     m^{r+2}N_{K,m}(t)
         &=\int_{\widehat\Lambda}|\theta_{Y,t}(\chi^m)|^2\,d\chi,\\
     D_K(t)/V&=
        \frac{1}{|F_K|}\sum_{\psi\in\widehat F_K}
             \sum_{b\in B_K(\mathbb Q)}e^{-2t q_K(b)}\psi(\operatorname{loc}b),
 \end{split}                                                       \tag{11a}
```
where $`F_K=\prod_v B_K(\mathbb Q_v)/\pi Y_K(\mathbb Q_v)`$ and $`\operatorname{loc}`$ is the map to these local quotients. The product is finite by the open-image and good-place calculations in §1. Expanding the square in the first line and integrating gives the condition $`m\pi(P-P')=0`$. In the second line the finite average restricts the sum to $`\Lambda_{\rm loc}`$. Absolute Gaussian convergence justifies both exchanges. Thus the numerator is an integrated square on the character torus over $`K`$, and the denominator uses only the quotient height and local conditions.

All Fourier coefficients of $`\Theta_m^2`$ are nonnegative by (10), and all those of $`\mu_{K,t}`$ are nonnegative by §2. Hence
```math
1\le\sum_{\nu\in mM^*}e^{-2\pi^2\|\nu\|^2/t}
 \le \frac{N_{K,m}(t)}{c(t)^2 Z_\Lambda(t)}
 \le\left(\sum_{\nu\in mM^*}e^{-\pi^2\|\nu\|^2/t}\right)^2 .        \tag{12}
```
The middle lower bound keeps just the constant coefficient. The upper bound uses the maximum in (10). For $`m^2/t\ge1`$ the last expression differs from one by $`O_E(e^{-c_E m^2/t})`$, by separating the shortest nonzero dual length in the convergent Gaussian sum. For rank zero take both bounds equal to one.

Combining (8) and (12) proves (2) with its stated error if $`A`$ is finite. In general $`A`$ is torsion since every torsor is split by a finite extension. Hence $`|A[n!]|`$ increases to $`|A|`$, allowing infinity. The same two inequalities prove (2) in that case. Any choice of extensions containing the indicated $`K_m`$ works. No uniform estimate in the ambient Mordell–Weil lattice is implicit in this limit.

## 5. The exact infimum at fixed scale

Write $`da`$ for probability Haar measure on $`T_E`$. For $`m=1`$, (7), (11) and the Fourier lower bound in (12) give for every $`K`$
```math
\frac{N_{K,1}(t)}{D_K(t)}
             \ge \frac{\int_{T_E}\Theta(t,a)^2\,da}{V |A_K|}.
                                                                    \tag{13}
```
For sharpness use the fields $`K_j`$ of §3 with $`j=n!`$, still taking $`m=1`$ in the numerator. By (9) and torsion invariance, $`\mu_{K_j,t}`$ is invariant by the entire $`j`$-division grid. Thus its Fourier coefficients vanish outside $`jM^*`$. The absolute summability of the Fourier series of $`\Theta(t,\cdot)^2`$ implies
```math
\int\Theta(t,a)^2\,d\mu_{K_j,t}(a)
                   \longrightarrow \int \Theta(t,a)^2\,da .
```
In fact the difference is $`O_{E,t}(\exp(-c_{E,t}j^2))`$, by completing the square in the convolution of the two Gaussian coefficient sequences in (10). The shifted Gaussian sum left after completing the square is at most its unshifted sum. Now (8) squeezes the denominator, proving (3) for finite and infinite $`A`$. One may restrict the infimum to any cofinal set of extensions since the same estimates hold for every field containing $`K_j`$.

One further version retains a fixed $`K`$. As $`t\downarrow0`$, ordinary Poisson summation on the finitely many translates of $`\Lambda`$ in $`\Lambda_{\rm loc}`$ gives
```math
\frac{D_K(t)}{V Z_\Lambda(t)}=|A_K|+O_K(e^{-c_K/t}).
```
The multiplicity from the torsion subgroup of $`\Lambda`$ is the same on each coset. Using (12) with $`m=1`$ therefore gives
```math
\lim_{t\downarrow0}
        (t/\pi)^r\,\frac{N_{K,1}(t)}{D_K(t)}
                   =\frac{d^2}{R_E V|A_K|}.                       \tag{14}
```
The uniform argument proving (3) avoids taking a joint shrinking-scale and growing-field limit in this estimate.

## 6. Local alternating products and the analytic quotient

We compare to (5)–(6) of [`affine-residues.md`](affine-residues.md) using $`t=2u`$. For a finite prime define
```math
J_p(u)=\prod_{n\ge1}
        \frac{L_p(E,1+2nu)}{L_p(E,1+(2n-1)u)} .
```
These factors are positive for real $`u>0`$. They are genuine relative factors over $`K`$. Indeed the diagonal exact sequence gives
```math
L_p(Y_K,s)=L_p(E,s)L_p(B_K,s)
                        =\prod_{w\mid p}L_w(E_K,s).
```
For the first equality one may split the rational Tate modules using $`n_K^{-1}\operatorname{Tr}`$, so taking inertia invariants is legitimate also at bad primes. For the second use the induced Tate module of the restriction of scalars. For each $`w`$ the inertia invariants are the direct sum of the residue-degree-many copies of the local inertia invariants at $`w`$, cycled by Frobenius, with the full cycle acting by the local Frobenius. This gives the indicated Euler factor. Thus $`J_p(u)=J_{Y_K,p}(u)/J_{B_K,p}(u)`$ with the same alternating convention.

Put $`a_{p,l}=\sum_j(\alpha_{p,j}/p)^l`$ for the local roots given by $`L_p(E,s)=\prod_j(1-\alpha_{p,j}p^{-s})^{-1}`$. Since $`|\alpha_{p,j}|\le\sqrt p`$, summation of the geometric series gives
```math
\log J_p(u)^2=-2\sum_{l\ge1}
                    \frac{a_{p,l}}{l(1+p^{lu})},\qquad
          J_p(u)^2\longrightarrow L_p(E,1)^{-1}.                  \tag{15}
```
In particular the actual finite local coarea on a soluble fiber equals $`\lim_{u\downarrow0}c_p J_p(u)^2`$. Define a new local density by multiplying the raw coarea $`I_p(b)`$ by $`L_p(E,1)J_p(u)^2`$. This gives $`c_p J_p(u)^2`$ times the same lift indicator. Use the archimedean coarea unchanged. At $`u>1/2`$, the product of these new densities converges absolutely on the locally soluble locus by (15). The corresponding denominator in (1) at $`t=2u`$ is
```math
D_K^{(u)}(2u)=V J_{\rm all}(u)^2 Z_{\Lambda_{\rm loc}}(2u),
       \qquad
       J_{\rm all}(u)=\prod_{n\ge1}
         \frac{L(E,1+2nu)}{L(E,1+(2n-1)u)}.                       \tag{16}
```
No additional convergence factors occur in this new density. At $`u\le1/2`$ use the expression on the right, wherever finite, for the continuation of the scalar multiplier. This distinction matters since (15) is a prime-by-prime limit. Under the elliptic RH input of the affine residues note, $`J_{\rm all}(u)`$ is finite and positive throughout the positive real axis. Its tail converges locally normally there by absolute Euler convergence at sufficiently large arguments.

For every such $`u`$, (3) gives the exact formula
```math
\boxed{\displaystyle
  \inf_K\frac{N_{K,1}(2u)}{D_K^{(u)}(2u)}
   =\frac{\int_{T_E}\Theta(2u,a)^2\,da}{V |A| J_{\rm all}(u)^2}.}    \tag{17}
```
This comparison removes the Gaussian on the large quotient lattice. The remaining torus factor can alternatively be written as
```math
\int_{T_E}\Theta(t,a)^2\,da
                    =\frac{d}{\sqrt{R_E}}\left(\frac{\pi}{2t}\right)^{r/2}
                          \Theta(t/2,0).
```
Indeed unfold one sum into the whole real height space and complete the square in the other. For a finite omitted set $`S`$ as in the affine residues note, write $`\ell_S(u)=\prod_{p\in S}J_p(u)^2`$. With the notation $`T,N,R,\kappa,e,\Theta_1`$ of (5) there, put
```math
\mathcal Q(u)=\ell_S(u)\frac{\kappa^3}{2e^3}\frac{T(u)^2}{N(u)R(u)}
        =\frac{J_{\rm all}(u)^2}{\Theta_1(u,0)\Theta_1(u/2,u/2)} .
```
This includes the exact local correction, tending to the $`\ell_S`$ of (6) there. Therefore
```math
\mathcal Q(u)\inf_K\frac{N_{K,1}(2u)}{D_K^{(u)}(2u)}
    =\frac1{V|A|}
        \frac{\int_{T_E}\Theta(2u,a)^2\,da}
             {\Theta_1(u,0)\Theta_1(u/2,u/2)}.                    \tag{18}
```
The rightmost fraction tends to one by (10) and the height asymptotic in §3 of the affine residues note. The two original projective heights used there differ from $`h=2\widehat h`$ by $`O(1+\sqrt h)`$, which does not affect the rescaled Gaussian integral.

Under rank equality, elliptic RH and finiteness of $`A`$, the half-step asymptotic in [`half-step.md`](half-step.md) gives
```math
J_{\rm all}(u)^2\sim C_E^{-1}
                                      \left(\frac{\pi}{2u}\right)^r .
```
Hence the limit of (17) is $`C_E d^2/(R_E V |A|)`$. The desired conclusion is that this limit equals one. The finite-place identity (15), the coarea calculation (5) and the exact infimum (3) do not supply that conclusion. In particular replacing all the factors in (16) by their individual limits is unjustified. Equation (18) retains the full comparison required between the analytically continued product and the rational incidence-pair Gaussian.
