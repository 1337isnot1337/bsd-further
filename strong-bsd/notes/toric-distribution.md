# A comparison entirely in the residue group

Work. This removes the choices of extensions of characters in [`character-holonomy.md`](character-holonomy.md). The toric entries come from the normalized Poincaré lifts and use the actual point count. They satisfy a small-relation exclusion on a density-one set of primes. Under Dedekind ERH this works for arbitrary subpower cutoffs. Without it we obtain the exclusion with a sufficiently slowly growing cutoff. Neither (12) of that note nor strong BSD is assumed in the limit calculation.

## 1. A symmetric matrix of residues

Retain $`W_{ij},b,h=h_q,C_q,J_q,\mathcal R_q^\circ`$ from the character note. Take
```math
v_{ij}=\operatorname{red}_q([2h^2]W_{ij})\in C_q.
```
Use multiplicative notation in $`C_q`$. Then
```math
v_{ij}=v_{ji},\qquad
     \det\nolimits_\otimes(v_{ij})
                       =2^r h^{2r-1}\mathcal R_q^\circ .           \tag{1}
```
For symmetry view the normalized lifts in the $`b`$-th power of the Poincaré fiber over $`(P_i,P_j)`$. Rigidified transposition takes one such lift to the other up to sign, by the metric normalization at finite places. The two operations of multiplication by $`h`$ on the reduced biextension, one for each variable, commute. Either order gives a torus value over $`(O,O)`$. After the first operation the other one is just $`h`$-th powering, by rigidification. Squaring removes the possible sign, proving symmetry.

For the tensor identity use the positively oriented basis $`U`$ and index $`I=h/\det U`$ of [`rational.md`](rational.md) (3). The matrix $`D=hU^{-1}`$ is integral since $`h`$ kills the reduced points. The reduced array of $`[h]W`$ is that of $`WU`$ multiplied in columns by $`D`$. Its determinant therefore equals $`h^{r-1}I\det_\otimes(\operatorname{red}_q(WU))`$. Multiplying each row by $`2h`$ proves (1), including the primary parts common to $`h`$ and $`q-1`$.

## 2. Small multiplicative relations

Write $`d'=r(r+1)/2`$ and $`v^e=\prod_{i\le j}v_{ij}^{e_{ij}}`$ for integral upper triangles. For $`B\ge2`$ call a prime exceptional if
```math
v^e=c\bmod q,\qquad 0<\|e\|_\infty\le B,\quad
             c\in\mathbb Q^\times,\quad \operatorname{ht}(c)\le B   \tag{2}
```
for any such $`e,c`$. The height is the maximum of the absolute numerator and denominator in lowest terms. At fixed $`B`$ the exceptional primes have density zero. Assuming Dedekind ERH, for **every** $`B=B(X)=X^{o(1)}`$, there are $`o(X/\log X)`$ exceptional primes in $`X<q\le 2X`$.

Here and below we use the residual 1-motive calculation and symmetric commutator action in [`order.md`](order.md) §2 and [`transfer.md`](transfer.md) §§2,4. We spell out the varying-prime argument since $`h`$ itself occurs in (2). At an auxiliary prime $`\ell>B`$ sufficiently large for those calculations, impose $`\ell\mid q-1`$. The singular event $`\ell\mid h`$ has conditional mass $`O_E(1/\ell)`$ in the finite Galois image. Otherwise in the notation of the transfer note (2) would give
```math
2\det(T-I)^2\sum_{i\le j}e_{ij}H_{ij}=z_c
                               \quad\text{in }\mathbb F_\ell .    \tag{3}
```
Indeed $`\lambda(\operatorname{red}_q([h]W_{ij}))=hH_{ij}`$ and $`h\equiv\det(T-I)`$. Here $`z_c`$ is the Kummer coordinate of $`c`$ in the same toric convention. With $`T`$, the elliptic translation blocks and $`z_c`$ fixed compatibly, the upper triangle of $`H`$ is uniform by the symmetric shifts. No independence between $`z_c`$ and those elliptic blocks is needed. As the coefficient vector is nonzero, the conditional mass of (3) is $`1/\ell`$. Including $`\ell\mid q-1`$, the singularity or equality event thus has mass $`O_E(\ell^{-2})`$ for each $`e,c`$.

For fixed $`B`$ apply ordinary Chebotarev to a finite block $`Y<\ell\le Z`$ with $`Y`$ sufficiently large. The events are invariant under conjugation because the toric coordinates on both sides scale together. An upper bound on the upper density in (2) is
```math
\prod_{Y<\ell\le Z}\left(1-\frac1{\ell-1}\right)
      +O_E\left(B^{d'+2}\sum_{\ell>Y}\ell^{-2}\right).
```
The product counts primes missing the entire block by Dirichlet's theorem. Send $`Z`$ to infinity and then $`Y`$ to infinity.

For the growing range assume Dedekind ERH. Put $`w=\log(2B)/\log X=o(1)`$, $`Y=X^{w^{1/2}}`$, $`Z=X^{w^{1/4}}`$. Thus $`Z=X^{o(1)}`$, $`B^{d'+2}/Y=o(1)`$, and $`\log Z/\log Y\to\infty`$. For each $`\ell,e,c`$ use the conjugacy-class estimate of §5 of the transfer note, allowing arbitrary conjugacy classes because $`\det(T-I)`$ can change on taking powers. The extension for one $`c`$ and one $`\ell`$ has degree $`\ell^{O_E(1)}=X^{o(1)}`$. It ramifies only at fixed primes and primes dividing $`\ell`$ or the numerator or denominator of $`c`$. The local different bound in §5 of [`order-uniform.md`](order-uniform.md) gives log discriminant $`X^{o(1)}`$. Hence for a fixed nonnegative smooth majorant of $`[1,2]`$ supported inside $`(1/2,3)`$, the log-weighted count of the event is
```math
O_E(X/\ell^2)+O_E(X^{1/2+o(1)}).
```
Summing over $`\ell,e,c`$ costs $`o(X)`$. Finally under the smooth prime weight the number of such $`\ell`$ dividing $`q-1`$ has mean $`\mu+o(1)`$ and variance at most $`\mu+o(1)`$, with $`\mu=\sum_{Y<\ell\le Z}1/(\ell-1)\to\infty`$. Apply the same estimate to the cyclotomic fields for individual primes and pairs, whose degrees and log discriminants are still $`X^{o(1)}`$. Chebyshev bounds the missing-block weight by $`o(X)`$, finishing the proof.

## 3. A positive law on the cyclic group alone

Take $`L\to\infty`$, with $`4L\le\log\log q`$, and suppose (2) fails for
```math
B=\exp(\exp(7L/2)).
```
Under Dedekind ERH one may use $`4L=\log\log q`$ on a set of primes of relative density one by §2. Without ERH take $`L`$ to be a sufficiently slowly increasing integer on dyadic intervals. For each fixed integer the exceptional proportion tends to zero. Increase the integer only when the exceptional proportion in every subsequent dyadic interval for that integer is below its reciprocal and the displayed size condition holds. The resulting exceptional set has relative density zero.

Use §1 of the character note for $`m,t,Y,H,J`$, for $`w_{ij}=|[m]W_{ij}-s_i(mbP_j)|`$ in toric coordinates **only for $`i\le j`$**, and reflect this triangle for the other entries. Thus the $`w_{ij}`$ are positive rationals with
```math
\log w_{ij}=-mbB_{ij}+O_E(1),\qquad
                        \log\operatorname{ht}(w_{ij})=O_E(m^2).
```
To avoid confusing $`B`$ with its subscripted namesake, $`B_{ij}`$ denotes a height pairing. Use the same density $`g`$ and $`\theta=t+u/L`$ as in the character note. Give a uniform even character $`\chi`$ of $`C_q`$ and the independent $`u`$ the joint weight
```math
\prod_{p\le Y} F_H(\chi(p);p^{i_{\rm c}\theta})
        \prod_{i\le j} F_J(\chi(v_{ij}^m/w_{ij});1).               \tag{4}
```
Let $`\mathbb E_q^*`$ denote this law. The imaginary unit is $`i_{\rm c}`$. We obtain
```math
\begin{aligned}
       &\mathbb E_q^* 1=1,\qquad
       D^*_{ij}=(1-\chi(v_{ij}^m))/(i_{\rm c} bmt),\qquad
                       \mathbb E_q^*|\det D^*-R_E|^2=o(1),\\
       &\left\|K\mapsto\frac{\mathbb E_q^*\chi(U_q(K)\Theta_q)}
                                     {(i_{\rm c}t)^r}
                     -\frac{C_E}{\Omega_E}(\delta_0-dx)(K)
                              \right\|_{H^{-s}}\ll_{E,g,s} t
                                       \qquad (s>3/2).             \tag{5}
 \end{aligned}
```
These two evaluations use only characters of the **same cyclic group**. All quantities in the probability weight can be defined without the real regulator, the leading coefficient or the order of Sha.

For the normalization, any monomial in (4) has argument $`v^{mf}c`$, $`\|f\|_\infty\le J`$, where the rational factor has log height
```math
O_E(HY\log(2Y)+Jm^2)=o(\log B).
```
Even-character orthogonality and §2 force $`f=0`$ and then the rational equality $`c=1`$, giving the constant term only. Inserting $`\chi(v_{ij}^m)`$ forces the corresponding $`f_{ij}=-1`$ and all other entries zero. The expectation is exactly
```math
\left(1-\frac1{J+1}\right)e^{i_{\rm c}t\log w_{ij}}
     \widehat g(\log w_{ij}/L)
       \prod_{p\mid w_{ij}}\left(1-\frac{|v_p(w_{ij})|}{H+1}\right).
```
The argument of §3 of the character note proves the first line of (5) using only these first moments, so reflection across the diagonal is harmless.

For the second line subtract the expectation using only the first product in (4). On the Fourier mode $`e_j`$, the terms with $`f\ne0`$ have additive coefficient
```math
2(-1)^r A_q\left(\frac{N|j|}{v^{mf}c}\right)
```
by (15) and its proof in the character note. This expression applies if $`q\nmid j`$, the other modes giving zero. When $`0<|j|\le B^{1/4}`$, its least signed argument $`n\bmod q`$ satisfies $`|n|>B^{1/4}`$. Otherwise $`v^{mf}=N|j|/(nc)\bmod q`$ contradicts §2 by the log-height bound. Thus (2) of [`symbols.md`](symbols.md) bounds each term by $`O_E(B^{-1/10})`$. There are at most
```math
(2H+1)^{\pi(Y)}(2J+1)^{d'}=\exp(O_E(L e^L))=B^{o(1)}
```
terms and their absolute weights are at most one. On all larger modes the same additive estimate gives $`O_E(1)`$ per term. After multiplication by $`t^{-r}=B^{o(1)}`$, the difference of the two distributions has $`H^{-s}`$-norm $`O_E(B^{-1/12})`$ for $`s>3/2`$, by summing the squared mode bounds. The first product alone gives (14) of the character note. This proves (5).

The same argument allows any **fixed** symmetric real matrix $`A`$ in place of the height matrix, if the centers are changed. For example replace each $`w_{ij}`$ by a power of 2 with exponent the nearest integer to $`-mb A_{ij}/\log 2`$. The first limit becomes $`\det A`$ and the second is unchanged. Thus the height sections in (4) matter essentially to the proposed comparison.

## 4. The integral cyclic comparison

Use $`V_q`$ from either construction in §8 of the character note. Set $`A_q'=(bm)^r(q+1)^r h^{2r-1}`$, and form in the rational group ring of $`C_q`$
```math
\mathcal D_q'= A_q' V_q\Theta_q
                         +g_E q^{3r+2}\det(1-[v_{ij}^m]).
```
Then
```math
\boxed{\displaystyle
     \lim\frac{\mathbb E_q^*\chi(\mathcal D_q')}
                      {q^{3r+2}(i_{\rm c} bmt)^r}
        =g_E R_E-C_E/\Omega_E,\qquad
      \text{(12) of the character note}\ \Longrightarrow\
                      D_0\mathcal D_q'\in J_q^{r+1}.}                \tag{6}
```
For the limit, $`A_q'q^3/(q^{3r+2}(bm)^r)\to1`$ by Hasse, and the interpolants of $`q^{-3}V_q`$ are bounded in $`H^2`$ with value zero at the origin and integral one. Apply (5). For the congruence use (1) and
```math
\det(1-[v_{ij}^m])\equiv
        (-m)^r 2^r h^{2r-1}\mathcal R_q^\circ
                                      \pmod{J_q^{r+1}}
```
with tensor products mapped into $`J_q^r/J_q^{r+1}`$. This quotient is killed by $`q-1`$, so $`q+1`$ acts by 2, $`q`$ acts by 1 and $`V_q`$ acts by 1. The two signs cancel as required. The factor $`(q+1)^r`$ implements the finite factor $`2^r`$ and has leading coefficient one at infinity.

The finite implication takes place in the original cyclic group ring, even at primes where passage to the larger extension group might lose augmentation information. No bound on the expectation in (6) follows from that implication alone. In fact the alternative centers at the end of §3 leave the entire element $`\mathcal D_q'`$ fixed.
