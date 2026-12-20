# Unconditional cutoffs in the cyclic comparison

Calculation. Notation and rank hypotheses are those of [`toric-distribution.md`](toric-distribution.md). Write $`i=\sqrt{-1}`$, $`C_E=L^{(r)}(E,1)/r!`$, $`d'=r(r+1)/2`$. The density statements below use no Riemann hypothesis.

1. In (2) of the toric note one may take every $`B=(\log X)^{o(1)}`$ on $`X<q\le 2X`$.
2. With the original weight (4) and integral test unchanged, (5) and (6) hold on a density-one set with $`e^L=o(\log\log X)`$, $`L\to\infty`$ chosen per dyadic interval.
3. A different positive weight and a different nonnegative integral test of augmentation $`q^3`$ give the same comparison (6) on a density-one set for every $`L\to\infty`$ with $`L=(\log X)^{o(1)}`$, including $`L=\frac14\log\log q`$. Here only that integral comparison is claimed, without the full distribution assertion of (5).

## 1. A list of relations

For $`X<q\le2X`$, prescribe a list of $`R`$ pairs $`(e,c)`$ as in (2) of the toric note with nonzero integral upper triangle $`e`$ and nonzero rational $`c`$. Allow the list to vary with $`X`$, requiring
```math
2+R+\max_{(e,c)}\bigl(\|e\|_\infty+\log\operatorname{ht}(c)\bigr)
                           =(\log X)^{o(1)}.                     \tag{1}
```
Then $`o(X/\log X)`$ primes satisfy any listed $`v^e=c\bmod q`$. This gives assertion 1 immediately by listing $`O(B^{d'+2})`$ possibilities.

Use the finite Galois image of §2 of the toric note, adjoining radicals for one $`c`$ at a time. Let $`D`$ be fixed large enough that the degree $`n`$ of this Galois field is at most $`\ell^D`$ for every large auxiliary prime $`\ell`$. Put
```math
Z=(\log X)^{1/(10D)},\qquad
 A=M\log\log X,
```
where $`M\ge2`$ is the left side of (1). Then $`R/A=o(1)`$, $`A>M`$ eventually and $`\log A/\log Z\to0`$. For each $`A<\ell\le Z`$, the image proportion satisfying $`\ell\mid q-1`$ together with either singularity or (3) of the toric note for the given pair is $`O_E(\ell^{-2})`$. This uses the symmetric shifts there, since $`e`$ remains nonzero modulo $`\ell`$. We bound that conjugacy-stable event as a union of classes.

Here we use the classical unconditional effective Chebotarev theorem of Lagarias and Odlyzko in its small-degree range. For one class $`C_0`$ of the group $`G`$, when $`\log x\gg n(\log|\Delta|)^2`$, it gives an upper bound
```math
\pi_{C_0}(x)\ \ll\
    \frac{|C_0|}{|G|}\operatorname{Li}(x)
       + x\exp\!\left(-c_0\sqrt{\log x/n}\right)
```
with absolute constants. The possible exceptional real zero costs at most another main term since its logarithmic integral comes with the same class proportion. In our application $`n\le(\log X)^{1/10}`$. Ramification occurs only in the fixed support and at primes dividing $`\ell`$ or the numerator or denominator of $`c`$. The different bound $`e_p-1+e_pv_p(e_p)`$, for ramification index $`e_p`$, gives
```math
\log|\Delta|\ll_E n(\log(2n)+\log\ell+\log\operatorname{ht}(c))
                           \le(\log X)^{1/10+o(1)}.
```
Thus the required range holds with room to spare. Summing at $`x=2X`$ over at most $`n`$ classes for each pair and prime costs
```math
\ll_E \frac{X}{\log X}R\sum_{\ell>A}\ell^{-2}
           + X(\log X)^{O_E(1)}\exp(-c_1(\log X)^{9/20})
          =o(X/\log X).
```
All primes in the interval are outside the ramified support for large $`X`$.

It remains to count $`q`$ missing the block, so that no $`A<\ell\le Z`$ divides $`q-1`$. The product $`P`$ of the block has $`\log P=O(Z)=o(\log X)`$. Exactly $`\varphi(P)\prod_{A<\ell\le Z}(1-1/(\ell-1))`$ of the unit classes avoid 1 at every factor. Brun–Titchmarsh at modulus $`P`$, summed over these classes, gives
```math
\ll \frac X{\log X}\prod_{A<\ell\le Z}(1-1/(\ell-1))
 \ll \frac X{\log X}\frac{\log A}{\log Z}=o(X/\log X)
```
by Mertens' theorem. Together the bounds give a relative exceptional proportion
```math
O_E\left(\frac{\log M+\log\log\log X}{\log\log X}\right).
```
This proves the exclusion claim under (1).

## 2. Keeping the original law

Let $`Y=e^L=o(\log\log X)`$ increase to infinity. Fix a sufficiently large constant $`K`$ and take $`T=\exp(KY)`$. The monomials of the weight (4) in the toric note are $`\chi(v^{mf}c_0)`$. There are at most
```math
(2H+1)^{\pi(Y)}(2J+1)^{d'}\le\exp(C_E'Y)
```
of them by $`\pi(Y)\ll Y/\log Y`$, and $`\log\operatorname{ht}(c_0)\ll_E Y^3+Jm^2`$ by $`\sum_{p\le Y}\log p\ll Y`$. Choose $`K>20(C_E'+1)`$. For each monomial list

* $`e=m(f+f_0)`$ with $`f_0=0`$ or one upper-triangle coordinate vector, $`c=\pm c_0^{-1}`$,
* $`e=mf`$, $`c=N|j|/(n c_0)`$ for $`1\le |j|,|n|\le T`$.

Skip $`e=0`$. Their number is $`\exp(O_E(Y))=(\log X)^{o(1)}`$, and (1) holds. Sections are chosen once for each dyadic interval. Outside a relative density-zero set the first list gives precisely the orthogonality for normalization and the first moments in (5). Rational-only equalities lift to $`\mathbb Q`$ by their log heights. The second list implies that every additive argument for $`f\ne0`$ and $`1\le |j|\le T`$ has least signed representative larger than $`T`$ in absolute value. By (2) of [`symbols.md`](symbols.md) each such coefficient is $`O_E(T^{-1/3}+q^{-1/5})`$. For $`|j|>T`$ the uniform $`O_E(1)`$ bound suffices. Thus the difference from the prime weight alone in $`H^{-s}`$, $`s>3/2`$, is at most
```math
O_{E,s}\left(t^{-r}e^{C_E'Y}
                 (T^{-1/3}+q^{-1/5}+T^{1/2-s})\right)=o(t).
```
The rest of (5) and (6) follows unchanged. One example is $`L=\log\log\log X-\log\log\log\log X`$. The proof concerns only the rational numbers used in these tests and makes no exclusion claim for every rational up to their maximum height.

## 3. A short positive law and a reciprocal test

Allow $`L\to\infty`$ with $`\sup_{X<q\le2X}L(q)=(\log X)^{o(1)}`$, defining $`t=L^{-1/(8r)}`$, $`m=\lfloor L^{1/(16r)}\rfloor`$, $`J=\lceil L^2\rceil`$, and taking the reflected $`w_{ij}>0`$ of §3 of the toric note. Only the real values of these rationals are used. Write $`s_{ij}=w_{ij}^{it}`$. Give a uniform even character the nonnegative weight
```math
\prod_{i\le j} F_J(\chi(v_{ij}^m);s_{ij}).
                                                                  \tag{2}
```
Write $`\mathbb E^\dagger`$ for expectation with this weight. Choose $`D_1=100(d'+r+1)`$. By §1 we may exclude every relation of (2) in the toric note for $`B=L^{D_1}`$ on a density-one set. For variable $`L`$ use the supremum in the interval. Work on this set below.

Orthogonality then gives exact mean one, since the nonconstant terms would require $`v^{mf}=\pm1`$ for $`0<\|f\|_\infty\le J`$. In the same way
```math
\mathbb E^\dagger\chi(v_{ij}^m)=\left(1-\frac1{J+1}\right)s_{ij}.
```
Hence $`\mathbb E^\dagger|\chi(v_{ij}^m)-s_{ij}|^2=2/(J+1)`$. Using $`\log w_{ij}=-mbB_{ij}+O_E(1)`$, the matrix $`D^*`$ in (5) of the toric note satisfies
```math
\mathbb E^\dagger|\det D^*-R_E|^2
   \ll_E \frac{1}{J(mt)^{2r}}+(1/m+mt)^2=o(1).                   \tag{3}
```

Write $`Q=\sqrt N/(2\pi)`$, $`W_r`$ as in [`symbols.md`](symbols.md), $`M_0=\lfloor L\rfloor`$, and use the real group-ring element
```math
F=\frac1q\sum_{a\in C_q}
       \left(2\sum_{n\le M_0} W_r(n/Q)\cos(2\pi n a^{-1}/q)\right)[a].
```
The inverse is a residue inverse. The coefficients are $`O_E(1/q)`$ by exponential decay. For every torus element $`\rho`$, uniform even-character orthogonality gives exactly
```math
\mathbb E_{\rm unif}\chi([\rho]F\Theta_q)
                  =4\sum_{n\le M_0} W_r(n/Q) A_q(n\rho),           \tag{4}
```
since for symbol index $`b'`$ the two surviving $`a`$'s have $`a^{-1}=\pm\rho b'`$, and the symbol is even. At $`\rho=1`$, (1) of the symbols note gives $`C_E/\Omega_E+O_E(e^{-c_E L}+q^{-1/5})`$ with $`c_E>0`$, using the uniform bound on $`A_q`$ for the tail. At $`\rho=v^{mf}`$, $`0<\|f\|_\infty\le J+r`$, every $`n\rho`$ has least signed representative of magnitude $`>B^{1/2}`$. Otherwise $`\rho`$ equals that representative divided by $`n`$ modulo $`q`$, a forbidden relation. Thus (4) is $`O_E(B^{-1/6}+q^{-1/5})`$.

Put $`v=v_{11}^m`$, $`s_0=s_{11}`$, $`\Delta=-\log w_{11}=mbB_{11}+O_E(1)>0`$ for large $`L`$. The first basis point is nontorsion, so $`\Delta\asymp_E m`$. For each $`0\le k\le r`$, in the expansion of (2) against $`\chi([v]^k F\Theta_q)`$ just one frequency has zero net exponent, with coefficient $`(1-k/(J+1))s_0^k`$. All other frequencies have the bound just proved. Summing with binomial signs,
```math
\mathbb E^\dagger\chi((1-[v])^r F\Theta_q)
    =(1-s_0)^r C_E/\Omega_E+
      O_E\!\left(J^{-1}+e^{-c_E L}+(2J+1)^{d'}(B^{-1/6}+q^{-1/5})\right).
                                                                  \tag{5}
```
The error is $`o((t\Delta)^r)`$, and $`(1-s_0)/(it\Delta)\to1`$.

## 4. Nonnegative integral coefficients and the congruence

Start with the real probability element
```math
P_q=\frac1{q-1}\sum_{a\in C_q}[a]
                       -\Delta^{-r}(1-[v])^r F .
```
Its augmentation is one. The subtracted coefficients are $`O_E(1/(q\Delta^r))=o(1/q)`$, so all coefficients are positive for large $`q`$. Round each coefficient of $`q^3P_q`$ down, then add one to as many distinct coefficients as needed to restore augmentation $`q^3`$. Denote the result by $`V_q^\dagger`$. This is a nonnegative integral element and
$`\|q^{-3}V_q^\dagger-P_q\|_1\le q^{-2}`$.
The uniform term in $`P_q`$ kills $`\Theta_q`$ by positive analytic rank. The rounding costs $`O_E(q^{-1}\log q)`$ in expectation by the cusp bound $`\|\Theta_q\|_1\ll_E q\log q`$. Therefore (5) gives
```math
\frac{\mathbb E^\dagger\chi(V_q^\dagger\Theta_q)}
           {q^3(it)^r}\longrightarrow -C_E/\Omega_E.
```
Define
```math
\mathcal D_q^\dagger=(bm)^r(q+1)^rh_q^{2r-1}V_q^\dagger\Theta_q
                +g_E q^{3r+2}\det(1-[v_{ij}^m]).
```
With the same finiteness hypothesis for $`g_E`$ as in the toric note, by (3) and Hasse,
```math
\frac{\mathbb E^\dagger\chi(\mathcal D_q^\dagger)}
                   {q^{3r+2}(ibmt)^r}
       \longrightarrow g_E R_E-C_E/\Omega_E.
```
Under (12) of [`character-holonomy.md`](character-holonomy.md) one still has
$`D_0\mathcal D_q^\dagger\in J_q^{r+1}`$, since the finite calculation uses only the augmentation of $`V_q^\dagger`$. All coefficients in the new test use only $`N,r,q`$, the chosen points, sections and integer parameters. The reciprocal cosine sum implements the approximate functional equation before testing the finite congruence. Proving that this normalized expectation vanishes remains open.
