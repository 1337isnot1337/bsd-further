# An integral lift with the same Fricke symmetry

> [Check of the symbol identities](symbols-audit.md). An integral congruence does not control the real logarithm of a lift. The transfer result requires a fixed polynomial as the prime varies.

In this calculation the reduction keeps the **whole** modular-symbol element at the prime. The real evaluation converges locally uniformly as a function of a complex variable. Both use the ordinary group ring of positive rational numbers. The construction works in every positive rank and keeps track of the sign and the factorial at small primes.

Use the hypotheses, symbols and normalization of [`fricke.md`](fricke.md). In particular the analytic rank is $`r\ge1`$, $`D S(a/q)`$ is integral, $`c=N^{-1/2}`$, $`m=\lfloor qc\rfloor`$, and $`q`$ runs through sufficiently large primes away from $`N`$. Write
```math
U_q=\{u\in\mathbb Q_{>0}:v_q(u)=0\},\quad C_q=\mathbb F_q^\times,
 \quad I=\ker(\mathbb Z[U_q]\to\mathbb Z),\quad J=\ker(\mathbb Z[C_q]\to\mathbb Z)
```
for the groups and augmentation ideals. Let $`\rho`$ be reduction and $`\Phi_s([u])=u^s`$, using the real logarithm. Put
```math
\Theta_q=\sum_{a=1}^{q-1}D S(a/q)[a],\qquad
 G(s)=\Gamma(1+s)\cos(\pi s/2)
          \left(\frac{\sqrt N}{2\pi}\right)^s\frac{L(E,1+s)}{\Omega_E}.
```
Thus $`G(s)=(C_E/\Omega_E)s^r+O(s^{r+1})`$. Define the additive involution
```math
\iota_h[u]=[h/u],\qquad A=q^3,\qquad h=(A+1)/(A-N).
```
It preserves every augmentation power, being inversion followed by multiplication by a unit.

## 1. A symmetric difference

Take $`m<n\le m+q^2,\ q\nmid n`$ throughout. Set
```math
u_n=\frac{A(n-1)+n}{Am+1},\qquad
 v_n=\frac{A(n+1)+1}{Am+1},\qquad
 B_q=\sum_n D S(n/q)([u_n]-[v_n]),\qquad
 \mathcal B_q=(1+(-1)^r\iota_h)B_q .
```
Then
```math
\boxed{\rho(B_q)=q\Theta_q,\qquad \rho(\mathcal B_q)=2q\Theta_q,\qquad
 \Phi_s(\mathcal B_q)=-2D G(s)+O_{E,\epsilon}(q^{-1/4+\epsilon}) .}      \tag{1}
```
The error holds uniformly on $`|s|\le1/4`$. In particular all fixed Taylor coefficients satisfy the same estimate, with constants depending on the coefficient.

For the finite calculation, $`u_n,v_n`$ reduce to $`n,1`$, each nonzero class occurs $`q`$ times and the sum of the symbols is zero by the Hecke relation at positive rank. The cusp identity before (2) of [`symbols.md`](symbols.md), in the limit as $`Y\to\infty`$, gives
```math
S(a/q)=(-1)^r S(a'/q),\qquad a'\equiv-(Na)^{-1}\pmod q .
```
Indeed the term at height $`Y`$ tends to zero and that at height $`1/(Nq^2Y)`$ tends to the cusp value. Since $`\rho(h)=-1/N`$, the two summands have identical reduction.

For clarity, write $`J_E(s)=\int_c^\infty T(x)(x/c)^s\,dx/x`$ with the distribution $`T`$ from the Fricke note. We claim that
```math
\Phi_s(B_q)=-2DsJ_E(s)+O_{E,\epsilon}(q^{-1/4+\epsilon}).
                                                                    \tag{2}
```
For $`\sigma=\Re s`$, Taylor expansion gives uniformly
```math
u_n^s-v_n^s=(n/m)^s\left(-2s/n+O(n^{-2}+A^{-1})\right).
```
In the sum, $`n\gg_E q`$, $`n/m\ll_E q`$ and $`|S(n/q)|\ll_E\log q`$. Thus the error is $`O_E(q^{-3/4}\log q)`$. Replacing $`m`$ in the main term by $`qc`$ costs $`O_E(q^{-3/4}\log^2 q)`$ by the harmonic sum.

For the sampling step use $`w_s(x)=\mathbf1_{x>c}(x/c)^s/x`$. Its periodization after subtraction of constants as in §2 of the Fricke note has uniformly bounded variation, since $`w'_s(x)=O_E(x^{-7/4})`$ away from the endpoint for $`x>c`$. The tail after $`q`$ translates costs $`O_E(q^{-3/4}\log q)`$ against the discrete symbols, by summing the derivative bound. Changing the upper cutoff by $`m`$ terms costs the same. For the periodization $`W_s`$, replace it by its Fejér mean of order $`\lfloor q/2\rfloor`$. The grid average of the absolute error is $`O_E(q^{-1}\log q)`$ by the variation estimate in §5 of the Fricke note. Against $`T`$ the replacement costs $`O_{E,\epsilon}(q^{-1/2+\epsilon})`$ by $`\widehat W_s(j)\ll_E1/|j|`$, the linear Fejér weights and $`\widehat T(j)\ll_{E,\epsilon}|j|^{-1/2+\epsilon}`$ for $`j\ne0`$. On the remaining frequencies apply (2) of the modular-symbol note with coefficient sum $`O_E(\log q)`$. This proves (2).

Finally $`\Phi_s(\iota_h B_q)=h^s\Phi_{-s}(B_q)`$, with $`h^s=1+O_E(q^{-3})`$. Equation (2) of the Fricke note gives
```math
s\big(J_E(s)+(-1)^{r+1}J_E(-s)\big)=G(s),
```
which proves (1). The sign comes from subtracting the larger argument in the symmetric difference.

One may keep the factors $`q`$ in (1) when passing to positive augmentation quotients, where $`q`$ acts as 1. To get rid of the factor **in the full ring**, write $`B_q[K]`$ for the sum through $`m+qK`$. For $`K\asymp q`$, (2) and its proof still apply by truncating after $`K`$ translates. Put
```math
B_q^+=2B_q[(q+1)/2]-B_q[q],\qquad
 B_q^0=2B_q[(q-1)/2]-B_q[q-1].
```
Then $`\rho(B_q^+)=\Theta_q,\ \rho(B_q^0)=0`$, while both have the same limit (2). Thus using $`B_q^+`$ in both halves of (1) gives $`2\Theta_q`$ and exact involution symmetry. There is also a version with **no factor of two**. In both sums replace $`u_n`$ by $`(An+n)/(Am+1)`$, writing $`\widetilde B_q^+,\widetilde B_q^0`$ for the results. Now the interval in the difference has length one and the main term in (2) is halved. Consequently
```math
\mathcal A_q=\widetilde B_q^+ +(-1)^r\iota_h\widetilde B_q^0,
 \qquad
   \boxed{\rho(\mathcal A_q)=\Theta_q,\qquad
       \Phi_s(\mathcal A_q)=-D G(s)+O_{E,\epsilon}(q^{-1/4+\epsilon}).}   \tag{3}
```
This last version has the symmetry after taking the limit, with no assertion of exact symmetry in the rational group ring.

## 2. An integral construction in the prescribed power

The real Taylor coefficients of degree less than $`r`$ tend to zero in (3). Requiring the integral element to be in $`I^r`$ is stronger. The following lemma gives this property **if** $`\Theta_q\in J^r`$. It does not prove that hypothesis.

**Lemma.** Suppose $`B=\sum_i b_i[u_i]`$ has integral coefficients, $`\sum_i |b_i|\ll q^3`$, and all its rational arguments have numerators and denominators at most $`q^a`$ for a fixed positive integer $`a`$. Suppose $`\rho B\in J^r`$. There is a $`B^\sharp\in I^r`$ with $`\rho B^\sharp=\rho B`$ exactly, satisfying, on every fixed disk $`|s|\le R`$,
```math
\Phi_s(B^\sharp)=\Phi_s(B)-
       \sum_{j=0}^{r-1}\frac{s^j}{j!}\sum_i b_i\log^j u_i
                     +O_{a,r,R}(q^{-1}).                              \tag{4}
```
The norm given by the sum of the absolute coefficients, and all numerators and denominators on the support, are bounded by powers of $`q`$ depending only on $`a,r`$. The error constant also allows the implicit constant in the mass bound.

**Proof.** For $`r=1`$ take $`B^\sharp=B`$ since the augmentation vanishes. Otherwise put $`k=q^6`$. Subdivide each argument into $`k`$ steps. Use endpoints $`p_{i0}=1,\ p_{ik}=u_i`$, and round each intermediate $`u_i^{j/k}`$ to the nearest element of
```math
1+\frac{q}{q^{a+8}+1}\mathbb Z .
```
The rounded values are positive with relative error $`O(q^{-7})`$, and reduce to 1. The steps $`y_{ij}=p_{ij}/p_{i,j-1}`$ satisfy
```math
\prod_{j=1}^k y_{ij}=u_i,\qquad
  \lambda_{ij}:=\log y_{ij}=O_a(q^{-6}\log q).
```
In each word only its last step can have nontrivial reduction. Set
```math
F(T)=\sum_i b_i\prod_{j=1}^k\big(1+T([y_{ij}]-1)\big),\qquad
 B'=B-\sum_{j=0}^{r-1}[T^j]F(T).
```
Since $`F(1)=B`$, the remaining degrees show $`B'\in I^r`$ and $`\rho B'=0`$. The displayed short expression with degrees below $`r`$ shows the polynomial bounds. It only involves products of at most $`r-1`$ steps besides the original terms.

For fixed $`i`$ set $`a_j=y_{ij}^s-1`$. On the stated disk,
```math
\sum|a_j|\ll_{a,R}\log q,\quad
 \sum|a_j|^2\ll_{a,R}q^{-6}\log^2q,\quad
 \sum a_j=s\log u_i+O_{a,R}(q^{-6}\log^2q).
```
The elementary symmetric function of degree $`l`$, for $`1\le l<r`$, therefore equals
```math
(s\log u_i)^l/l!+O_{a,r,R}(q^{-6}\log^{l+1}q).
```
Indeed the terms with repeated indices in the $`l`$-th power for $`l\ge2`$ are bounded by $`\binom{l}{2}\sum |a_j|^2(\sum |a_j|)^{l-2}`$. Summing proves (4) for $`B'`$ up to the finite correction.

For that correction take a generator $`t`$ of $`C_q`$, put $`\Delta=[t]-1`$, and choose $`H=\sum H_a[a]`$ integral with $`\Delta^rH=\rho B`$, possible because $`J=(\Delta)`$. Normalize one coefficient of $`H`$ to zero by subtracting a multiple of the group sum. Each $`\Delta^jH`$ for $`j>0`$ has mean zero. For each $`0\le j<r`$ its maximum absolute coefficient is bounded by its range and hence by $`\|\Delta^{j+1}H\|_1`$ by taking successive differences around the cycle. Thus $`\|H\|_1\le(q-1)^r\|\rho B\|_1`$. With least positive representatives use
```math
z_a=1+\frac{a-1}{q^6+1},\qquad
             B^\sharp=B'+([z_t]-1)^r\sum_a H_a[z_a].
```
The added term has exactly the required reduction, lies in $`I^r`$, and evaluates to $`O_{r,R}(q^{3-4r})`$ since $`z_t^s-1=O_R(q^{-5})`$. This proves the lemma.

Apply (4) to $`\mathcal A_q`$ of (3) whenever $`\Theta_q\in J^r`$. Its mass is $`O_E(q^2\log q)`$, and Cauchy's estimate bounds all the subtracted coefficients by $`O_{E,\epsilon}(q^{-1/4+\epsilon})`$. This gives
```math
\mathcal A_q^\sharp\in I^r,\quad \rho\mathcal A_q^\sharp=\Theta_q,
       \quad \Phi_s(\mathcal A_q^\sharp)
                  =-D G(s)+O_{E,\epsilon}(q^{-1/4+\epsilon}).            \tag{5}
```
For an exactly symmetric version, apply the lemma to $`B_q^+`$ and then apply $`1+(-1)^r\iota_h`$. The two removed Taylor polynomials cancel up to $`O_{E,\epsilon}(q^{-1/4+\epsilon})`$ since $`h^s=1+O_E(q^{-3})`$, the coefficients of (2) are bounded and the lower coefficients of (1) are small. The result has reduction $`2\Theta_q`$ and real limit $`-2D G(s)`$.

## 3. Second-order vanishing, including the sign at two

Suppose $`r\ge2`$ is even. Choose a rational modular parametrization $`\phi:X_0(N)\to E`$ with $`\phi(\infty)=O`$ and pullback of the minimal differential $`c_\phi\,2\pi if(z)\,dz`$, $`c_\phi`$ a positive integer. One can multiply a parametrization to clear denominators. Take $`D=2c_\phi`$.

**Claim.** For every $`M\ge1`$ coprime to $`N`$,
```math
\Theta_M=\sum_{a\in(\mathbb Z/M)^\times} k_a[a]\in J_M^2,\qquad
   k_a=2c_\phi S(a/M),                                               \tag{6}
```
where $`J_M`$ is the integral augmentation ideal. For every such $`M`$, **each** coefficient at a fixed point of $`a\mapsto-(Na)^{-1}`$ is even.

Indeed $`F(0)=0`$, and every reduced $`a/M`$ above is equivalent to the zero cusp on $`X_0(N)`$. Thus $`c_\phi F(a/M)`$ belongs to the period lattice. In the connected case twice the real part of any lattice element lies in $`\Omega_E\mathbb Z`$. In the two-component case the lattice is rectangular, with real generator $`\Omega_E/2`$. This proves integrality in both cases.

For $`n\mid M`$, integrate the weight-two Hecke identity at the zero cusp to get
```math
\sum_{d\mid n}\sum_{b\bmod d} F(b/d)=a_n F(0)=0 .
```
The primitive has zero constant at $`i\infty`$, and differentiation of the transformed primitives gives the usual factors of the weight-two Hecke operator. Inverting over divisors first gives vanishing of the sum over all fractions of denominator $`M`$, then vanishing over the reduced fractions. Hence $`\sum k_a=0`$. Evenness in $`a`$ and the same cusp identity as in (1) give $`k_a=k_{-a}=k_{-(Na)^{-1}}`$, also for composite $`M`$. The cases $`M\le2`$ follow immediately.

For an abelian group $`C`$, its first augmentation quotient is $`C`$ by $`[a]-1\mapsto a`$. For $`M>2`$, choose representatives modulo global sign. Then $`\sum_{a/\pm} k_a=0`$ and the image of $`\Theta_M`$ is
```math
\prod_{a/\pm}(-a^2)^{k_a}
                  =\prod_{a/\pm}(Na^2)^{k_a}.
```
On these sign classes, $`a\mapsto-(Na)^{-1}`$ pairs mutually inverse factors. A fixed class satisfies $`Na^2=1`$ or $`Na^2=-1`$ modulo $`M`$, with the same sign at all factors. Call these plus and minus classes respectively. Only minus classes can affect the product.

For any minus class put
```math
u=(1+Na^2)/M,\qquad
    \gamma=\begin{pmatrix}u&a\\Na&M\end{pmatrix},\qquad
    \tau=(a+i/\sqrt N)/M.
```
The matrix $`\gamma`$ belongs to $`\Gamma_0(N)`$, and $`\gamma W_N`$ fixes $`\tau`$, where $`W_N z=-1/(Nz)`$. The primitive transformation formula
```math
F(\gamma W_N z)=F(a/M)-F(z)
```
gives $`F(a/M)=2F(\tau)`$. Thus $`\phi(\tau)\in E[2]`$.

Here one needs the field of definition of the cyclic subgroup as well as that of the source elliptic curve. Write $`\Lambda=\mathbb Z+\mathbb Z\tau`$. The endomorphism $`\alpha=NM\tau-Na=\sqrt{-N}`$ sends $`\tau`$ to $`Na\tau-u`$, and $`\alpha/N=M\tau-a`$. Hence its kernel is precisely the order $`N`$ subgroup generated by $`1/N`$. By the main theorem of complex multiplication $`H=\mathbb Q(\sqrt{-N},j(\tau))`$ is the ring class field of the endomorphism order of $`\Lambda`$. A model of $`\mathbb C/\Lambda`$ over $`H`$ has this endomorphism defined over $`H`$, since the differential scalar $`\sqrt{-N}`$ belongs to $`H`$ and determines an endomorphism in characteristic zero. The pair, and thus $`\phi(\tau)`$, is defined over $`H`$.

The primitive quadratic equation of $`\tau`$ comes from
```math
NM\tau^2-2Na\tau+u=0.
```
Since $`(N,u)=(M,a)=1`$, its content divides 2. Its discriminant after removing content is $`-4N`$ or $`-N`$. The latter requires $`N\equiv3\bmod4`$. For a given discriminant, the $`j`$-invariants form a single Galois orbit by the class polynomial theorem. The pairs with the prescribed kernel also form a single orbit, since an isomorphism after conjugation carries $`\alpha`$ to one of the two roots of $`X^2+N`$ in the endomorphism field and these have identical kernel.

For discriminant $`-4N`$ take the representative $`\tau_0=i/\sqrt N`$. It has the same kernel description and $`F(\tau_0)=0`$ by $`F(W_N z)=-F(z)`$. For discriminant $`-N`$ take $`\tau_1=(1+i/\sqrt N)/2`$, with primitive equation $`N\tau_1^2-N\tau_1+(1+N)/4=0`$. This is the case $`a=1,M=2`$ above. Since $`N`$ is odd, the Hecke identity at 2 and $`F(0)=0`$ give $`F(1/2)=0`$, so $`2F(\tau_1)=0`$ as well. The image under the rational map $`\phi`$ of each representative is the origin. Therefore $`\phi(\tau)=O`$ throughout both orbits, regardless of rational 2-torsion. In particular $`c_\phi F(a/M)`$ is twice a period, giving the required even coefficient and proving (6).

This argument kills every noncuspidal fixed point of the Fricke involution. Indeed a lift is fixed by $`\gamma W_N`$ for some $`\gamma=\left(\begin{smallmatrix}u&a\\Nb&M\end{smallmatrix}\right)\in\Gamma_0(N)`$. The discriminant of its fixed-point equation is $`N^2(a-b)^2-4N<0`$, so $`a=b`$ since $`N>4`$. Choosing signs to have $`M>0`$ gives the points just considered. One consequence is that the modular degree is even, since the fiber of a nonzero 2-torsion point consists of two-element Fricke orbits with equal multiplicities. Another is that the degree is at least the number of distinct noncuspidal Fricke fixed points. Neither consequence evaluates the leading coefficient.

**Odd prime powers.** When $`M`$ is an odd prime power, the half sum $`\sum_{a/\pm} k_a[\bar a]`$ in the group ring of $`C_M/\{\pm1\}`$ already belongs to the square of its augmentation ideal. In fact the product of each pair of inverted classes is $`\bar N^{-1}`$, where bars denote the sign quotient. Each minus-fixed class has even coefficient as proved above, so its repeated factors can likewise be paired. There is at most one plus-fixed class up to sign, since any two roots of $`Na^2=1`$ differ by sign at an odd prime power. Its coefficient is also even by the zero sum. Thus the entire product is $`\bar N^{-\sum_{a/\pm}k_a/2}=1`$. This argument allows negative exponents. Lift the half sum to any $`L\in J_M^2`$ by lifting expressions in augmentation differences. Then $`\Theta_M=(1+[-1])L`$ since the group sum on the kernel kills the ambiguity of the lift. In particular $`\Theta_M\equiv2L\bmod J_M^3`$.

## 4. A symmetric rank-two formula with no extra multiplier

At an odd prime in §3 choose integers $`b_a`$ satisfying
```math
b_a+b_{-(Na)^{-1}}=k_a,\qquad |b_a|\le |k_a|.
```
Use one representative of each two-cycle and half the coefficient at fixed points. Then $`\sum b_a=0`$. Define $`b_n'=b_{n\bmod q}`$ on the first period $`m<n\le m+q`$, and zero thereafter. Let
```math
x_n=\frac{An+n}{Am+1},\quad y_n=\frac{An+1}{Am+1},\qquad
   V_q=\sum_n \left(b_n'([x_n]-[v_n])
                   +(k_{n\bmod q}-b_n')([y_n]-[v_n])\right).
```
Then $`\rho(V_q)=\sum b_a[a]`$, using $`\sum b_a=0`$. Replacing $`y_n`$ by $`x_n`$ everywhere costs $`O_E(q^{-3/4}\log q)`$ in the real evaluation on the disk, since $`x_n/y_n=1+O(q^{-3})`$. The half-width version of (2) therefore applies. With $`Z_q=(1+\iota_h)V_q`$,
```math
\boxed{ Z_q\in I^2,\quad \iota_h Z_q=Z_q,\quad \rho Z_q=\Theta_q,\quad
      \Phi_s(Z_q)=-D G(s)+O_{E,\epsilon}(q^{-1/4+\epsilon}).}         \tag{7}
```
In fact, with $`\delta(x)=[x]-1`$, each pair has the exact factorization
```math
(1+\iota_h)([x]-[v])
        =[h/x]\,\delta(x/v)\delta(xv/h).                             \tag{8}
```
Thus (7) uses only the explicit linear functions and at most two terms per integer before reflection. In the finite group it gives
```math
\Theta_q\equiv\sum_a b_a\,\delta(a)\delta(-Na)\pmod {J^3}.
```
In the real evaluation each term (8) contributes $`\log(x/v)\log(xv/h)`$ to the coefficient of $`s^2`$. In rank two their weighted sum tends to $`-D C_E/\Omega_E`$. This applies in particular at conductor 389 with $`D=2`$ by the isogeny and Manin constant checks in [`finite-tests.md`](finite-tests.md). The original formula (7) holds also in higher even rank under the stated hypotheses, where its real coefficient of $`s^2`$ tends to zero.
