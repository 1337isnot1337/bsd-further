# Sparse deletions preserving the character tests and positivity

Working note. We use the finite Sha, rank and elliptic RH hypotheses of [`asymptotic.md`](asymptotic.md). The arithmetic argument uses [`adelic.md`](adelic.md), §§2 and 6, and finite duality as in [`divisibility.md`](divisibility.md), §1. The new estimates concern the **squared triangular weight** of [`collision.md`](collision.md). A sparse change in the set of primes can change the limiting constant while preserving the reduction kernels for every cutoff and the sign of the derivative of that weight. This gives an obstruction for proofs uniform in the set of primes. The comparison at the original prime cutoff remains open.

## 1. Statement

Fix an elliptic curve over $`\mathbb Q`$ of rank $`r>0`$. Write $`C=L^{(r)}(E,1)/r!`$, $`\kappa=e^{\gamma-3/2}`$, $`x_{p,j}=j\log p`$ and
```math
c_{p,j}=\frac{A(p^j)}{jp^j},\qquad
 W(t)=\sum_{p,j}c_{p,j}(1-x_{p,j}/t)_+^2 .
```
Here $`j\ge1`$ and $`A(p^j)`$ is the Frobenius trace at a good prime and $`a_p^j`$ at a bad prime. The function $`U(t)`$ in §1 of the collision note includes $`\exp(-W(t))`$ and the archimedean corrections specified there. Use the same corrections throughout. We have
```math
U(t)=\frac{(\kappa t)^r}{C}\exp(-\Delta(t)),\qquad
 \Delta(t)=2\int_t^\infty G(v)\,\frac{dv}{v^3},\qquad
 G(v)=2\sum_{\nu>0}\frac{1-\cos(\nu v)}{\nu^2}.
```
Positive ordinates are counted with multiplicity.

For every real $`\lambda`$, there exists a **single** set $`\mathcal D`$ of good primes, avoiding any prescribed finite set, with $`O_{E,\lambda}(\log X)`$ elements up to $`X`$. Constants may also depend on the prescribed exclusions. Delete all powers of these primes from $`W`$, obtaining $`U_{\mathcal D}`$ in place of $`U`$. Put
```math
F(t)=\log(U_{\mathcal D}(t)/U(t))
     =\sum_{p\in\mathcal D,j\ge1}c_{p,j}(1-x_{p,j}/t)_+^2 .
```
The following hold simultaneously.

* At every real cutoff $`X`$, the primes retained up to $`X`$ give exactly the original simultaneous reduction kernel on $`E(\mathbb Q)`$ and the original Selmer reduction kernels at **every** integer level. They preserve the groups $`\mathrm{Ш}(E)\cap nJ`$ inside $`\mathrm{Ш}(E)`$ and the normalized counts $`|J[n]|/|B[n]|`$ of the divisibility note.
* For every $`t>0`$ one has $`t(\log U_{\mathcal D})'(t)>0`$. For all sufficiently large $`t`$ one even has $`(\log(U_{\mathcal D}/t^r))'(t)>0`$.
* At infinity one has
```math
\boxed{\displaystyle
 F(t)=\lambda+O\!\left(\frac{\log(2t)}{t^2}e^{-t/2}\right),\qquad
 tF'(t)=O\!\left(\frac{\log(2t)}t e^{-t/2}\right).
 } \tag{1}
```
In particular $`U_{\mathcal D}(t)\sim e^\lambda(\kappa t)^r/C`$.

The second monotonicity assertion uses a separate lower bound for $`G`$, proved in §2. The first assertion about derivatives uses $`r>0`$.

## 2. An inequality for the unmodified spectrum

For every sufficiently large $`t`$ we have
```math
G(t)\gg_E t^2e^{-t/2}.                    \tag{2}
```
The proof here permits $`r=0`$. For $`0<h<t`$ write $`\nabla_h^2 G(t)=G(t+h)+G(t-h)-2G(t)`$. The cosine series gives
```math
0\le 2G(h)-\nabla_h^2G(t)
     =4\sum_{\nu>0}\frac{(1-\cos(\nu h))(1-\cos(\nu t))}{\nu^2}
     \le 4G(t).
```
We use the explicit formula in §1 of the asymptotic note in the form
```math
G(t)=-\sum_{p,j}\frac{A(p^j)\log p}{p^j}(t-x_{p,j})_+
            -\tfrac r2 t^2-at+D(t),\qquad
 D(t)=\sum_{m\ge1}\frac{1-e^{-mt}}{m^2},
 \quad a=\gamma-\log\left(\frac{\sqrt{N_E}}{2\pi}\right).
```
At $`0<h<\log 2`$ the prime sum is empty. Since $`D'(h)=-\log(1-e^{-h})`$, we obtain $`G(h)=h\log(1/h)+O_E(h)`$.

Choose $`h=\epsilon t e^{-t/2}`$ with fixed $`0<\epsilon<1`$. A prime-power term in the second difference is supported on $`|x_{p,j}-t|\le h`$ and has absolute value $`O(h e^{-t/2}\log p)`$ by Hasse. The interval $`[e^{t-h},e^{t+h}]`$ has length $`Y\asymp h e^t`$ with $`\log Y\ge t/3`$ for large $`t`$. The Brun–Titchmarsh bound for primes in an interval, with modulus one, gives $`\sum_{p\ \mathrm{in\ interval}}\log p\ll Y`$. For $`j\ge2`$ count integers between $`e^{(t-h)/j}`$ and $`e^{(t+h)/j}`$. Their number for each exponent is $`O(1+h e^{t/j}/j)`$. Summing up to $`j\le(t+h)/\log 2`$ gives $`O(t)`$, using the $`j=2`$ bound separately. Thus $`\sum_{p,j\ge2}\log p`$ in the interval is $`O(t^2)`$. The polynomial and $`D`$ terms in the difference are $`O_E(h^2)`$. Consequently
```math
|\nabla_h^2G(t)|\ll_E h^2e^{t/2}+h t^2 e^{-t/2}+h^2.
```
The implied constant is independent of $`\epsilon`$ for $`t`$ sufficiently large depending on $`\epsilon`$. The first term is $`\epsilon^2 t^2 e^{-t/2}`$, while $`2G(h)\sim\epsilon t^2e^{-t/2}`$. Fix $`\epsilon`$ small enough and use the upper bound $`4G(t)`$ to prove (2).

## 3. Checking every level of the arithmetic kernels

Write $`M=E(\mathbb Q)`$, $`d=|M_{\rm tors}|`$ and $`h_E=|\mathrm{Ш}(E)|`$. For a finite set $`S`$ of good primes let $`B_S=\prod_{p\in S}E(\mathbb F_p)`$ and $`D_p=E(\mathbb F_p)^\vee`$ with $`\mathbb Q/\mathbb Z`$-valued characters. Denote the reduction kernels by
```math
M_S=\ker(M\to B_S),\qquad
 K_n(S)=\ker(\operatorname{Sel}_n(E)\to B_S/nB_S).
```
The latter map uses the local Kummer representative and reduction. Let $`J_S`$ be the relaxed torsor group of [`volume.md`](volume.md), §1.

We recall the determining set $`\mathcal P`$ of §6 of the adelic note. Process good primes in increasing order. For each prime power $`q`$ dividing the exponent of $`D_p`$ consider the dual of local evaluation
```math
f_{p,q}:D_p[q]\longrightarrow\operatorname{Sel}_q(E)^\vee.
```
Select $`p`$ if for some such $`q`$ the image is not contained in the subgroup generated by the images of $`f_{v,q}`$ at earlier selected primes $`v`$. In the latter subgroup all earlier selected primes are allowed, even if $`q`$ does not divide their local exponents.

For clarity, the number selected up to $`X`$ is $`o_E(X/\log X)`$. Indeed §2 of the adelic note gives
$`\log L_X=o_E(X)`$ for $`L_X=\operatorname{lcm}_{p\le X,\ p\ {\rm good}}|D_p|`$.
Every selected prime witnesses a strict increase for a prime power $`q=\ell^j`$ dividing $`L_X`$. There are at most $`rj+\log_\ell(dh_E)`$ strict increases for this $`q`$, by Kummer exactness. For $`\ell\le\sqrt{2X}`$ the sum over these prime powers is $`O_E(\sqrt X\log^2 X)`$, since $`q\le2X`$ for large $`X`$. For larger $`\ell`$ only $`j=1`$ is possible and there are at most $`2\log L_X/\log X`$ such prime divisors. This proves the assertion. We will delete only primes outside $`\mathcal P`$.

Fix $`X`$, let $`S`$ contain every good prime up to $`X`$, with none above $`X`$, and let $`S'`$ be any subset containing $`\mathcal P\cap S`$. For $`p\in S\setminus S'`$, every $`\eta\in D_p`$ of prime-power order $`q`$ admits a relation
```math
f_{p,q}(\eta)+\sum_{v\in\mathcal P,\ v<p}
                                f_{v,q}(\eta_v)=0,\qquad \eta_v\in D_v[q].
                                                               \tag{3}
```
If $`P\in M_{S'}`$, evaluate (3) on its global Kummer class at level $`q`$. This gives $`\eta(P\bmod p)=0`$. The prime-power order characters together separate points, so $`P\in M_S`$.

For a composite level $`n`$ and $`\xi\in K_n(S')`$, take any prime-power order character $`\eta\in D_p[n]`$ of order $`q>1`$. The coefficient map $`[n/q]:E[n]\to E[q]`$ sends $`\xi`$ to $`\operatorname{Sel}_q(E)`$. For a local representative $`P_v`$, the induced representative is $`P_v`$ modulo $`q E(\mathbb Q_v)`$, since multiplying an $`n`$-division point of $`P_v`$ by $`n/q`$ gives a $`q`$-division point. Its reduction vanishes modulo $`q`$ at the retained primes. Applying (3) now shows $`\eta(P_p\bmod p)=0`$. These characters separate $`E(\mathbb F_p)/n E(\mathbb F_p)`$, giving
```math
M_{S'}=M_S,\qquad K_n(S')=K_n(S)
```
for all $`n`$, including prime powers by the same proof and trivially at $`n=1`$ for $`K_n`$. This does not require injectivity of reduction on local Kummer quotients when $`p\mid n`$.

For each cyclic prime-power generator of $`D_p`$, finite duality lifts the tuple in (3) to a torsor of order dividing $`q`$. Its localization at $`p`$ has exact order $`q`$, so the lift does too. Choosing such lifts for a direct cyclic decomposition gives a subgroup $`H_p\simeq D_p`$ in $`J_S`$ with other localizations confined to earlier selected primes. These subgroups split the coordinate projections onto the omitted primes, giving
```math
J_S=J_{S'}\oplus\bigoplus_{p\in S\setminus S'}H_p .
```
Since $`\mathrm{Ш}(E)\subseteq J_{S'}`$, this proves the remaining assertions about intersections and normalized counts in §1. In particular the **unnormalized** relaxed torsor groups may change.

## 4. Matching three moments by prime selection

Use the column $`v(y)=(1,y,y^2)^t`$. We will arrange absolute convergence of the three sums in
```math
\sum_{p\in\mathcal D}\sum_{j\ge1} c_{p,j}\,v(x_{p,j})
                =(\lambda,0,0)^t .                            \tag{4}
```
In fact $`\mathcal D`$ will have a bounded number of primes in every unit interval of $`\log p`$, with the bound permitted to depend on the construction. Finitely many large initial selections pose no problem. The exclusions in this section may include any additional fixed set of relative prime density zero.

**Available vectors.** In a block $`\log p\in[z,z+\eta]`$ with fixed $`0<\eta<1`$, Sato–Tate, including its CM case, supplies $`\gg_{E,\eta}e^z/z`$ eligible primes with $`a_p>\sqrt p`$ and the same order with $`a_p<-\sqrt p`$ for all sufficiently large $`z`$. Removing the density-zero exclusions, including $`\mathcal P`$, preserves these lower bounds. For either sign the first weight $`c_{p,1}=a_p/p`$ has absolute value comparable to $`e^{-z/2}`$.

In coordinates $`y=(x-b)/L`$, $`L\ge1`$, put
```math
w_p^{b,L}=\sum_{j\ge1}c_{p,j}v((x_{p,j}-b)/L).
```
We use blocks with $`b\ge0`$, $`z\ge b`$ and $`(z-b)/L`$ bounded. Uniformly there,
```math
\frac{w_p^{b,L}}{|c_{p,1}|}
   =\operatorname{sgn}(a_p)v((z-b)/L)
                      +O(\eta/L+(1+z)^2e^{-z/2}).
                                                               \tag{5}
```
Indeed the first term moves by $`O(\eta/L)`$, and the sum for $`j\ge2`$ before division is $`O((1+z)^2e^{-z})`$ by $`|c_{p,j}|\le2p^{-j/2}/j`$. Both the signs and the **whole** prime-power contributions are thus accounted for.

**Fractional choices and rounding.** Fix three distinct centers in the $`y`$ coordinate, with both signs available in each block. At the limiting centers the six signed vectors $`\pm v(y_i)`$ span a convex hull containing a ball about zero, by the Vandermonde determinant. For sufficiently small fixed $`\eta`$ and large starting blocks, the same holds with a common positive ball radius for the six vectors obtained by summing the actual $`w_p^{b,L}`$ in each signed block and dividing by the sum of $`|c_{p,1}|`$ there. This follows from (5), since every unit linear functional still has a positive maximum bounded away from zero. A target of norm $`a`$ can therefore be represented by nonnegative coefficients of total size $`O(a)`$ on these six vectors. Provided each block has available $`\sum |c_{p,1}|`$ greater than this bound, taking a common fraction within each signed block gives numbers $`0\le u_p\le1`$ realizing the exact target and satisfying $`\sum u_p |c_{p,1}|\ll a`$.

Minimize this last linear cost among all fractional choices with the same three exact moments, taking an extreme point of the compact feasible polytope. At most three variables are strictly between zero and one. Otherwise a nonzero dependence among their columns permits variation in both signs with fixed moments, contradicting extremality. Round these variables down. The cost does not increase, and the residual in the chosen coordinates is at most three times the largest norm in (5) **before** division by $`|c_{p,1}|`$.

**First selection.** Let $`T`$ be a sufficiently large fixed integer. Work in coordinates $`b=0,L=T`$, with log blocks starting at $`T/2,2T/3,5T/6`$. The target in (4) is still $`(\lambda,0,0)^t`$. The available masses tend to infinity. The preceding choice and rounding costs $`O(|\lambda|)`$ in the sum of absolute first weights, with residual $`O(e^{-T/4})`$ in these coordinates.

**Successive corrections.** Use $`k=T,T+3,T+6,\ldots`$, with $`b=k,L=1`$ and blocks starting at $`k,k+1,k+2`$. The first residual, converted to these coordinates, is $`O(T^2e^{-T/4})`$. Indeed changing from $`x/T`$ to $`x-T`$ acts on the three moments by a linear transformation of norm $`O(T^2)`$. Correct this target by the fractional choice and rounding just proved. Each round leaves residual $`O(e^{-k/2})`$ in its own coordinates. Shifting the center from $`k`$ to $`k+3`$ acts on the remaining moment vector by a fixed matrix, since $`v(y-3)`$ is a fixed linear transformation of $`v(y)`$. Every round after the first therefore starts with a target $`O(e^{-k/2})`$, with a uniform constant. The available mass in each signed block is $`\gg e^{k/2}/k`$. Thus the procedure continues indefinitely, using only $`O(1)`$ primes per round after the first since each first weight costs $`\gg e^{-k/2}`$. All blocks are disjoint.

In the original coordinates the residual after each round is $`O((1+k)^2e^{-k/2})`$, tending to zero. The bounded number of selected primes per unit log interval and Hasse give absolute convergence of all three moments, so (4) holds. We also have
```math
\sum_{p\in\mathcal D,\ j\ge1}|c_{p,j}|
             \le C_0|\lambda|+O(T^2 e^{-T/4}),                 \tag{6}
```
with a fixed $`C_0`$ independent of $`T`$ and the exclusions once the blocks start sufficiently late. In fact for each selected prime $`\sum_{j\ge2}|c_{p,j}|\ll p^{-1}\ll |c_{p,1}|p^{-1/2}`$. The correction costs form a geometric series after the first round.

## 5. The estimates for the tail and the derivatives

For any $`u\ge1`$ the total absolute weight with $`u\le x_{p,j}<u+1`$ is
```math
O_{\mathcal D}(e^{-u/2}\log(2u)).
```
For each $`j\le (u+1)/\log 2`$ the permitted $`\log p`$ lie in an interval of length $`1/j`$, so there are boundedly many such primes. Sum $`2e^{-u/2}/j`$ over these exponents. In particular, for $`\ell=0,1,2`$,
```math
\sum_{\substack{p\in\mathcal D,j\ge1\\x_{p,j}\ge t}}
           |c_{p,j}|(x_{p,j}-t)^\ell
                \ll_{\mathcal D}e^{-t/2}\log(2t)
                                               \qquad(t\ge1).
```
This follows by summing successive unit intervals starting at $`t`$. From (4) the unrestricted sum with weight $`(1-x/t)^2`$ equals $`\lambda`$ for every $`t>0`$. Subtracting the tail gives
```math
F(t)-\lambda=-t^{-2}\sum_{x\ge t}c_{p,j}(x-t)^2,\qquad
 \tfrac12 t^3 F'(t)=\sum_{x\ge t}c_{p,j}x(x-t).
```
Here $`p\in\mathcal D`$ and $`x=x_{p,j}`$. Differentiation at a breakpoint is legitimate because the summand has a double zero there. This proves (1). Moreover
```math
\frac{t^3}{2}\frac{d}{dt}\log(U_{\mathcal D}(t)/t^r)
   =G(t)+\tfrac12 t^3F'(t)
   =G(t)+O_{\mathcal D}(t\log(2t)e^{-t/2}).
```
The lower bound (2) gives strict positivity for sufficiently large $`t`$.

**Global increase.** Each summand of $`tF'(t)`$ has absolute value bounded by $`|c_{p,j}|/2`$ since $`2u(1-u)\le1/2`$ for $`0\le u\le1`$. For a sufficiently small prescribed $`|\lambda|`$, (6) gives $`|tF'(t)|\le r/4`$ everywhere by taking $`T`$ large enough. For general $`\lambda`$, divide it into finitely many such equal increments. Apply the construction successively, excluding all earlier selections, which have relative prime density zero. At each stage take the starting block so late that the combined absolute logarithmic derivative $`|t\sum F_i'(t)|`$ for previous stages is at most $`r/4`$ from that block onwards. This is possible by (1). Before the new block its contribution vanishes, so induction gives $`|t F'(t)|\le r/2`$ for the union. Since $`t(\log U)'=r+2G(t)/t^2\ge r`$, the claimed global increase follows. The union is finite in the number of stages, so it still has boundedly many primes in each unit log interval and satisfies (4) and (1). At $`\lambda=0`$ one can just use the empty set.

## 6. Consequences and scope

For the tests in the collision note, the finite quotients $`C_t=M/M_{S(e^t)}`$ of rational points are identical with or without the deletion at every $`t`$, where $`S(X)`$ denotes the original good primes through $`X`$. Thus the measures on their character groups, and the lattice $`\mathcal L`$, its map to $`\operatorname{Sel}_{k^2}(E)`$ and all the corresponding character sums there, can be taken identical. This includes the positive sums $`H_k(t,T)`$, with their exact subtraction of the constant character. The same equality holds for Gram matrices formed by evaluating arbitrary finite lists of functions on these identical character sets with the same weights, including dilations. For a normalized average over the full dual of $`B_S/nB_S`$, the induced measure on the Selmer dual is uniform on the annihilator of $`K_n(S)`$. This measure also stays unchanged at every $`n`$. These conclusions concern the indicated restrictions of characters. They make no invariance claim for conductors or unnormalized sums over the full local groups.

Let $`b=\Omega_E\prod_p c_p(E)`$, $`R`$ the height regulator, and $`h_n=|\mathrm{Ш}(E)[n]|`$. Use the same support threshold $`t_0(T)=O_{E,\phi}(\log(2T))`$ as in §4 of the collision note. With the modified squared triangular weight, the positive integral there satisfies
```math
b\int_{t_0(T)}^T H_k(t,T)\,dU_{\mathcal D}(t)
     =e^\lambda\frac{b R h_{k^2}}{C d^2}
       \left(1+O_{E,\phi,\mathcal D}\!\left(T^{-2}
                                   +(\log(2T)/T)^r\right)\right).
                                                               \tag{7}
```
Indeed the reduction kernels still have no nonzero point in the support above the threshold. Hence the exact finite identity (3) there applies with the new $`U_{\mathcal D}`$. The main term follows from (1) and $`\Delta(T)=O_E(T^{-2})`$. The lower endpoint costs $`O((\log(2T)/T)^r)`$ relatively. For the index correction one may first enlarge $`t_0`$ to at least $`2\log(2T)`$, so $`Z^2 I_t^{-2}\ll_E T^{-r}`$ by the same packing bound with the unchanged index. The enlargement costs at most another $`O((\log(2T)/T)^r)`$ relatively, since on the original range the integrand satisfies $`0\le H_k\le1/F_k`$ and $`U_{\mathcal D}`$ is increasing. All bounds are uniform in $`k`$.

Thus, even with every actual Selmer reduction kernel and with increasing weights, the limiting mass in (7) can be multiplied by any positive number if omissions of this type are permitted. In particular at $`t=m^6`$ the error in (1) is $`o(2^{-m^5})`$, on the precision scale used in [`zeros.md`](zeros.md). This precision observation concerns $`F-\lambda`$ and $`tF'`$ only. The modified Euler factors do **not** give another elliptic completion with the analytic Taylor coefficients of that note. The argument excludes a bound on the limiting mass uniform over all these omissions. It neither excludes an inequality using the full unmodified prime set nor gives a bound on the negative index of the actual Hankel matrices. Establishing that bound remains open.

## 7. Negative directions for a growing grid of dilations

There is a stronger form of positivity which does distinguish the omissions. Define
```math
g(t)=\tfrac12 t^3F'(t)=\sum_{x<t}c_{p,j}x(t-x),\qquad
 G_{\mathcal D}(t)=G(t)+g(t)
```
for $`t>0`$, where only deleted prime powers occur in the sum and $`x=x_{p,j}`$. Set $`g(0)=0`$ and extend both functions evenly. Thus $`G_{\mathcal D}`$ is extracted directly from the modified weight by the logarithmic derivative in §5. For $`N\ge2`$ and $`\delta>0`$ take the real symmetric form
```math
\big(-G_{\mathcal D}((i-j)\delta)\big)_{1\le i,j\le N}
           \quad\text{on}\quad
       \left\{z\in\mathbb R^N:\sum_i z_i=0\right\}.
```
For the original primes it is positive semidefinite for all $`N,\delta`$, since its quadratic form is
```math
2\sum_{\nu>0}\nu^{-2}
           \left|\sum_{j=1}^{N} z_j e^{\mathrm i\nu j\delta}\right|^2.
```
For **any nonempty** deletion constructed above there is, for each sufficiently large $`N`$, a spacing
```math
T\le\delta_N\le12T,\qquad T=(\log N)/32,
```
for which the number of strictly negative directions of the displayed form is
```math
N/2+O_{E,\mathcal D}(N^{255/256}).      \tag{8}
```
In particular the positivity of the restricted character sums in §6, even supplemented by the two monotonicity assertions in §1, cannot explain positive semidefiniteness uniformly in the prime set.

**Choosing the spacing.** Fix one deleted prime $`p`$. For $`j=\lceil(T+1)/\log p\rceil`$, one of $`l=j,2j`$ has $`|A(p^l)|\ge p^{l/2}`$, by writing the normalized traces as $`2\cos(j\theta)`$, $`2\cos(2j\theta)`$. At $`x=l\log p\in[T+1,2T+O_p(1)]`$, the continuous piecewise linear function $`g`$ has a slope jump of magnitude
```math
|c_{p,l}|x\ge(\log p)e^{-x/2}.
```
Logarithms of distinct integers are separated from $`x`$ by more than $`e^{-x}/3`$, and prime-power representations with a prime base are unique. The second difference with step $`e^{-x}/3`$ thus has magnitude at least $`(\log p)e^{-3x/2}/3`$. At one of the three arguments $`t\ge T`$ we get $`|g(t)|\gg_p e^{-3T}`$.

Maximize $`e^{t/4}|g(t)|`$ on $`t\ge T`$. The maximum exists by (1), is $`\gg_p e^{-11T/4}`$ by the preceding paragraph and occurs at some $`\delta=\delta_N\le12T`$ since $`e^{t/4}|g(t)|\ll_{\mathcal D} t^2e^{-t/4}`$. In particular
```math
|g(\delta)|\gg_p e^{-23T/4}\gg N^{-1/5},\qquad
      |g(k\delta)|\le |g(\delta)| e^{-(k-1)\delta/4}
                           \quad(k\ge1).
```
The matrix from $`-g`$ has diagonal zero and differs from the tridiagonal matrix with first off-diagonals $`-g(\delta)`$ and all other entries zero by operator norm $`O(|g(\delta)|N^{-1/128})`$, using the absolute row sums.

**Counting the eigenvalues.** Put $`\tau=|g(\delta)|N^{-1/256}`$. The tridiagonal eigenvalues are
$`-2g(\delta)\cos(\pi k/(N+1))`$ for $`1\le k\le N`$.
All but $`O(N^{255/256})`$ have absolute value greater than $`3\tau`$, and the two signs are balanced by $`k\mapsto N+1-k`$.

The original $`-G`$ matrix is a constant matrix of rank at most one plus a sum of positive semidefinite cosine matrices of rank at most two per ordinate. The terms with $`\nu\le\sqrt N`$ together have rank $`O_E(\sqrt N\log N)`$ by the ordinary zero count. The remaining positive semidefinite sum has trace
```math
2N\sum_{\nu>\sqrt N}\nu^{-2}
                       \ll_E \sqrt N\log N
```
by partial summation. Its eigenvalues exceeding $`\tau`$ contribute rank $`O_{E,\mathcal D}(N^{1/2+1/5+1/256}\log N)`$. The rest contributes operator norm at most $`\tau`$. Thus the total small perturbation, including the tridiagonal approximation error, has norm below $`2\tau`$ for large $`N`$. Adding the other terms changes the negative index by at most their total rank. Restriction to the zero-sum subspace costs at most one further direction. This proves (8).

This calculation concerns matrices of differences in log scale. Equation (8) makes no assertion about the Hankel matrices of the zeros note. Its point is that preserving the arithmetic character tests exactly still allows the loss of a positive proportion of directions in the log-scale matrices.

## 8. Scope of the checks

I rechecked the composite-level argument against the Kummer maps and the sparse-set proof in the notes named above. As small algebra checks I tested 49,000 cyclic-component cases of detection by prime-power characters of order dividing the prescribed level, and 2,400 integer cases of the two tail identities in §5 using weights $`10,-15,6`$ at $`3k,4k,5k`$. The latter have zero first and second moments and total mass one. These tests do not check the analytic inputs or the infinite prime selection. The deductions here are self-checked, with no independent review or formal verification.
