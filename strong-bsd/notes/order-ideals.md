# All integral ideals of an order cut out on a smooth curve

Calculation for the section averages. The normalization here counts **every finite-index ideal once**, including noninvertible ideals. There is an exact split special value and a functional equation for each section separately. Interchanging a section average with continuation in the complex variable is a further problem.

## 1. Global normalization

Let $`A=\prod_{b=1}^k K_b`$ be an étale $`\mathbb Q`$-algebra of degree $`m`$, $`O\subset A`$ an order and $`\widetilde O=\prod_b\mathcal O_{K_b}`$ its normalization. Assume the local orders are Gorenstein. This holds for the orders from §2 below. Put
```math
\Delta=|\operatorname{disc}(O)|,\quad
 \zeta_O^{\rm id}(s)=\sum_{I\subset O,\ [O:I]<\infty}[O:I]^{-s},
 \qquad L_O(s)=\frac{\zeta_O^{\rm id}(s)}{\zeta(s)},               \tag{1}
```
where $`I`$ runs over ideals. For each $`p`$ write $`R=O_p,\ S=\widetilde O_p`$, and $`p^{\delta_p}=[S:R]`$. Then
```math
L_O(s)=\frac{\prod_b\zeta_{K_b}(s)}{\zeta(s)}
            \prod_p P_{O_p}(p^{-s}),\qquad
 P_R(T)=p^{\delta_p}T^{2\delta_p}P_R(1/(pT)).                    \tag{2}
```
The correction $`P_R(T)`$ is an integer polynomial of degree $`2\delta_p`$, constant term 1, given by a finite formula in (6) below. Thus only finitely many factors differ from 1.

Let $`r_1,r_2`$ count real embeddings and pairs of complex embeddings of $`A`$. With $`\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)`$, $`\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)`$, the completed quotient satisfies
```math
\Lambda_O(s)=\Delta^{s/2}
       \Gamma_{\mathbb R}(s)^{r_1-1}\Gamma_{\mathbb C}(s)^{r_2}
       L_O(s)=\Lambda_O(1-s).                                    \tag{3}
```
This is an identity of meromorphic functions. It follows from (2), the Dedekind zeta functional equations and $`\Delta=|\operatorname{disc}(\widetilde O)|\prod_p p^{2\delta_p}`$.

Suppose now $`A\otimes_{\mathbb Q}\mathbb R=\mathbb R^m`$ and that the orders have the local presentation of §2, or are Gorenstein of degree at most three. Then
```math
\operatorname{ord}_{s=0} L_O(s)=m-k,\qquad
 \boxed{\displaystyle L_O(0)=
 \begin{cases}
 (-1/2)^{m-1}\sqrt{\Delta},& A=\mathbb Q^m,\\
 0,& A\ne\mathbb Q^m .
 \end{cases}}                                                    \tag{4}
```
The value in (4) is for the uncompleted quotient. Indeed each totally real field $`K_b`$ contributes a zero of order $`[K_b:\mathbb Q]-1`$ at zero and $`\zeta(0)=-1/2`$. Every local correction at $`T=1`$ is positive by §3. When $`A=\mathbb Q^m`$, §5 gives $`P_R(1)=p^{\delta_p}`$, and $`\prod_p p^{\delta_p}=[\mathbb Z^m:O]=\sqrt\Delta`$. For a split quadratic order of index $`f`$ the value is $`-f/2`$. For a real-split cubic section it is $`+\sqrt\Delta/4`$ when all three points are rational and zero otherwise. Total real splitting matters here. In general the order of vanishing at zero is $`r_1+r_2-k`$.

## 2. The local presentation from a smooth curve

Suppose a finite flat relative divisor of degree $`m`$ on a smooth relative curve over $`\mathbb Z_p`$ has reduced generic fiber, with coordinate ring $`R`$. The special fiber consists of closed points $`x`$ of residue degree $`f_x`$ and multiplicity $`e_x`$. Complete local rings on the special fiber of the curve are power series rings over the corresponding finite fields. Thus
```math
R/pR\simeq\prod_x\mathbb F_{p^{f_x}}[u]/(u^{e_x}).
```
Idempotents lift over the complete ring, giving $`R=\prod_x R_x`$. Each $`R_x`$ contains the unramified integer ring $`W_x`$ of residue degree $`f_x`$, by Hensel lifting a simple residue field generator with a monic unramified polynomial. More explicitly one chooses the copy of the residue field inside the displayed truncated polynomial ring first, then lifts the root to $`R_x`$. As a $`W_x`$-module $`R_x`$ is finite torsion-free, since $`p`$ generates the maximal ideal of $`W_x`$ and acts injectively by flatness. Its rank is $`e_x`$ by reduction modulo $`p`$. For a lift $`z`$ of $`u`$, the powers $`1,z,\ldots,z^{e_x-1}`$ form a basis by Nakayama. Consequently
```math
R_x=W_x[z]\simeq W_x[Z]/(F_x(Z))
```
with $`F_x`$ monic of degree $`e_x`$ and separable over the fraction field. Each factor is even monogenic over $`\mathbb Z_p`$. In the residue algebra take $`\theta+u`$ for a generator $`\theta`$ of the residue field. A sufficiently large $`p^{f_x n}`$-th power recovers $`\theta`$, so this element generates. Lift and use Nakayama again. The whole product need not be monogenic over $`\mathbb Z_p`$ when $`p`$ is small. The factorwise assertion suffices.

In particular the dual of $`R_x`$ over $`W_x`$ is free of rank one over $`R_x`$. For example the functional extracting the coefficient of $`z^{e_x-1}`$ gives a perfect multiplication pairing by the anti-triangular basis matrix. Composing with the unramified trace gives a perfect $`\mathbb Z_p`$-pairing. This proves the required Gorenstein property. A maximal order also satisfies it by local principality of the codifferent.

More generally every Gorenstein order of degree at most three has the same factorwise presentation. Modulo $`p`$ its multiplication pairing remains perfect, since the integral dual is locally free of rank one and $`R`$ is semilocal. Each local factor of this Artin algebra has one-dimensional socle over its residue field, by duality with its simple quotient. A coefficient field exists by the simple-root lifting property over the nilpotent maximal ideal. A local factor of length at most three over this field has principal maximal ideal. Otherwise its maximal ideal would have dimension two with zero square, contradicting the socle dimension. This proves the same truncated polynomial description and the same lifting argument applies.

## 3. A finite formula for every correction polynomial

Fix a prime $`p`$, suppress the subscript on $`\delta`$, and write
```math
A_p=\prod_{\nu=1}^g F_\nu,\qquad
 S=\prod_\nu S_\nu,\qquad
 \mathfrak c=(R:S)=\boldsymbol\pi^{\mathbf c} S,\qquad
 d(\mathbf b)=\sum_\nu f_\nu b_\nu ,
```
where $`S_\nu`$ is the ring of integers, $`\pi_\nu`$ a uniformizer and $`p^{f_\nu}`$ the residue cardinality. The notation $`\boldsymbol\pi^{\mathbf b}`$ means the tuple of powers. Define
```math
\mathcal J_R=\{J\subset S:\ J\text{ a full }\mathbb Z_p
       \text{-lattice},\ RJ\subset J,\ SJ=S\},\qquad
 \ell_J=\log_p[S:J].
```
Every such $`J`$ contains $`\mathfrak c`$, since $`\mathfrak c SJ=\mathfrak c`$ and $`\mathfrak c S\subset R`$. Thus this is a finite set of submodules of $`S/\mathfrak c`$ after taking the quotient. The lattice $`J^*=(R:J)=\{x\in A_p:xJ\subset R\}`$ satisfies
$`\mathfrak c\subset J^*\subset S`$, the last inclusion using $`SJ=S`$.

Every finite-index ideal $`I\subset R`$ has a unique expression $`I=\boldsymbol\pi^{\mathbf k}J`$ with $`J\in\mathcal J_R`$ and $`\mathbf k\ge0`$, found by extending to $`S`$. The inclusion $`I\subset R`$ is exactly $`\boldsymbol\pi^{\mathbf k}\in J^*`$. We have
```math
\log_p[R:I]=d(\mathbf k)+\ell_J-\delta.                 \tag{5}
```
Let $`Z_R(T)=\sum_I T^{\log_p[R:I]}`$. The sum at $`R=S`$ is $`\prod_\nu(1-T^{f_\nu})^{-1}`$. For general $`R`$, membership in $`J^*`$ depends on $`\mathbf k`$ only through the coordinatewise minimum $`\mathbf b=\min(\mathbf k,\mathbf c)`$, since the difference of the two tuples of powers belongs to $`\mathfrak c`$. Summing the geometric tails gives
```math
\boxed{\displaystyle
 P_R(T)=Z_R(T)\prod_\nu(1-T^{f_\nu})
 =\sum_{J\in\mathcal J_R}
   \sum_{\substack{0\le\mathbf b\le\mathbf c\\
                   \boldsymbol\pi^{\mathbf b}\in J^*}}
     T^{d(\mathbf b)+\ell_J-\delta}
             \prod_{\nu:\ b_\nu<c_\nu}(1-T^{f_\nu}).}             \tag{6}
```
Every exponent is nonnegative by (5). This uniform rational formula uses only finite module data and the residue degrees. It also gives
```math
P_R(0)=1,\qquad P_R(1)=\#\mathcal J_R.         \tag{7}
```
Indeed the unique index-one ideal is $`R`$, and at $`T=1`$ exactly $`\mathbf b=\mathbf c`$ survives for each $`J`$. These facts so far hold without Gorenstein duality. The local ideals glue independently by the lattice description of subgroups of finite index, so the Euler product gives the first formula of (2), initially in $`\Re s>1`$.

## 4. Reciprocity by lattice duality

Assume $`R`$ Gorenstein. The $`\mathbb Z_p`$-dual is a free rank-one $`R`$-module, since $`R`$ is semilocal. Represent a generator by the functional $`\operatorname{Tr}_{A_p/\mathbb Q_p}(\alpha\,\cdot)`$ with $`\alpha\in A_p^\times`$, using separability. Compose the multiplication pairing with an additive character of $`\mathbb Q_p`$ of kernel $`\mathbb Z_p`$. The annihilator of $`R`$ is $`R`$ and the annihilator of any $`R`$-lattice $`J`$ is precisely $`J^*=(R:J)`$, since products with every $`r\in R`$ can be tested on $`J`$. Thus $`S^\perp=\mathfrak c`$. Use additive volume with $`V_R=1`$, where $`V_J`$ denotes the volume of a lattice. Then
```math
V_J V_{J^\perp}=1,\qquad
 V_S=p^\delta,\quad V_{\mathfrak c}=p^{-\delta},\quad
 d(\mathbf c)=2\delta .
```
These equalities follow by comparing lattice indices with those of the self-dual lattice $`R`$.

For a locally constant compactly supported function $`f`$ on $`A_p`$ define
```math
\mathcal F_f(s)=\prod_\nu(1-p^{-f_\nu s})
       \int_{A_p^\times} f(x)|N_{A_p/\mathbb Q_p}(x)|_p^s\,d^\times x ,
```
with multiplicative volume one for $`S^\times`$. Write $`\mathcal F_J`$ for the indicator of a lattice. The Fourier transform is taken with the preceding pairing and additive measure. We have
```math
\mathcal F_{\widehat f}(1-s)
                       =p^{\delta(2s-1)}\mathcal F_f(s).          \tag{8}
```
To verify (8), average $`f`$ over multiplication by $`S^\times`$. This preserves both sides since the Fourier transform exchanges a unit action with its inverse. A locally constant compactly supported function invariant under these units is a finite linear combination of indicators of $`\boldsymbol\pi^{\mathbf n}S`$ for integral tuples $`\mathbf n`$, possibly negative. Indeed valuations are bounded below on the support and can be truncated above in each coordinate by uniform local constancy. Take finite differences of the corresponding boxes. On such an indicator the normalized integral is $`p^{-d(\mathbf n)s}`$, and the transform is
```math
p^{\delta-d(\mathbf n)}
                       {\bf1}_{\boldsymbol\pi^{\mathbf c-\mathbf n} S}.
```
This gives (8) directly using $`d(\mathbf c)=2\delta`$. Both integrals converge in $`0<\Re s<1`$, and the computation extends the identities as Laurent polynomials in $`p^{-s}`$.

In (5) one may replace $`\boldsymbol\pi^{\mathbf k}`$ by $`u\boldsymbol\pi^{\mathbf k}`$ for any $`u\in S^\times`$ **after summing over $`J`$**, since $`J\mapsto uJ`$ permutes $`\mathcal J_R`$ and preserves volume. Averaging and separating the valuation shells yields
```math
P_R(p^{-s})=\sum_{J\in\mathcal J_R}
                                  V_J^s\mathcal F_{J^*}(s).      \tag{9}
```
In fact $`V_J=p^{\delta-\ell_J}`$ accounts for the index shift in (5). Apply (8) to the indicator of $`J`$ at $`1-s`$. Its transform is $`V_J{\bf1}_{J^*}`$, giving
```math
P_R(p^{-s})=p^{\delta(1-2s)}
                  \sum_{J\in\mathcal J_R}V_J^{s-1}\mathcal F_J(1-s).
```
For $`SJ^*=\boldsymbol\pi^{\mathbf k}S`$ define $`J'=\boldsymbol\pi^{-\mathbf k}J^*`$. This is an involution of $`\mathcal J_R`$, with
```math
(J')^*=\boldsymbol\pi^{\mathbf k}J,\qquad
 V_{J'}=p^{d(\mathbf k)}V_J^{-1},\qquad
 V_{J'}^{1-s}\mathcal F_{(J')^*}(1-s)
                 = V_J^{s-1}\mathcal F_J(1-s).
```
Reindexing proves (2). Since the constant term is one, the degree is $`2\delta`$ with leading coefficient $`p^\delta`$.

## 5. The split lattice count

Assume $`A_p=\mathbb Q_p^m`$ and use the presentation in §2. Every factor of $`R`$ in that decomposition has residue degree one, since it maps to a copy of $`\mathbb Z_p`$ in the normalization. The sets $`\mathcal J_R`$ and the indices $`[S:R]`$ factor over idempotents. It suffices to consider a single monogenic order
```math
R=\mathbb Z_p[\lambda]\subset\mathbb Z_p^n,\qquad
 \lambda=(\lambda_1,\ldots,\lambda_n),\quad
 \lambda_i\in\mathbb Z_p,\quad \lambda_i\ne\lambda_k\ (i\ne k).
```
We claim
```math
\#\mathcal J_R
                   =p^{\sum_{i<k}v_p(\lambda_i-\lambda_k)}
                   =[\mathbb Z_p^n:R].                           \tag{10}
```
The second equality is the Vandermonde determinant in the powers of $`\lambda`$.

For the first equality use induction starting with $`n=1`$, where the only normalized lattice is $`\mathbb Z_p`$. Project away the last coordinate and denote the resulting order and generator by $`R',\lambda'`$. A normalized $`J`$ projects to $`J'\in\mathcal J_{R'}`$ and meets the last axis in $`p^b\mathbb Z_p`$ for some integer $`b\ge0`$. For fixed $`J'`$ and $`b`$, such a lattice is the inverse image of the graph of a map
```math
\phi:J'\longrightarrow \mathbb Z_p/p^b,\qquad
  J=\{(z,w):z\in J',\ w\in\mathbb Z_p,\ w\bmod p^b=\phi(z)\}.
```
Normalization at the last coordinate is equivalent to surjectivity, including the unique map to the zero module for $`b=0`$. Stability under $`\lambda`$ is equivalent to
$`\phi((\lambda'-\lambda_n)J')=0`$.
Write $`G=J'/(\lambda'-\lambda_n)J'`$, where the endomorphism acts diagonally. The sum over $`b\ge0`$ of the numbers of surjections $`G\to\mathbb Z_p/p^b`$ is $`|G|`$. Indeed embed each target as the subgroup of order $`p^b`$ in $`\mathbb Q_p/\mathbb Z_p`$. This partitions the characters by their exact image, and a finite abelian group has as many characters as elements. The determinant of the endomorphism gives
```math
|G|=p^{\sum_{i<n}v_p(\lambda_i-\lambda_n)}
```
independently of $`J'`$. Multiplication with the induction hypothesis proves (10). This argument accommodates arbitrary collision depths and requires no assumption on $`p`$ relative to $`m`$.

Combining (7), (10) and reciprocity yields
```math
P_R(1)=p^\delta,\qquad P_R(p^{-1})=1.       \tag{11}
```
This establishes (4). It also shows that a split nonmaximal local order of this type leaves the leading coefficient at $`s=1`$ unchanged.

## 6. Two local checks

Take $`R=\{(x,y)\in\mathbb Z_p^2:x\equiv y\bmod p\}`$, the order of index $`p`$ in the split quadratic algebra. Then $`R`$ is local, with the unique ideal of index $`p`$ given by its maximal ideal. The degree and leading coefficient in (2) and the index-$`p`$ count give
```math
P_R(T)=1-T+pT^2.
```
Restricting instead to invertible ideals gives $`1-2T+pT^2`$ after normalization. Indeed all invertible ideals are principal, and a nonunit generator with both coordinates nonzero has both valuations at least one. At each such tuple of valuations there are $`p-1`$ possibilities modulo $`R^\times`$, the index in $`S^\times`$. Thus the raw series is $`1+(p-1)T^2/(1-T)^2`$. The value of its correction at 1 is $`p-1`$, illustrating why (1) must count the noninvertible ideals too.

For a split cubic triple collision at $`p>2`$, take $`R=\mathbb Z_p[z]/(z(z-p)(z-2p))`$. Here $`\delta=3`$. The first four coefficients of $`Z_R(T)`$ are
```math
1,\quad 1,\quad p+1,\quad p^2+p+1 .
```
To check them, $`R/pR=\mathbb F_p[z]/(z^3)`$ contributes one quotient killed by $`p`$ in each of the lengths $`1,2,3`$. Cyclic additive quotients of orders $`p^2,p^3`$ are the rings $`\mathbb Z/p^2,\mathbb Z/p^3`$ with $`z`$ any multiple of $`p`$, giving $`p,p^2`$ quotient kernels respectively. The remaining length-three type has additive group $`\mathbb Z/p^2\oplus\mathbb Z/p`$. The image of $`z`$ is independent of 1 modulo $`p`$ and $`z^2=bp`$ in the quotient. Write $`pz=ap`$ there. Multiplying this last relation by $`z`$ gives $`0=a^2p`$, so $`a=0\bmod p`$. Each $`b\bmod p`$ gives one such quotient since $`p^2=pz=0,\ z^2=bp`$ gives a ring of the required order satisfying the cubic relation. This adds $`p`$ choices. Multiplying by $`(1-T)^3`$ and using (2) now gives
```math
P_R(T)=1-2T+(p+1)T^2+(p^2-2p)T^3
                      +p(p+1)T^4-2p^2 T^5+p^3T^6 .
```
In particular $`P_R(1)=p^3`$, as required.

## 7. A formula using only the split cubic collision depths

For a split monogenic cubic $`R=\mathbb Z_p[\lambda]`$, sort the coordinates so that
```math
v_p(\lambda_2-\lambda_1)=v_p(\lambda_3-\lambda_1)=d,\qquad
 v_p(\lambda_3-\lambda_2)=e\ge d,\qquad \delta=2d+e .
```
For points on a smooth curve these are the pairwise depths of coincidence in the integral model. Indeed a generating parameter separates the distinct residue points, and on each repeated component it generates the entire algebra, so two evaluations agree modulo $`p^a`$ precisely when their parameter values do. The exceptional nonmonogenic split cubic $`\mathbb Z_2^3`$ has $`P_R=1`$. Every other split cubic with the presentation in §2 is monogenic. For a product of two local factors, translate their generators so that their reductions take two different values in $`\mathbb F_p`$ and apply the Chinese remainder theorem modulo $`p`$ followed by Nakayama. Three simple factors are handled the same way for $`p\ge3`$.

Write $`t_c=\min(c,d)`$, $`L_c=\max(c-e,0)`$ for integers $`c\ge0`$. For $`b\ge\min(c,e)`$, define
```math
D_{b,c}(T)=
 \begin{cases}
  p^e(pT)^{\min(t_c,b-e)}, & e<c,\ b<c,\\
  \displaystyle\sum_{h=L_c}^{t_c-1}(p-1)p^{c-h-1}(pT)^h
           +p^{c-\max(t_c,L_c)}(pT)^{t_c},&\text{otherwise}.
 \end{cases}
```
Take the sum as zero if the upper limit is smaller than the lower limit. Let $`[\,\cdot\,]_{\le n}`$ denote truncation to degrees at most $`n`$. Then
```math
P_R(T)=\left[
  (1-T)^2
  \sum_{\substack{b,c\ge0,\ b+c\le 2\delta\\ b\ge\min(c,e)}}T^{b+c}
  \begin{cases}
      p^{\min(c,e)}(pT)^b,& b<d,\\
      (pT)^d D_{b,c}(T),& b\ge d
  \end{cases}
  \right]_{\le 2\delta}.                                       \tag{12}
```
In particular the full correction is independent of the angular components of the pair differences.

For the proof choose the Newton basis $`1,\lambda-\lambda_1,(\lambda-\lambda_1)(\lambda-\lambda_2)`$. Multiplication by $`\lambda`$ has diagonal entries $`\lambda_1,\lambda_2,\lambda_3`$ with ones just below the diagonal and all remaining entries zero. An index-$`p^{a+b+c}`$ lattice of given triangular shape has basis
```math
(p^a,r,s),\quad(0,p^b,u),\quad(0,0,p^c),
```
where $`u,s`$ range modulo $`p^c`$ and $`r`$ modulo $`p^b`$, using chosen lifts. Changing the lift of $`r`$ translates the $`s`$-parameter. The ideal conditions are
```math
\begin{aligned}
    p^b+u(\lambda_3-\lambda_2)&\equiv0\pmod{p^c},\\
    A=p^a+r(\lambda_2-\lambda_1)&\equiv0\pmod{p^b},\\
    r+s(\lambda_3-\lambda_1)&\equiv (A/p^b)u\pmod{p^c}.
 \end{aligned}                                                   \tag{13}
```
The first imposes $`b\ge\min(c,e)`$ and then permits $`p^{\min(c,e)}`$ choices of $`u`$. The last has $`p^{t_c}`$ choices for $`s`$ exactly when the congruence after dropping its $`s`$-term holds modulo $`p^{t_c}`$.

Write $`\lambda_2-\lambda_1=p^d\alpha,\ \lambda_3-\lambda_2=p^e\beta,\ \lambda_3-\lambda_1=p^d\gamma`$ with units $`\alpha,\beta,\gamma`$. If $`b<d`$ the middle congruence imposes $`a\ge b`$. The last, reduced modulo $`p^{t_c}`$, then has a unit coefficient $`1-p^{d-b}\alpha u`$ of $`r`$, with $`t_c\le b`$. Thus for each allowed $`u`$ there are $`p^b`$ combined choices of $`r,s`$. Summing in $`a\ge b`$ gives the first branch of (12) times $`T^{b+c}/(1-T)`$ in the raw series.

If $`b\ge d`$, one needs $`a\ge d`$. Write $`r=-p^{a-d}/\alpha+p^{b-d}z`$ with $`z\bmod p^d`$. The remaining congruence is
```math
xz\equiv p^{a-d}/\alpha\pmod{p^{t_c}},\qquad
         x=p^{b-d}-\alpha u .
```
Put $`h=\min(t_c,v_p(x))`$, with $`v_p(0)=+\infty`$. It is soluble just when $`a\ge d+h`$, with $`p^{d+h}`$ combined choices of $`z,s`$. For $`c\le e`$ the variable $`x`$ ranges freely modulo $`p^c`$. For $`c>e`$, the first congruence in (13) gives
```math
x\equiv p^{b-e}\gamma/\beta\pmod{p^{c-e}}.
```
Thus if also $`b<c`$, the valuation is exactly $`b-e`$. Otherwise the allowed $`x`$'s are all multiples of $`p^{L_c}`$ modulo $`p^c`$, which description also covers $`c\le e`$. In either case the sum of $`(pT)^h`$ over admissible $`x`$ is $`D_{b,c}(T)`$. Summing over $`a`$ gives the second branch of (12) with the same factor $`T^{b+c}/(1-T)`$. Multiply the raw series by $`(1-T)^3`$ and use the degree $`2\delta`$ already proved to obtain (12).

## 8. Exceptional primes

Let $`S_0`$ be a finite set of primes. Enlarge the order to $`O^{(S_0)}`$ by taking the maximal order of $`A_p`$ at $`p\in S_0`$ and retaining $`O_p`$ elsewhere. This is the inverse image in $`\widetilde O`$ of the $`S_0`$-primary part of $`\widetilde O/O`$. If $`A_p`$ is split at each of the exceptional primes, the new local orders there are $`\mathbb Z_p^m`$ and the local factors of the quotient (1) are $`(1-p^{-s})^{1-m}`$. Equations (2)–(4) then apply with
```math
\Delta^{(S_0)}
                 =|\operatorname{disc}(O^{(S_0)})|
                 =|\operatorname{disc}(O)|
                           \prod_{p\in S_0}p^{-2\delta_p},
```
provided the retained orders have the stated properties. For rationally split $`A`$, $`\sqrt{\Delta^{(S_0)}}`$ is the part of the original index supported outside $`S_0`$.

If a local algebra is nonsplit, passage to its maximal order still works with its actual residue degrees. Replacing it by a split algebra would change the local field factors in the Dedekind zeta functions and would need a separate correction. Likewise deleting Euler factors outright is different from passing to a maximal order and can change the order of vanishing at zero.

## 9. Root-of-unity tests

There is a local extension of the split value to the other roots of unity. Suppose $`R`$ is a product of monogenic local orders as in §2. Define
```math
G_R(T)=Z_R(T)\prod_{j=1}^m(1-T^j),\qquad
       m=ad+b,\quad 0\le b<d,\qquad \eta\text{ primitive of order }d.
```
This is a polynomial, since for every $`d`$ the number of $`\nu`$ with $`d\mid f_\nu`$ is at most $`\lfloor m/d\rfloor`$. Its value at $`\eta`$ vanishes unless the generic algebra contains $`a`$ factors that are unramified fields of degree $`d`$. Indeed equality in that count forces exactly these factors, as an additional $`d`$ dimensions would exceed $`m`$. When they occur, project $`R`$ to the residual degree-$`b`$ algebra and denote the resulting order by $`R_0`$, using $`G_{R_0}=1,\ \delta_0=0`$ for $`b=0`$. Then
```math
G_R(\eta)=d^a a!\,p^{\delta-\delta_0}
                                     G_{R_0}(\eta).              \tag{14}
```
In particular at a primitive $`m`$-th root the value is $`m p^\delta`$ for the unramified degree-$`m`$ field, and zero otherwise.

### An unramified field

Work over any unramified base DVR $`V`$ with residue cardinality $`q`$, uniformizer $`p`$, and an unramified field extension of degree $`n`$ with integer ring $`S`$. Use lengths over $`V`$. Let $`R=V[\theta]`$ be a full order, and let $`\xi`$ be primitive of order $`n`$. By (6), since there is one field factor with residue degree $`n`$,
```math
P_R(\xi)=\xi^{-\delta}W(\theta),\qquad
     W(\theta)=\sum_{J\in\mathcal J_R}\xi^{\ell_J}.
```
We prove $`P_R(\xi)=q^\delta`$. The key identity is
```math
W(p\theta)=(-1)^{n-1}q^{\binom n2} W(\theta).            \tag{15}
```
The normalized lattices for $`p\theta`$ represent its stable lattices modulo homothety by powers of $`p`$, and the weight is invariant under this homothety. On each $`J/pJ`$, multiplication by $`p\theta`$ induces a nilpotent $`X`$ by its characteristic polynomial.

For a composition $`\mathbf e=(e_1,\ldots,e_r)`$ of $`n`$, count flags $`J=J_0\supset\cdots\supset J_r=pJ`$ with successive quotient dimensions $`e_i`$ and $`p\theta J_{i-1}\subset J_i`$. Write $`N_{\mathbf e}(X)`$ for the count. It is unchanged by swapping adjacent parts. With the other flag spaces fixed, the two-step quotient has an induced square-zero operator whenever a completion exists. A middle subspace must lie between its image and kernel. The two possible dimensions give complementary dimensions in the kernel modulo the image and hence equal Grassmannian counts. On the other hand rotating to $`J_1,\ldots,J_r,pJ_1`$ gives a bijection modulo homothety to the cyclically rotated flag types, and multiplies the initial weight by $`\xi^{e_1}`$. Thus
$`\sum_J \xi^{\ell_J}N_{\mathbf e}(X)=0`$
for $`r>1`$.

On every nilpotent $`X`$ we have
```math
\sum_{\mathbf e}(-1)^{n-r}q^{\sum_i\binom{e_i}2}
                                   N_{\mathbf e}(X)=1.
```
Indeed choose the last nonzero subspace inside $`\ker X`$ and recurse on its quotient. For $`k=\dim\ker X>0`$ the resulting sum over its dimension $`i`$ is
$`\sum_{i=1}^k(-1)^{i-1}q^{\binom i2}{k\brack i}_q=1`$
by the finite $`q`$-binomial theorem, with the empty flag counted once in dimension zero. After weighting and summing over $`J`$, only $`r=1`$ remains, precisely when $`p\theta J\subset pJ`$. This proves (15).

Replacing $`\theta`$ by $`p\theta`$ increases the index length by $`\binom n2`$, by the power basis. Also $`\xi^{\binom n2}=(-1)^{n-1}`$. If $`n>1`$ and $`\theta\bmod p`$ is in the base field, subtract a scalar lift and divide by $`p`$, reducing the index length. Otherwise let $`f>1`$ be the degree of its residue. The order already contains the unramified base extension of degree $`f`$ by simple-root lifting. View the same order over that base, replacing $`q`$ by $`q^f`$, $`n`$ by $`n/f`$, and $`\xi`$ by $`\xi^f`$. All lengths divide by $`f`$ and the normalized stable lattices are the same. This proves the assertion by induction first on $`n`$ and then on the index length, starting with $`n=1`$.

### Projection to one field

We record the factorization used to combine fields. In one monogenic component write the algebra as $`A'\times F`$, with $`F`$ a field of residue degree $`f`$. Write $`R=\mathbb Z_p[(\lambda',\lambda_F)]`$, projections $`R',R_F`$, and $`\tau=\log_p[R'\times R_F:R]`$. At every $`\xi`$ satisfying $`\xi^f=1`$,
```math
P_R(\xi)=p^\tau P_{R'}(\xi)P_{R_F}(\xi).       \tag{16}
```
Let $`g`$ be the minimal polynomial of $`\lambda_F`$. The intersection $`R\cap A'`$ equals $`\alpha R'`$ for $`\alpha=g(\lambda')`$, by ordinary polynomial division. Thus $`[R':\alpha R']=p^\tau`$, and $`\delta=\delta'+\delta_F+\tau`$. Let $`J'`$ be the projection of $`J\in\mathcal J_R`$ to $`A'`$. In (6) at $`\xi`$ only the full conductor depth in the $`F`$-coordinate survives. The remaining membership test is that the scaled $`J'`$ lie inside $`\alpha R'`$. More explicitly put
```math
H_{J'}(T)=\prod_{\nu\text{ in } A'}(1-T^{f_\nu})
     \sum_{\mathbf k\ge0,\ \boldsymbol\pi^{\mathbf k}J'\subset\alpha R'}
                    T^{d(\mathbf k)}.
```
This is a polynomial by conductor truncation as before. The surviving contribution for $`J`$ is $`\xi^{\ell_J-\delta}H_{J'}(\xi)`$. Furthermore
```math
\sum_{J'\in\mathcal J_{R'}}
           T^{\ell_{J'}-\delta'-\tau}H_{J'}(T)=P_{R'}(T),
```
since the scaled lattices inside $`\alpha R'`$ correspond by division by $`\alpha`$ to all ideals inside $`R'`$, preserving indices relative to these ambient lattices.

For fixed $`J'`$ normalize the kernel on the last axis to $`K\in\mathcal J_{R_F}`$ by an independent power of the uniformizer of $`F`$. This gives exactly the graphs modulo $`K`$ of $`\mathbb Z_p`$-linear maps $`\phi:J'\to F/K`$ intertwining $`\lambda'`$ and $`\lambda_F`$. Conversely normalize the last projection of such a graph to have full integer-ring span. These operations are inverse, and the weight of the resulting lattice is $`\xi^{\ell_{J'}+\ell_K}`$, since the last scaling changes lengths by multiples of $`f`$. The number of intertwining maps is $`p^\tau`$. Indeed they are the kernel on
```math
(\operatorname{Hom}_{\mathbb Z_p}(J',K)\otimes\mathbb Q_p)/
                  \operatorname{Hom}_{\mathbb Z_p}(J',K)
```
of $`U\mapsto\lambda_F U-U\lambda'`$. This endomorphism has nonzero determinant of absolute value $`p^{-\tau}`$, since the product of all cross differences of eigenvalues is, up to sign, the norm of $`g(\lambda')`$. The lattice index gives the kernel size. Summing over $`K`$ gives $`\sum_K\xi^{\ell_K-\delta_F}=P_{R_F}(\xi)`$ by (6), proving (16).

Apply (16) to remove each unramified field of degree $`d`$, using the preceding single-field calculation. Orders already separated by idempotents give ordinary products. This leaves $`p^{\delta-\delta_0}P_{R_0}(\eta)`$. The remaining ratio of elementary factors contributes $`d^a a!`$, since $`\prod_{i=1}^{d-1}(1-\eta^i)=d`$ and $`(1-T^{jd})/(1-T^d)\to j`$. This proves (14).

### Compatibility with the section mean

For the local mean in §1 of [`ideal-mean.md`](ideal-mean.md) at $`p\nmid m`$, write $`n_k=\#E(\mathbb F_{p^k})`$, $`b_j=n_1(p^j-1)/(p-1)`$ for $`j>0`$, and $`F_{j,p}`$ for the polynomials defined by the coefficient formula there. Set $`b_0 F_{0,p}=1`$. Then
```math
b_m F_{m,p}(\eta)=n_d^a b_b F_{b,p}(\eta).
```
Indeed the generating function in that formula is
$`\exp(\sum_{k\ge1} n_k x^k/(k(1-T^k)))`$.
In degree $`m`$ only terms with $`a`$ parts of size $`d`$ survive multiplication by $`\prod_{j=1}^m(1-T^j)`$ at $`\eta`$. The $`d^a a!`$ factor cancels the exponential coefficients. This last polynomial identity does not require an interchange of a limit with an unbounded random variable.
