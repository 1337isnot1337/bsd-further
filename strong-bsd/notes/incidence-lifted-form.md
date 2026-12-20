# A positive form after pulling both pencils back to the local curve

Use [`incidence-four.md`](incidence-four.md) and [`incidence-diagonal.md`](incidence-diagonal.md), denoted by F and D respectively. Take $`0<t<1,\ q=t^2`$ and
```math
\lambda=p^{-1},\qquad \gamma=(1+\lambda)^{-1},\qquad
    \theta=\lambda t,\qquad \alpha=\sqrt\theta .
```
The model has smooth reduction with finite projections at the good odd prime $`p`$. In particular the two degree-two maps $`\pi_1,\pi_2`$ on the incidence curve $`X`$ are allowed to ramify. We use the probability measure on each projective line, writing $`\Delta_r`$ for exact angular depth $`r`$ as in F.

**Result.** For $`p\ge10000`$ the full local weight on the spectral circles is a cross term of a positive semidefinite form after pulling both angular tests back to $`X(\mathbb Q_p)`$. The prime bound is sufficient. The two diagonal terms use each map paired with itself on the common curve. Those pairings need no smooth bidegree $`(2,2)`$ model of the diagonal.

The form gives Cauchy–Schwarz inequalities for finite products of the local tests. A direct global bound on the arithmetic residue does not follow. Even for angular constants the spectral supremum of the normalized self-pair grows faster than every power of $`1/u`$ for $`t=p^{-u}`$ as $`u`$ tends to zero. Section 6 proves this obstruction.

## 1. The statement as an integral

Let $`d\sigma=\gamma^2\,d\omega`$, using the incidence measure from (F12). Its mass is $`\omega=\lambda n_p\gamma^2`$. For locally constant tests $`f,g`$ and any $`r,s\ge0`$, (F4) uses
```math
\int J_{rs}(v,w)f(v)\overline{g(w)}\,dP(v)dP(w)
       =\int_X \Delta_r f(\pi_1 P)\,
                   \overline{\Delta_s g(\pi_2 P)}\,d\sigma(P).      \tag{1}
```
Indeed $`J_{rs}`$ is the projection of $`\lambda^{-N}\mathbf1_{v_p(F(v,w))\ge N}`$ for all sufficiently large $`N`$, and smooth lifting gives (1). We use $`F(x)=1-\lambda a_p x+\lambda x^2`$ for the scalar polynomial in D below. The equation of the curve occurs only in the indicator above.

Define $`\mathcal B_{12}(z,w;f,g)`$ by integrating the pencil-normalized weight against $`f(v)\overline{g(w')}`$ on the two projective lines $`v,w'`$, at
```math
A=z^2,\quad B=\bar w^2,\quad C=t/(z\bar w),
                            \qquad |z|=|w|=1.
```
Using (F4)–(F6), write each angular contribution as its scalar coefficient of $`J_{rs}`$ times (1). At $`r=s=0`$ use the first entry of (D3) divided by $`\omega`$. Define $`\mathcal B_{ij}`$ by the same scalar coefficients and (1) with $`\pi_i,\pi_j`$ on the right. For any finite list $`(i_k,z_k,f_k)`$, $`i_k\in\{1,2\}`$, we claim
```math
\sum_{k,l}\mathcal B_{i_k i_l}(z_k,z_l;f_k,f_l)
                               \ \ge\ 0.                           \tag{2}
```
The claim includes arbitrary complex coefficients by absorbing them in the tests. The proof shows a scalar positive form on the depth indices and spectral variables prior to integration in (1).

## 2. A basis at each angular depth

Retain $`P_n,Q_n,H_n,\beta_n,D_n,L(q),\mathcal D(z)`$ from (D2)–(D3). Use the following abbreviations for this note,
```math
\begin{split}
  x_n&=q^n,\qquad b_n=1-\lambda^2 x_n^2,\qquad
  u_n=\sqrt{(1-x_n)(1-\lambda^2 x_n)},\\
  R_n&=\frac{F(x_n)}{F(\lambda x_{n+1})},\qquad A_n=\theta^n D_n,\qquad
  m_n=\frac{(1-\lambda)^2}{u_n^2}A_n\quad(n\ge1).
 \end{split}
```
Denote by $`\widetilde P_n`$ the polynomial $`P_n`$ with $`\lambda`$ replaced by $`\lambda q`$, and take $`\widetilde P_{-1}=0`$. For positive $`n`$ set
```math
S_n(z)=(z^{-1}-\lambda z)\widetilde P_{n-1}(z),\qquad
      G_n(z)=\frac{1-\lambda}{u_n}S_n(z),\qquad
      v_n=\frac{u_n}{1+\lambda x_n}.
```
Then
```math
\begin{split}
   G_n(z)&=-H_n(z)/\sqrt{\beta_n^2-1},\qquad
   v_n=\sqrt{\beta_n^2-1}/\beta_n,\\
   P_n&=\frac{1-\lambda}{1-\lambda x_n}
                    (\widetilde P_n-\lambda\widetilde P_{n-2}),\\
   (z+z^{-1})\widetilde P_{n-1}
      &=\frac{(1-x_n)\widetilde P_n+
                    (1-\lambda^2 x_n)\widetilde P_{n-2}}{1-\lambda x_n}.
 \end{split}                                                       \tag{3}
```
All three polynomial identities follow by comparing powers in (D2). More explicitly the coefficients forming $`\widetilde P_n`$ use
$`\widetilde h_j=h_j(1-\lambda q^j)/(1-\lambda)`$.
In $`Q_n-\beta_nP_n`$ the coefficient of $`z^{n-2j}`$ is $`h_jh_{n-j}t^{-n}(q^j-(1+\lambda q^n)/(1+\lambda))`$. These give the first identity. For the last two use also
$`\widetilde h_{j-1}=h_j(1-q^j)/(1-\lambda)`$, with negative indices zero.

At depth zero use the basis values $`\phi^0_n(z)=\sqrt{A_n}P_n(z)`$, $`n\ge0`$. At any positive depth use $`\phi_n(z)=\sqrt{m_n}S_n(z)=\sqrt{A_n}G_n(z)`$, $`n\ge1`$. Write $`\phi^r=\phi`$ for $`r\ge1`$, and $`e_r=\max(0,r-1)`$. The scalar multiplying the corresponding integral (1) in the form is
```math
\frac{L(q)}{\omega\mathcal D(z)\overline{\mathcal D(w)}}
      \left(\frac\alpha z\right)^{e_r}
      \overline{\left(\frac\alpha w\right)^{e_s}}
          \sum_{n,j} \phi^r_n(z) K_{rs}(n,j)
                               \overline{\phi^s_j(w)}.             \tag{4}
```
We give the real matrix $`K`$ explicitly. It suffices to prove its positivity since the prefactors in (4) split into conjugate factors and $`L(q)>0`$.

## 3. The matrix and the recurrence in depth

All diagonal blocks of $`K`$ are the identity. The upper blocks are the transposes of the corresponding lower blocks. For $`r\ge s\ge1`$, write $`K_{rs}=C_{r-s}`$. Put $`C_0=I,\ C_1=J`$, and set
```math
C_k=C_{k-1}Z-\theta C_{k-2}\quad(k\ge2).          \tag{5}
```
The matrices $`J,Z`$ have only two adjacent diagonals, given for $`n\ge1`$ by
```math
\begin{split}
  p_n&=\sqrt{\frac{(1-x_n)(1-\lambda^2 x_{n+1})}{b_n b_{n+1}R_n}},
       \qquad s_n=\theta\lambda x_{n+1} R_n p_n,\\
  J_{n,n+1}&=p_n,\qquad J_{n+1,n}=s_n,\\
  Z_{n,n+1}&=(1+\lambda x_n)p_n,\qquad
  Z_{n+1,n}=\frac{1+\lambda x_{n+1}}{\lambda x_{n+1}}s_n .
 \end{split}                                                       \tag{6}
```

The block $`K_{10}=V`$ has $`V_{n,n}=v_n`$ for $`n\ge1`$ and all other entries zero. For $`r\ge2`$,
```math
K_{r0}=C_{r-1}T-C_{r-2}W .                   \tag{7}
```
Here $`T,W`$ have rows $`n\ge1`$ and columns $`j\ge0`$. Put
```math
\begin{split}
   T_{nn}&=(1-x_n)/u_n,\qquad
       c_{nj}=\frac{1+\lambda}{1-\lambda}(1-\lambda x_j)
                          \sqrt{m_n/A_j}\quad(j<n),\\
   T_{nj}&=c_{nj}\lambda^{(n-j-2)/2}
                                 \qquad(n-j\ge2\text{ even}),\\
   W_{nj}&=\alpha c_{nj}\lambda^{(n-j-1)/2}
                                 \qquad(n-j\ge1\text{ odd}).
 \end{split}                                                       \tag{8}
```
All unlisted entries are zero.

### Verification of (4)

At equal depths insert (D3) in (F5)–(F6) and use (3). For $`r>s\ge1`$, put $`k=r-s`$,
```math
D^{+}_k(y)=\gamma(1-\lambda y^2)\sum_{i=0}^{k-1}y^{2i}.
```
This is $`d_{rs}(y^2)`$ of (F3). After taking out the common factors of (4) the required $`n`$-th row on the second variable, with $`y=\bar w`$, is
```math
B_k(n,y)=\sqrt{A_n}(\alpha/y)^k
         \big((1-D^+_k(y))G_n(y)+D^+_k(y)v_n P_n(y)\big).         \tag{9}
```
At $`k=0`$ this gives $`\phi_n(y)`$. At $`k=1`$, (3) gives
```math
B_1(n,y)=
   \frac{\alpha\sqrt{m_n}(y^{-1}-\lambda y)}{b_n}
       \big((1-x_n)\widetilde P_n(y)+
                  \lambda x_n(1-\lambda^2 x_n)\widetilde P_{n-2}(y)\big).
```
Using
```math
\Psi_n=\frac{m_{n+1}}{\theta m_n}
        =\frac{(1-x_n)b_{n+1}R_n}{(1-\lambda^2 x_{n+1})b_n}
                       \quad(n\ge1)                               \tag{10}
```
gives the two entries of $`J`$. The last line of (3) likewise shows that multiplication by $`\alpha(y+y^{-1})`$ on the column $`\phi(y)`$ is left multiplication by $`Z`$. For fixed $`n`$ the sequence in (9) satisfies the recurrence with coefficients $`\alpha(y+y^{-1}),-\theta`$, directly from its geometric sum. This proves (5).

For $`s=0,\ r=k+1`$ replace $`D^+_k(y)`$ by $`D^+_k(y)+y^{2k}`$ in (9), exactly the polynomial in (F3). Denote the result by $`B^0_k(n,y)`$. At $`k=0`$ this is $`v_n\phi^0_n(y)`$. At $`k\ge1`$ the geometric sum gives
```math
B^0_k(n,y)=\frac{(y+y^{-1})B_k(n,y)
                -\alpha(1+\lambda)B_{k-1}(n,y)}{y^{-1}-\lambda y}.
```
Indeed $`y^{-k}D^+_k(y)=\gamma(y^{-1}-\lambda y)(y^k-y^{-k})/(y-y^{-1})`$, with the removable endpoint values understood. The first multiplier carries $`\phi(y)`$ to $`T\phi^0(y)`$, and the second, taken with positive sign, to $`W\phi^0(y)`$. To see this, iterate (3) to write
```math
\widetilde P_m(y)=\frac1{1-\lambda}
       \sum_{h=0}^{\lfloor m/2\rfloor}
                   \lambda^h(1-\lambda x_{m-2h})P_{m-2h}(y).
```
Use the third identity of (3) for the numerator involving $`y+y^{-1}`$. This yields (8), hence (7) and (4).

The companion file [`incidence-lifted-check.py`](../checks/incidence-lifted-check.py) tests the polynomial identities by full Laurent coefficient comparison with rational arithmetic. Rescaling the two bases to $`P_n,S_n`$ removes the normalizing square roots, and taking $`t=p/d^2`$ makes $`\alpha=1/d`$. It checks $`1\le n\le6`$ and $`0\le k\le4`$ at both types of lower endpoint for each of $`(p,n_p,d)=(3,7,2),(5,2,3),(101,84,11),(10007,9900,109)`$. The small-prime checks concern only the matrix formulas.

## 4. Positivity of the matrix

Set $`p\ge10000`$. Use a lower triangular matrix $`B`$ in the depth variable with diagonal identities and two additional diagonals
```math
B_{s+1,s}=-Z,\quad B_{s+2,s}=\theta I\quad(s\ge1),\qquad
     B_{10}=-T,\quad B_{20}=W.
```
The recurrence makes $`(KB)_{rs}=0`$ for $`r\ge s+2`$, including $`s=0`$. Thus $`B^{\mathsf T}KB`$ is tridiagonal in depth. Its successive diagonal and lower off-diagonal blocks at positions $`(s,s)`$, $`(s+1,s)`$ for $`s\ge1`$ are
```math
\begin{split}
   B_+&=(1-\theta^2)I-J^{\mathsf T}Z-Z^{\mathsf T}J+Z^{\mathsf T}Z,\\
   Q_+&=J+\theta J^{\mathsf T}-Z.
 \end{split}                                                       \tag{11}
```
At the first positions $`(0,0),(1,0)`$ they are
```math
\begin{split}
    B_0&=I-V^{\mathsf T}V+(T-V)^{\mathsf T}(T-V)-W^{\mathsf T}W,\\
    Q_0&=V-T+J^{\mathsf T}W .
 \end{split}                                                       \tag{12}
```
These products converge entrywise by the bounds below. We justify the passage back to the original matrix in §5.

### Positive depths

Here are elementary uniform bounds used in (11)–(12). Since $`\lambda\le10^{-4}`$, $`|F(x)-1|\le0.021 x`$ for $`0\le x\le1`$. The ratios $`R_n,1/R_n`$ differ from one by at most $`0.022 x_n`$. Also $`1-\lambda^2 x_n\le b_n\le1`$. Substitution gives
```math
\begin{split}
 |p_n^2-(1-x_n)|&\le0.03 x_n,\qquad
             p_n\le1.02,\quad s_n\le1.1\theta\lambda x_{n+1},\\
  0<\Psi_n&\le1.1,\qquad |\Psi_n-1|\le 2 x_n .
 \end{split}                                                       \tag{13}
```
For $`B_+`$ the entries at distance two from the diagonal vanish. For example in row $`n`$ and column $`n+2`$ the expression is
```math
-s_n(1+\lambda x_{n+1})p_{n+1}
                    + Z_{n+1,n}\lambda x_{n+1}p_{n+1}=0 .
```
The diagonal entries, with $`p_0=0`$, are
```math
(B_+)_{nn}=1-\theta^2-b_{n-1}p_{n-1}^2
                             +\theta^2 b_{n+1} R_n^2 p_n^2
                         \ \ge\ 0.95\,x_{n-1}.
```
Indeed $`b_{n-1}p_{n-1}^2`$ differs from $`1-x_{n-1}`$ by at most $`0.031 x_{n-1}`$, and $`b_{n+1}R_n^2p_n^2`$ differs from one by at most $`2x_n`$. The entries of $`Q_+`$ are
```math
-\lambda x_n p_n+\theta s_n,\qquad
                   \theta p_n(1-R_n)
```
at positions $`(n,n+1),(n+1,n)`$. Each modulus is at most $`2\lambda x_n`$. For $`D_+=\operatorname{diag}_{n\ge1}(x_{n-1})`$ we have therefore shown
```math
B_+\ge0.95D_+,\qquad
             \|D_+^{-1/2}Q_+ D_+^{-1/2}\|\le4\lambda .             \tag{14}
```
The norm here and below is on square-summable sequences. The norm estimate uses the bounds on both absolute row and column sums, since $`x_n\le\sqrt{x_{n-1}x_n}`$. The inverses of the diagonal weights in these estimates are applied first entrywise.

### The initial depth

Write $`T-V=E+T'`$, where $`E`$ is diagonal on $`n\ge1`$ and $`T'`$ is the strict lower part of $`T`$. By (8),
```math
E_{nn}=\frac{1-x_n}{u_n}
                   \frac{\lambda(1+\lambda)x_n}{1+\lambda x_n}
                              \le 2\lambda x_n .
```
For $`j<n`$, telescoping the product of consecutive $`A`$ ratios gives
```math
\frac{m_n}{A_j}
 =\theta^{n-j}\frac{(1-\lambda)^2 b_n}{(1-\lambda^2 x_n)b_j}
       \frac{1}{1-\lambda^2 x_{n-1}}
      R_{n-1}\prod_{k=j}^{n-2}
                   \frac{(1-x_{k+1})R_k}{1-\lambda^2 x_k}
  \le 1.01(1.03\theta)^{n-j}.
```
The empty product is one. Thus the nonzero entries of $`T'`$ and $`W`$ are bounded respectively by
```math
2\theta(2\lambda)^{n-j-2},\qquad
                 2\theta(2\lambda)^{n-j-1}.
```
Their absolute row and column sums are at most $`3\theta`$. Crucially, (8) and (10) give
```math
T'_{n+1,j}=\sqrt{\Psi_n}\,W_{nj}
                              \quad(n\ge1).
```
Consequently
```math
T'^{\mathsf T}T'-W^{\mathsf T}W
                    =W^{\mathsf T}\operatorname{diag}(\Psi_n-1)W.
```
Put $`D_0=\operatorname{diag}_{j\ge0}(x_j)`$. After division of the $`ij`$ entry by $`\sqrt{x_i x_j}`$, the last difference has norm at most $`2(3\theta)^2`$. Indeed $`|\Psi_n-1|\le2x_n`$ and $`x_n\le x_j`$ on the support of $`W_{nj}`$. Each cross term between $`E`$ and $`T'`$ similarly costs at most $`2\lambda(3\theta)`$ in norm after division. Finally $`I-V^{\mathsf T}V`$ is diagonal with entry
$`(1+\lambda)^2 x_j/(1+\lambda x_j)^2`$ even at $`j=0`$. This proves
```math
B_0\ge (1-30\lambda^2)D_0 .                \tag{15}
```

It remains to estimate $`Q_0`$. Its $`n,n`$ entry is $`-E_{nn}+s_n W_{n+1,n}`$, of modulus at most $`3\lambda x_n`$. The only other entries occur for $`n-j\ge2`$ even. In this range $`W_{n+1,j}=\theta\lambda\sqrt{\Psi_n}\,T'_{nj}`$, hence
```math
(Q_0)_{nj}=
       \left(-1+\frac{p_{n-1}}{\sqrt{\Psi_{n-1}}}
                    +s_n\theta\lambda\sqrt{\Psi_n}\right) T'_{nj},
 \qquad
  \frac{p_{n-1}}{\sqrt{\Psi_{n-1}}}
                 =\frac{1-\lambda^2 x_n}{b_n R_{n-1}}.
```
The parenthesis costs at most $`0.04 x_{n-1}`$ by (13) and the bound for $`1/R_{n-1}`$. Since $`x_{n-1}\le x_j`$ there, the row and column sums again yield
```math
\|D_+^{-1/2}Q_0D_0^{-1/2}\|\le4\lambda.       \tag{16}
```
Combine (14)–(16). Each adjacent pair of depths costs at most $`4\lambda`$ times the sum of its two squared weighted norms in the quadratic form, by twice the product bound. Each depth occurs in at most two such pairs. Thus $`B^{\mathsf T} K B`$ is positive on finitely supported vectors.

## 5. Returning to the original form

A triangular congruence on an infinite array requires a range argument. For a fixed $`t,p`$, use the space of sequences $`v_n`$ with
```math
\frac{v_n}{(n+1)^2\sqrt{m_n}}\longrightarrow0
```
at a positive depth, with norm the supremum of the absolute ratios. At depth zero use $`\sqrt{A_n}`$ in place of $`\sqrt{m_n}`$. Take the sum of these norms over depths. Finitely supported vectors are dense. At fixed $`t,p`$, $`m_n,A_n`$ decay geometrically by (D2), so each single-depth space embeds continuously in square summable sequences.

In this norm $`Z`$ at a positive depth has norm at most $`4\alpha`$. Indeed its two entries in row $`n`$ after conjugating by $`\sqrt{m_n}`$, that is, multiplying the $`nj`$ entry by $`\sqrt{m_j/m_n}`$, are
```math
\alpha(1-x_n)/(1-\lambda x_n),\qquad
               \alpha(1-\lambda^2 x_n)/(1-\lambda x_n)
```
when present. The extra polynomial ratio costs at most $`9/4`$ on the upper diagonal and at most one on the lower. The matrices $`T,W`$ are bounded from the initial space to the positive-depth space by (8). Indeed multiplying the $`nj`$ entry by $`\sqrt{A_j/m_n}`$ leaves uniformly bounded row sums by the geometric powers of $`\lambda`$, with the diagonal of $`T`$ becoming $`(1-x_n)/(1-\lambda)`$. In both cases the operators map finitely supported inputs to sequences with ratios tending to zero. This proves the claimed mapping properties by density.

It follows that $`B`$ is invertible on the sum space. On the positive-depth tail its strictly lower part has norm at most $`4\alpha+\theta<1`$. The initial row is the identity and its two contributions to later rows are bounded. The form $`K`$ is continuous there. Indeed $`I,J`$ are bounded bilinear forms at a single positive depth, and (5) bounds the norms of all $`C_k`$ uniformly since $`4\alpha+\theta<1`$. The initial blocks are then bounded by (7)–(8). These arguments also give absolute convergence in the entry products used to form (11)–(12). By density and invertibility, positivity transfers to $`K`$.

For each spectral point on the unit circle, the sequences $`\phi^0_n(z)`$ and $`\phi_n(z)`$ belong to the stated spaces, by the $`O_{p,t}(n+1)`$ bounds on the polynomials. Locally constant tests involve finitely many depths. Inserting these sequences with the scalar factors of (4) and the pulled back tests into the positive form on each point of $`X`$, and integrating, proves (2).

One can also allow angular $`L^2`$ tests. In fact the density of the pushforward of $`d\sigma`$ on depth-$`r`$ cells of either projection is bounded by $`2\gamma p^{\lfloor r/2\rfloor}`$ for $`r\ge1`$. This follows from the projective quadratic root bound and the definition by smooth lifting in (1). A primitive binary quadratic factors into two primitive linear forms over a splitting field up to a unit. At a root modulo $`p^r`$, one of the forms has valuation at least $`\lceil r/2\rceil`$, so all rational directions using that form lie in one ball of this depth by the determinant identity. Thus there are at most $`2p^{\lfloor r/2\rfloor}`$ depth-$`r`$ roots. The factors $`\alpha^{r-1}`$ in (4) make the resulting sequence of $`L^2(d\sigma)`$ norms summable. Approximation by finite-depth tests now proves the extension.

## 6. A limit on global use

For any finite set of primes satisfying the hypotheses of (2), tensoring the positive forms gives Cauchy–Schwarz on finite sums of product tests. For example one may take a Gram realization of each finite matrix in (2) and tensor its vectors. This does not produce positivity for a global meromorphic continuation on a different spectral domain. The self-pairs use a common curve twice with the same map, and the Gram inequality uses $`0<t<1`$ and unit spectral circles. Neither an identification of those self-pairs with arithmetic counts nor an inequality on continued residues is implicit in (2).

There is also a quantitative obstruction to an estimate by the spectral supremum, even at angular depth zero. Use the first entry $`f^*(z,w)`$ of (D3), and clear the radial factors at the point $`z=w=1`$. Define
```math
M_p(q)=(1-\lambda)^2\frac{f^*(1,1)}{c_p(q)}
         =\frac{(\lambda q;q)_\infty^{-4}
                         \sum_{n\ge0} A_n P_n(1)^2}
                {\sum_{m\ge0} A_{2m} J_{2m}^2},                  \tag{17}
```
where $`J_n`$ now denotes the one-variable constant term of (D4). This calculation holds for every good odd prime. We have
```math
M_p(q)\ge1,\qquad M_p(q)\gg\frac{\lambda q}{1-q}.          \tag{18}
```
To prove the first inequality, form the absolutely convergent Laurent series
```math
\mathcal W(z)=\prod_{j\ge1}
         \frac{(1-\lambda q^j)^2}
              {(1-\lambda q^j z^2)(1-\lambda q^j z^{-2})}.
```
The coefficients are nonnegative with sum one. Every Laurent coefficient of $`\mathcal W(z)/(1-\lambda z^2)`$ is therefore at most one. This series is exactly $`(\lambda q;q)_\infty^2/\mathcal D(z)`$. Since all coefficients of $`P_n`$ are nonnegative, we obtain
$`(\lambda q;q)_\infty^2 J_n\le P_n(1)`$.

For the second inequality, take $`z=e^{i\varphi}`$. The factor of $`\mathcal W`$ at $`a=\lambda q^j`$ equals
```math
\left(1+\frac{4a\sin^2\varphi}{(1-a)^2}\right)^{-1}
                  \le \exp(-a\sin^2\varphi),
```
using $`0<a\le1/3`$ and $`\log(1+x)\ge x/(1+x)`$. By integration on the circle,
```math
(\lambda q;q)_\infty^2 |J_n|
   \le \frac{P_n(1)}{1-\lambda}
        \int_0^{2\pi}\exp\left(-\frac{\lambda q}{1-q}\sin^2\varphi\right)
                                     \frac{d\varphi}{2\pi}
   \ll P_n(1)\sqrt{\frac{1-q}{\lambda q}} .
```
Here one bounds $`\sin\varphi`$ below by $`2\varphi/\pi`$ on the first quadrant and uses symmetry. Substitution in (17) gives (18).

For real $`u>0`$ put $`q=p^{-2u}`$. For every finite exceptional set $`S`$ containing the bad primes and 2, the product $`\prod_{p\notin S} M_p(p^{-2u})`$ converges. Indeed at large primes $`q\le1/2`$, so $`D_n=O(1),\ P_n(1)=O(n+1)`$ uniformly in $`n`$ by (D2), and $`(\lambda q;q)_\infty^{-4}=1+O(\lambda q)`$. Since the denominator in (17) is at least one, $`1\le M_p(q)\le1+O(\lambda t)`$, which is summable after subtracting one.

Nevertheless for every fixed $`N>0`$,
```math
u^N\prod_{p\notin S} M_p(p^{-2u})\ \longrightarrow\ \infty
                                      \qquad (u\downarrow0).
```
Choose more than $`N`$ fixed primes outside $`S`$. By (18) each contributes at least a positive prime-dependent constant times $`1/u`$ for small $`u`$, and every other factor is at least one. The angular constant self-pair, after radial clearing and tie normalization, thus precludes a uniform polynomial bound for the full product supremum. This leaves open estimates involving spectral integration, cancellation or another normalization. In particular the argument does not give an independent arithmetic evaluation of the residue quotient in [`affine-residues.md`](affine-residues.md).
