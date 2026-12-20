# Rational directions in the independent spectral mean

Let $`\mathscr F(v,w)`$ be an integral smooth bidegree $`(2,2)`$ model over $`\mathbb Q`$ with finite projections $`\pi_1,\pi_2`$ on the curve $`X`$. Let $`S`$ be a finite exceptional set containing $`2`$ and the bad primes, and write $`\kappa=\prod_{p\in S}(1-1/p)`$. Use primitive integral representatives of rational projective directions. Put
```math
\Delta_1(v)=\operatorname{disc}_w\mathscr F(v,w),\qquad
  \Delta_2(w)=\operatorname{disc}_v\mathscr F(v,w),\qquad
  \mathscr U=\{(v,w):\mathscr F(v,w)\Delta_1(v)\Delta_2(w)\ne0\}.
```
All rational sums below run over projective directions, so independent changes of sign do not multiply the counts.

Use [`incidence-spectral-mean.md`](incidence-spectral-mean.md) (M), [`incidence-diagonal.md`](incidence-diagonal.md) (D) and [`incidence-four.md`](incidence-four.md) (F). For $`u>0`$ take $`t=p^{-u},\ q=t^2,\ \lambda=1/p`$. At each good prime use the normalized independent mean of M evaluated in fixed directions,
```math
M_{p,u}(v,w)=\int_{|z|=|y|=1}
                  \frac{K_p(z,y;v,w)}{m_p(q)}\,dz\,dy,\qquad
       M_u(v,w)=\prod_{p\notin S}M_{p,u}(v,w).                      \tag{1}
```
Haar measures have mass one. Thus the local angular average is one. We analyze the product for $`0<u<1/2`$ and $`(v,w)\in\mathscr U(\mathbb Q)`$.

**Result.** Both fibers have two rational points exactly when both discriminants are rational squares. The following limit selects precisely those pairs,
```math
\boxed{\displaystyle
 \lim_{u\downarrow0}\frac{M_u(v,w)}{\log(1/u)}
      =\begin{cases}
         e^{\gamma_{\rm E}}\kappa
              \displaystyle\prod_{p\notin S}(1-\lambda)\mathcal P_p(v,w)
                     &\text{both fibers split over }\mathbb Q,\\
         0           &\text{otherwise}.
        \end{cases}}                                               \tag{2}
```
The density $`\mathcal P_p`$ is (M9). The product in the first case is absolutely convergent and strictly positive. In particular this assertion concerns pointwise evaluation on a countable set, which does not follow just from angular $`L^2`$ convergence.

The limit passes through independent height sums in the half-planes of absolute projective convergence. We also give an explicit bounded multiplier using only valuations of $`\mathscr F,\Delta_1,\Delta_2`$ and local curve constants. It is one when $`p\nmid\mathscr F(v,w)`$. It makes the positive value on the right of (2) independent of the split pair, giving an exact expression in rational theta sums and a subsequent regulator limit. This last comparison uses a modified local test.

## 1. Uniform scalar estimates

Retain the notation $`A_n,e_n(k),l_n(k),v_n,B_p`$ of (M2), (M10)–(M12). Write $`x_n=q^n,\ y_n=1-x_n`$, and keep $`F(s)=1-\lambda a_p s+\lambda s^2`$ for the scalar polynomial of D. Put $`l_0(k)=v_0=0`$. Before applying (F5), multiply all four scalar entries of (D3) by the common normalization in $`K_p/m_p`$. Denote the resulting entries by $`f,a,b,c`$. Their constant Fourier coefficients satisfy
```math
\langle f\rangle=1,\qquad
 \omega\langle c\rangle=\frac{\sum_{n\ {\rm even}}A_n l_n(0)^2}{B_p},
 \qquad
 \omega\langle a\rangle=\omega\langle b\rangle
        =\frac{\sum_{n\ {\rm even}}A_n v_n l_n(0)e_n(0)}{B_p},
 \quad B_p=\sum_{n\ {\rm even}}A_n e_n(0)^2.                       \tag{3}
```
Here $`\omega=\lambda n_p/(1+\lambda)^2=1+O(\sqrt\lambda)`$ is uniformly bounded away from zero for $`p\ge3`$. The same sums over all degrees with the two Fourier indices inserted give each coefficient. We will prove the uniform estimates
```math
\begin{split}
  \sup_{i,j\in\mathbb Z}\max_{g=a,b,c}|[z^i y^j]g|
                  &\ll \lambda t,\\
  |\langle a\rangle|+|\langle c\rangle|
                  &\ll \frac{\lambda^2 q}{1-q},\\
  \omega\langle c\rangle&=\lambda+O(\lambda^{3/2}+1-q),\\
  \omega\langle a\rangle&=2\lambda+O(\lambda^{3/2}+1-q).
 \end{split}                                                       \tag{4}
```
The last two lines are needed only when $`1-q\le\lambda`$. All constants are absolute for $`q\ge\lambda`$.

### An even degree distribution

On even $`n\ge0`$, give $`n`$ probability $`w_n/B_p`$, where $`w_n=A_n e_n(0)^2`$. Consecutive coefficients of $`P_{n+1}`$ in (D2) give the coefficientwise inequality
```math
y_{n+1}P_{n+1}(z)\ \preceq\ (z+z^{-1})P_n(z).
```
Indeed split $`1-q^{n+1}`$ as $`(1-q^j)+q^j(1-q^{n+1-j})`$ and use $`(1-q^j)h_j=(1-\lambda q^{j-1})h_{j-1}`$ for $`j\ge1`$. Multiplying by the nonnegative coefficients of $`\mathcal W`$ preserves this order. The maxima of these Laurent arrays are their central coefficients by §2 of M. Thus
```math
\frac{(1-\lambda)^2(1+q^{(n+2)/2})^2}{y_{n+2}^2}
       \le\frac{e_{n+2}(0)}{e_n(0)}
       \le\frac4{y_{n+1}y_{n+2}}.                                \tag{5}
```
For the lower bound increase the two indices of $`h_j h_{n-j}`$ by one each, keeping the same Laurent power. The denominator of their ratio is
$`(1-q^{j+1})(1-q^{n-j+1})\le(1-q^{(n+2)/2})^2`$.

From (D2), uniformly for all $`n`$,
```math
\frac{A_{n+1}}{A_n}=\lambda t\, y_{n+1}
      \frac{1-\lambda^2 q^{2n+2}}{(1-\lambda^2 q^{2n})(1-\lambda^2 q^n)}
      \frac{F(q^n)}{F(\lambda q^{n+1})}
          =\lambda t\,y_{n+1}(1+O(\sqrt\lambda)).                \tag{6}
```
The factor after $`\lambda t\,y_{n+1}`$ is bounded above and below by positive absolute constants by Hasse. Since $`1/2\le y_{n+1}/y_{n+2}\le1`$, (5)–(6) give
```math
\frac{w_{n+2}}{w_n}\asymp\frac{\lambda^2 q}{y_{n+2}^2},
 \quad
       \mathbb E y_n^2\ll\lambda^2 q,\qquad
       \mathbb E y_{n+2}^{-2}\ll(\lambda^2 q)^{-1}.                 \tag{7}
```
For the bound on the second moment in (7), sum the upper bound after multiplying by $`w_n y_{n+2}^2`$. For the inverse second moment, sum the lower bound after multiplying by $`w_n`$.

Suppose now $`\delta=1-q\le\lambda`$. The upper and lower bounds of (5) both give
```math
\frac{w_{n+2} y_{n+2}^2}{16\lambda^2 w_n}
         =1+O\left(\sqrt\lambda+y_{n+2}+\frac{\delta}{y_{n+2}}\right).
                                                                    \tag{8}
```
Indeed the upper bound uses $`y_{n+2}/y_{n+1}=1+O(\delta/y_{n+2})`$, and the lower one also uses $`(1+q^{(n+2)/2})^4=16+O(y_{n+2})`$. Write $`\epsilon=\sqrt\lambda+\delta/\lambda`$. By (7), $`\mathbb E y_{n+2}\ll\lambda,\ \mathbb E y_{n+2}^{-1}\ll1/\lambda`$. Averaging (8), and then averaging it after multiplication by $`y_{n+2}`$, gives
```math
\mathbb E y_n^2=16\lambda^2(1+O(\epsilon)),\qquad
   \mathbb E y_n^3=16\lambda^2(\mathbb E y_n+O(\lambda\epsilon)).
```
Here $`0\le y_{n+2}-y_n\le2\delta`$. It follows that
```math
\mathbb E y_n=4\lambda+O(\lambda\epsilon).       \tag{9}
```
For the upper bound use the second moment. For the lower use
$`(\mathbb E y_n^2)^2\le\mathbb E y_n\,\mathbb E y_n^3`$ and the already proved upper bound. When $`\epsilon`$ is bounded away from zero the error term in (9) absorbs the bounds from (7).

### Inserting the other entries

For $`n>0`$ let $`u_n=\sqrt{y_n(1-\lambda^2 x_n)}`$. The coefficient of $`z^{n-2j}`$ in the polynomial $`-H_n(z)/\sqrt{\beta_n^2-1}`$ of M is the corresponding coefficient of $`P_n`$ times
```math
\frac{1+\lambda x_n-(1+\lambda)q^j}{u_n}.
```
Its modulus as a multiplier is at most $`y_n/u_n`$. Thus $`|l_n(k)|\le2\sqrt{y_n}\,e_n(k)`$, while $`0\le v_n\le\sqrt{y_n}`$. For even $`n`$, the quotient $`l_n(0)/e_n(0)`$ uses the weighted mean of $`q^j`$ with symmetric weights under $`j\mapsto n-j`$. This mean lies between $`\sqrt{x_n}`$ and $`(1+x_n)/2`$, by pairing the two powers. Hence
```math
\frac{(1-\lambda)y_n}{2u_n}\le \frac{l_n(0)}{e_n(0)}
             \le \frac{(1-\sqrt{x_n})(1-\lambda\sqrt{x_n})}{u_n}.
```
The square of the ratio is $`y_n/4+O(y_n(\lambda+y_n))`$ and the ratio times $`v_n`$ is $`y_n/2+O(y_n(\lambda+y_n))`$, also true at zero. Inserting these bounds in (3) and using (7)–(9) proves the last two lines of (4).

For any Fourier indices the even rows in the three remaining entries cost $`O(\mathbb E y_n)`$, which by (7) is both $`O(\lambda t)`$ and $`O(\lambda^2 q/(1-q))`$, the latter because $`y_n\ge1-q`$ at positive $`n`$. At odd degree $`n+1`$ use $`y_{n+1} e_{n+1}(1)\le2e_n(0)`$ and (6). Then $`A_{n+1} y_{n+1}e_{n+1}(1)^2\ll\lambda t\, w_n`$. Summation proves the first two lines of (4), since no odd degree contributes to a constant coefficient.

## 2. Pointwise evaluation

Fix an off-incidence pair and write $`D=v_p(\mathscr F(v,w))`$. For the two angular functions $`U_v(B,C),U_w(A,C)`$ of (F1), the absolute sum of coefficients on the spectral torus, uniformly up to $`t=1`$, is
```math
O\big(p(1+D)^2\big).                     \tag{10}
```
For example, in (8) of [`incidence-recursion.md`](incidence-recursion.md) the term $`N_{k,l}`$ counts roots at depth $`k`$ in a specified class modulo $`p^{k-l}`$ when $`k>l`$, and otherwise all roots. It vanishes for $`k>l+D`$. The bounds are $`N_{k,l}\le 2p^{\lfloor k/2\rfloor}`$ for $`k>0`$, and for $`k>l`$ also $`N_{k,l}\le p^l`$. Thus $`\lambda^l N_{k,l}\ll\min(1,p^{(D-l)/2})`$ on its support, including the initial terms. Summing over $`k,l`$ costs $`O((1+D)^2)`$. The numerator in (F1) therefore has this bound on its coefficient sum. The shift by the denominator $`\lambda BC`$ costs $`p`$ at $`t=1`$, and the resulting nonnegative $`C`$-degrees give the same bound for smaller $`t`$. The same argument applies to the other projection. The angular $`W_C`$ of F has absolute coefficient sum $`O(pD)`$.

From (F5) and (4),
```math
|M_{p,u}(v,w)|\ll(1+D)^2 .                    \tag{11}
```
For every fixed good prime, the normalized scalar coefficients converge by (M12)–(M13) at every fixed pair of matching Fourier indices. The absolutely summable majorant just established therefore gives the pointwise limit $`M_{p,u}(v,w)\to\mathcal P_p(v,w)`$ with precisely (M9).

At $`D=0`$ and $`p\nmid\Delta_1(v)\Delta_2(w)`$ there is a much simpler exact expression. Put
```math
R_i=1+\chi_i(p),\qquad
            \chi_1(p)=\left(\frac{\Delta_1(v)}p\right),\qquad
            \chi_2(p)=\left(\frac{\Delta_2(w)}p\right).
```
The fixed quadratic in the second variable has $`R_1`$ roots at each positive depth by simple lifting. In the preceding lattice formula $`N_{k,l}=R_1`$ for $`1\le k\le l`$ and zero for $`k>l`$. Thus
```math
(1-\lambda BC^2)G_Q(B,C)
         =\frac1{1-\lambda B}
                        \left(1+\frac{R_1\lambda BC}{1-\lambda BC}\right).
```
Substituting into (F1) gives $`U_v=\gamma(R_1-2)`$, where $`\gamma=(1+\lambda)^{-1}`$. Likewise $`U_w=\gamma(R_2-2)`$, and $`W_C=0`$. In particular
```math
M_{p,u}(v,w)=1-\omega\langle c\rangle+
               (\langle a\rangle-\langle c\rangle)
                     (\gamma(R_1+R_2)-2\omega).
```
Call these primes ordinary for the fixed pair. The estimates (4) now yield
```math
\begin{split}
  |M_{p,u}(v,w)-1|&\ll
            \min\left(\lambda t,\frac{\lambda^2 q}{1-q}\right),\\
  M_{p,u}(v,w)&=1+\frac{\chi_1(p)+\chi_2(p)-1}{p}
                     +O(p^{-3/2}+1-q)
                             \quad(1-q\le\lambda).
 \end{split}                                                       \tag{12}
```
The first bound proves absolute convergence of the product in (1) at every fixed $`0<u<1/2`$, since only finitely many primes are outside the ordinary case.

## 3. Taking the product

Put $`L=\log(1/u),\ X_0=1/(uL^2),\ Y_0=1/u`$, as in §3 of M. For $`p\le X_0`$ the condition $`1-q\le\lambda`$ holds when $`u`$ is small, since $`p(1-q)\le2pu\log p`$. The sum of $`1-q`$ over this range tends to zero. For ordinary primes above $`X_0`$ the product of $`M_{p,u}`$ tends to one, uniformly in the set of ordinary primes being used. Indeed in $`(X_0,Y_0]`$ use the first bound of (12) and Mertens' formula, while for $`p>Y_0`$ use $`\lambda^2/(1-q)`$ and the final tail estimate in §3 of M.

At every sufficiently large ordinary prime $`p\le X_0`$ we have
```math
\log((1-\lambda)M_{p,u}(v,w))
      =-\frac{(1-\chi_1(p))+(1-\chi_2(p))}{p}
                                      +O(p^{-3/2}+1-q).            \tag{13}
```
If either discriminant is a nonsquare, the sum of its deficits $`(1-\chi_i(p))/p`$ diverges. For clarity, outside finitely many primes that character is a nonprincipal quadratic Dirichlet character by quadratic reciprocity. For real $`s>1`$, $`\sum_p\chi_i(p)p^{-s}`$ is bounded above as $`s\downarrow1`$. Its difference from $`\log L(s,\chi_i)`$ is bounded by the higher powers, and the Dirichlet series remains bounded by partial summation with bounded character partial sums. The prime sum without the character diverges by the pole of $`\zeta`$. Nonnegativity of the deficits proves the assertion.

If both discriminants are squares, the deficits vanish at all ordinary primes. By pointwise convergence, the summable $`p^{-3/2}`$ bound and the vanishing total $`1-q`$ error, the product of the adjusted factors in (13) tends to the product of their limits. Every fixed exceptional prime outside $`S`$ tends to its own adjusted factor by §2. Finally
```math
\prod_{p\le X_0,\ p\notin S}(1-1/p)^{-1}
                 \sim e^{\gamma_{\rm E}}\kappa L.
```
This proves the limit (2). The strict positivity in the split case is verified next.

## 4. The exact split weights

Retain the constants $`g_*,\beta_*,\kappa_p`$ of (M9). For each good prime, put
```math
c_p^{\rm gen}=1-g_*^2-
              \frac{2\kappa_p g_*^2}{\omega\beta_*},\qquad
  h_i=\tfrac12\min(D,v_p(\Delta_i)),\qquad B_i=h_i(D-h_i),
```
where the discriminants are evaluated at the corresponding directions. Define the positive local factor
```math
V_p(v,w)=c_p^{\rm gen}
      +\frac{g_*^2}{\omega}(p-1)
         \left(D+\frac{1-\lambda}{(1+\lambda)\beta_*}(B_1+B_2)\right).
                                                                    \tag{14}
```
Here $`g_*^2<1`$ by its formula in M, and $`\kappa_p<0`$ since $`n_p<2(p+1)`$. Thus $`V_p\ge c_p^{\rm gen}>0`$. For a pair with both fibers split over $`\mathbb Q_p`$, we claim
```math
\mathcal P_p(v,w)=V_p(v,w).              \tag{15}
```

To prove this, consider the primitive quadratic $`Q=\mathscr F(v,\cdot)`$. Write it as two primitive linear forms times a unit, possible by splitting and the Gauss norm. Let $`A,B`$ here denote the two nonnegative valuations of these linear forms at $`w`$, so $`A+B=D`$. These are the projective separation depths of $`w`$ from the two root directions. Their mutual separation depth is $`v_p(\Delta_1)/2`$ by the determinant formula for the discriminant. If $`A<B`$ this mutual depth equals $`A`$, and if $`A=B`$ it is at least $`A`$. This is the ultrametric property in the residue disks. Thus $`AB=B_1`$.

For any projective direction $`z`$ let $`D(z)=v_p(Q(z))`$, a sum of two separation depths. The terms with $`k\le l`$ in the lattice sum $`\sum_{k,l}\lambda^l N_{k,l}`$ of §2 sum to
```math
\frac{1+\sum_{k\ge1}\lambda^k R_k}{1-\lambda}
             =\frac1{1-\lambda}+\frac{2\lambda}{(1-\lambda)^2}.
```
Here $`R_k`$ counts all roots modulo $`p^k`$. Indeed the probability of separation depth at least $`k\ge1`$ from one prescribed direction is $`\gamma\lambda^k`$. Thus $`\mathbb E D(z)=2\gamma\lambda/(1-\lambda)`$, while its tail sum by the root counts is $`\gamma\sum_{k\ge1}\lambda^k R_k`$.

For $`k>l`$ put $`j=k-l`$. Conditional on the depth-$`j`$ disk of $`w`$, $`\lambda^l N_{j+l,l}`$ is the probability of $`D(z)\ge j+l`$. The terms vanish when $`j>D`$. For $`1\le j\le D`$ we always have $`D(z)\ge j`$ on the disk. Summing over $`l`$ therefore gives the conditional mean of $`D(z)-j+1`$. The conditional mean separation depth from the first root is
$`\min(A,j)+\mathbf1_{j\le A}\lambda/(1-\lambda)`$, by a geometric tail, and similarly for $`B`$. Summing the two means less $`j-1`$ from $`j=1`$ to $`D`$ gives
```math
\frac{D(D+1)-A(A-1)-B(B-1)}2+
                              \frac{\lambda D}{1-\lambda}
                    =AB+\frac{D}{1-\lambda}.
```
Since the lattice sum is $`(1-\lambda)G_Q(1,1)`$, substituting in (F1) yields
```math
U_v(1,1)=\frac{\gamma(1-\lambda)^2}{\lambda}AB
                   =\frac{\gamma(1-\lambda)^2}{\lambda}B_1.
```
The other pencil gives $`B_2`$. With $`W_1=(p-1)D`$, (M9) proves (15). This proves the strict positivity of the first case of (2), including all its finitely many exceptional factors.

The companion file [`incidence-rational-check.py`](../checks/incidence-rational-check.py) checks 4,941 split sums with exact fractions. For the affine roots $`0,p^h`$ it enumerates their residue directions, including the disks reducing to a common root for $`h>0`$. At $`k>2h`$ each of the two separated disks has $`p^h`$ root directions modulo $`p^k`$ by factoring the quadratic. For a depth-$`j`$ test these packets are each wholly inside or outside the disk once $`k\ge j+h`$. The remaining count is then summed as a geometric series. The computed $`U_v(1,1)`$ agreed with the formula above for $`p=3,\ 0\le h\le3`$ and $`p=5,\ 0\le h\le2`$ on all tested representatives.

The multiplier
```math
V(v,w)=\prod_{p\notin S}\frac{c_p^{\rm gen}}{V_p(v,w)}
            \quad\text{satisfies}\quad 0<V(v,w)\le1.              \tag{16}
```
It is a finite product since (14) is $`c_p^{\rm gen}`$ at $`D=0`$. Formula (16) is used without first testing rational splitting. By (2) and (15),
```math
\lim_{u\downarrow0}\frac{V(v,w)M_u(v,w)}{\log(1/u)}
    =\mathfrak C_S\,\mathbf1_{\Delta_1(v),\,\Delta_2(w)
                                     \text{ both rational squares}},
 \quad
 \mathfrak C_S=e^{\gamma_{\rm E}}\kappa
                    \prod_{p\notin S}(1-\lambda)c_p^{\rm gen}>0.   \tag{17}
```
The product is absolutely convergent since $`g_*^2=\lambda+O(\lambda^{3/2})`$, $`\kappa_p=-1+O(\sqrt\lambda)`$, $`\omega=1+O(\sqrt\lambda)`$, and $`\beta_*=1+O(\lambda)`$. The last estimate follows from the critical point equation of D, which gives $`1-X_*=O(\lambda)`$.

## 5. Passage through height sums

Let $`H(v),H(w)`$ denote the Euclidean lengths of primitive integral lifts. For every $`\epsilon>0`$ and all sufficiently small $`u>0`$, uniformly in $`\mathscr U(\mathbb Q)`$,
```math
\frac{|M_u(v,w)|}{\log(1/u)}
                         \ll_{\epsilon,\mathscr F}(H(v)H(w))^\epsilon.
                                                                    \tag{18}
```
Indeed the ordinary primes cost $`O(\log(1/u))`$ by the upper estimate in (13) and the uniform tail in §3. The finitely many small primes where the logarithmic estimate was not used are covered by (11). The other primes divide the nonzero integer
$`N=\mathscr F(v,w)\Delta_1(v)\Delta_2(w)`$.
Their cost is at most $`\prod_{p\mid N} K(1+v_p(N))^2`$ with $`K`$ absolute by (11). This is $`O_\eta(|N|^\eta)`$ for any $`\eta>0`$, by absorbing the polynomial into $`p^{\eta v_p(N)}`$ at large primes and using a constant at each remaining prime. Since $`N`$ is a fixed polynomial in the coordinates, (18) follows.

For $`\Re a,\Re b>1`$, set
```math
\mathcal Z_u(a,b)=\sum_{(v,w)\in\mathscr U(\mathbb Q)}
        H(v)^{-2a} H(w)^{-2b} V(v,w) M_u(v,w).
```
The number of projective directions of length at most $`T`$ is $`O(T^2)`$ by bounding both coordinates. Thus (18) and (16) permit locally uniform dominated convergence in these two half-planes. The same holds for the unmodified sum with $`V`$ omitted, in which case the pair-dependent factors of (2) remain.

Write $`\Theta_{i}(s)=\sum_{P\in X(\mathbb Q)}H(\pi_i P)^{-2s}`$ with the branch fibers of $`\pi_i`$ omitted. Write $`\Theta_{12}(a,b)`$ for the two-height sum on $`X(\mathbb Q)`$, with a point omitted if either fiber is a branch fiber. Then
```math
\boxed{\displaystyle
     \lim_{u\downarrow0}\frac{\mathcal Z_u(a,b)}
                               {\mathfrak C_S\log(1/u)}
          =\frac14\Theta_1(a)\Theta_2(b)-\Theta_{12}(a,b).}         \tag{19}
```
Each retained rational split direction has exactly two rational lifts, giving the factor $`1/4`$ by (17). The excluded incidence pairs among these directions are precisely the points of the given embedded curve with both fibers unramified, each counted once.

If $`X`$ is soluble, identify it with its elliptic curve $`E`$. The right hand side continues holomorphically to $`\Re a,\Re b>0`$ by the canonical height comparison and Gaussian lattice convergence of [`affine-residues.md`](affine-residues.md). Denote this continued right hand side by $`\mathcal T(a,b)`$. For rank $`r_E>0`$ the same comparison gives
```math
\lim_{s\downarrow0} (2s/\pi)^{r_E}\mathcal T(s,s)
              =\frac{\#E(\mathbb Q)_{\rm tors}^2}{4\operatorname{Reg}_E}.
                                                                    \tag{20}
```
Indeed the finitely many branch omissions do not affect the two leading one-height terms of order $`s^{-r_E/2}`$, and the diagonal two-height sum is itself of order $`s^{-r_E/2}`$. For rank zero one retains the exact finite counts in (19).

The exponents $`a,b`$ here are additional independent height parameters. The proof first takes the limit of spectral means in the absolute height range, then continues the resulting theta expression. It does not continue the original family $`\mathcal Z_u`$ to small height parameters or interchange the two operations. The multiplier (16) relies on explicit local congruence values. Neither the unmodified formula (2) nor (19) gives a residue comparison with a count of all locally soluble torsor classes.
