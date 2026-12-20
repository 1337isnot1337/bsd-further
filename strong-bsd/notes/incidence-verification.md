# A uniform correction to the normalization of the two pencils

> Proposed local estimate. It assumes the recurrence and residue identities of [the local calculation](incidence-recursion.md). Control of the large-prime tail leaves the global normalization open.

Use the recurrence (1)–(3) of [`incidence-recursion.md`](incidence-recursion.md) at a good odd prime. Assume the model is smooth modulo $`p`$ and both projections are finite. The calculation allows ramification over the residue field. It uses the formal solution and its weak incidence residue (18)–(19) from that note. The aim here is to control the scalar relating two choices of that solution. The global comparison with the order of the Tate–Shafarevich group remains open.

Set
```math
\lambda=p^{-1},\qquad n_p=p+1-a_p,\qquad
 \theta=\lambda n_p,\qquad t^2=q .
```
Let $`H^0`$ have mean zero at all positive ties, and let $`c_p(q)H^0`$ have the pencil normalization (17). Write
```math
C_p(q)=\prod_{j\ge1}
 \frac{1-q^j}{(1+q^j)(1-\lambda a_p q^j+\lambda q^{2j})(1-\lambda q^j)} .
```

**Claim.** For any $`0<\tau<1`$, at all sufficiently large $`p`$ the scalar is holomorphic and nonzero on $`|q|\le\tau^2`$, with
```math
\frac{c_p(q)}{C_p(q)}=1+O_\tau(p^{-3/2}|q|).           \tag{1}
```
For real $`0\le t<1`$ there are absolute $`D,M`$ such that, for $`p\ge D(1-t)^{-M}`$, the germ continues along the real interval up to $`q=t^2`$ and
```math
\left|\frac{c_p(t^2)}{C_p(t^2)}-1\right|
                 \le D(1-t)^{-M}p^{-3/2}t^2 .                   \tag{2}
```
The extra denominator $`1-\lambda q^j`$ relative to (30) in the recurrence note accounts for a term of order $`1/p`$. The bound in (2) has polynomial dependence on the distance to the boundary.

For instance, set $`q=p^{-2u}`$, $`u>0`$. For each $`A>0`$ there is $`K`$ such that
```math
\prod_{p>u^{-K}}\frac{c_p(p^{-2u})}{C_p(p^{-2u})}
                    =1+O_A(u^A)\qquad (u\downarrow0).            \tag{3}
```
Here the product is over good primes. Indeed $`1-p^{-u}\gg u`$ uniformly for $`0<u\le1`$. Summing (2) even over all integers above the cutoff costs $`O(u^{K/2-M})`$. The factors extracted at these primes include the corresponding tails of $`\prod_{j\ge1}\zeta(1+2ju)`$. No estimate on all the omitted primes follows from (3). Also a common scalar can cancel when taking ratios of residues of the same invariant.

## 1. Checks on angular uniqueness

I checked the following points in [`incidence-uniqueness.md`](incidence-uniqueness.md), using the Hilbert space and coefficient equations in [`incidence-energy.md`](incidence-energy.md).

* For the low depths $`r+s\le L=\lceil5k/4\rceil-1`$, the two conditional estimates give $`e_r\ge(k+\lceil k/2\rceil-L)/2>k/8`$. The two slopes on each half give at most four occurrences of any integer exponent. Summing the low-depth squared bounds after Cauchy–Schwarz costs at most $`9\cdot16\cdot8\,p/(p-1)^2`$. A fixed high-depth pair occurs at most $`4(r+s)/5`$ times and costs $`9/8`$ per occurrence. This gives the asserted $`9/10`$.
* The logarithmic derivative of the depth-zero pullback contributes $`-2\Re(\lambda z^2/(1-\lambda z^2))`$ to the first moment after dividing by two. The positive depth contributes $`r`$. On a valuation shell the divisor involution replaces $`g=l+m-d_*+k`$ by $`-g`$. The term with $`g>0`$ has squared norm $`|t|^{2g}`$ times the other. The resulting strict bound $`2(1152p/(p-1)^2+4/(p-1))<1/10`$ holds at $`p=25000`$ and decreases thereafter. It kills the alternating tensor because projecting both factors onto angular constants gives zero. The same bound for a single copy rules out every shift $`k>0`$.
* The truncation estimate applies to any exact solution after projection. The resulting exponential decay justifies convolution in both spectral indices. On each fixed shell the Laurent identity extends across the diagonal segment by interpolation of the two absolutely convergent norms. For the scalar quotient it suffices to use one shell on which the denominator is nonzero as a function. In logarithmic coordinates the four reflected tubes have a common open intersection. Meromorphic extension to the envelope of holomorphy and the tube theorem give the enlarged square. The composition $`D\iota_w D\iota_z`$ sends $`(z,w)`$ to $`(t^2z,w)`$. At logarithmic radii $`u`$ near $`-1,\ 0<v<1`$, the intermediate radii are $`(-u,v),(1-v,1+u),(1-v,-1-u)`$, all in the enlarged square. This verifies the overlap needed for periodicity.
* The two entries in (8) have disjoint zero sets, each of order two per period. Substitution of $`t/z`$ gives the factor $`-z/\sqrt t`$ and swaps them. A nonconstant quotient therefore has a pole polynomial of bidegree $`(k,k)`$, $`k>0`$. On dividing the denominator vector by its theta polynomial one obtains the exponent $`d-k`$. The absence of common divisors persists after the locally finite map to the two projective lines, so extension across the common zero set uses only codimension two. This verifies the sign of the shift and the contradiction to the moment bound. Existence at exceptional $`t`$ uses a leading Laurent coefficient, with all coefficient identities taken before projection.
* For the large-prime inverse in §6, equality in the block estimate requires each pair of depths to have one zero entry and total at most $`d_0/2`$. The supplying total is then at most $`L-d_0`$, except for vanishing terms from the geometric shift at zero depth. At $`d_0=0`$ the equal-total map is the transpose times $`t^L\Pr(d=0)(1+o(1))`$. The zero row has been removed. In the curve restriction of §7, the angular probability is $`d\ell/(1+\lambda)`$ in each variable. The measure $`d\omega`$ of (18) uses the unnormalized $`d\ell`$ of [`incidence-braid.md`](incidence-braid.md), with total curve mass $`n_p/p`$. Using probability throughout would change the mass to $`n_p/(p(1+\lambda)^2)`$. The normalized mean is the same.

Below I give a different inversion estimate. It also quantifies the effects of the nonconstant angular components. Those effects enter at precisely the order of the new factor.

## 2. A bound on a product of residue cells

Use angular probability and write $`d=v_p(F)`$, $`P_{rs}=\Delta_r^1\Delta_s^2`$ for the projections of the energy note, $`P_{00}`$ for the constants. For a cell of depths $`r,s`$ write $`R=r+s`$ and
```math
b_{rs}=\max(\min(r,s),\lceil\max(r,s)/2\rceil).
```
Let $`E`$ denote any one of $`d\ge n`$ or $`d=n`$, with $`n\ge0`$. We have
```math
\begin{aligned}
 \Pr(E\mid\text{cell}) &\ll p^{-n+R-b_{rs}},\\
 \|P_{rs}{\bf1}_E P_{00}\|&\ll\sqrt{n+1}\,p^{-n+\min(r,s)/2}.      \tag{4}
 \end{aligned}
```
All operator norms here are on angular $`L^2`$.

Suppose $`r\ge s`$. For the first estimate, smooth lifting gives $`O(p^{-n+r})`$ by refining both depths to $`r`$. Fixing the first direction $`v`$, let $`j`$ be the valuation of the discriminant in the second variable. Its primitive quadratic has at most $`2p^{\lfloor\min(n,j)/2\rfloor}`$ projective roots modulo $`p^n`$ for $`n\ge1`$. This follows by simple lifting at distinct roots and completing the square in a unit chart at a double root. The discriminant has at most four roots modulo $`p`$, all simple by smoothness and finiteness. Hence on a depth-$`r`$ ball,
$`\Pr(j\ge k)\le4p^{r-k}`$ for $`k>r`$. Averaging the root bound there costs $`O(p^{\lfloor r/2\rfloor})`$, by summing the geometric tail. Conditioning also on a depth-$`s`$ ball in the second variable costs at most $`2p^s`$. Combining the two estimates proves the first line of (4).

The function $`D_n(v)=\Pr_w(d\ge n\mid v)`$ satisfies
$`\|D_n\|_2\ll\sqrt{n+1}\,p^{-n}`$ by the same root bound and $`\Pr(j\ge k)\le4p^{-k}`$. At fixed $`v`$, averaging $`{\bf1}_E`$ on depth-$`s`$ balls in $`w`$ gives squared norm at most $`2p^s D_n(v)^2`$, since the sum of squares of the ball masses is at most their squared sum. The other orthogonal projections only decrease the norm. This proves (4). The case $`s>r`$ follows by interchanging the variables.

## 3. Scaled projected coefficients

Write $`H^0=\sum h_{lm} z^{-l}w^{-m}`$ as in (1) of the energy note. On projected indices define
```math
B^{rs}_{lm}=p^{(l+m-r-s)/2} P_{rs}h_{lm},
       \quad l\ge r,\quad m\ge s,\quad l\equiv m\bmod2.
```
Use the extension to all integer indices
```math
\widetilde B^{ij}_{ab}
     =p^{(|a-i|+|b-j|)/2}P_{ij} h_{ab}.
```
Here is the extension rule in one coordinate, applied in both coordinates independently. At $`i>0`$, index $`a`$ uses just $`i+|a-i|`$. At $`i=0,\ a\ge0`$, the value is unchanged. At $`i=0,\ a=-k<0`$, with the other coordinate suppressed, the rule is
```math
\widetilde B_{-k}=\sum_{j=0}^{\lfloor k/2\rfloor} B_{k-2j}
       +\lambda {\bf1}_{k\text{ odd}} B_1
       -\lambda^2\sum_{j=0}^{\lceil k/2\rceil-1} B_{k+2-2j}.        \tag{5}
```
This is the scaled version of the even extension of $`h_a-\lambda h_{a+2}`$ at depth zero. For example $`\widetilde B_{-1}=(1+\lambda)B_1-\lambda^2 B_3`$. Recursing in steps of two gives (5).

Write $`L=l+m,\ I=i+j`$. For $`L>0`$ the exact projected equation, equivalent to the corresponding row of (7) in the energy note, is
```math
\begin{aligned}
 B^{rs}_{lm}
 &=\sum_{n=0}^L\sum_{i,j\ge0}
 t^{L-n}p^{n-(R+I)/2-Q}
 P_{rs}{\bf1}_{E_{n,L}}\widetilde B^{ij}_{n-m,n-l},\\
 Q&=(n-m-i)_+ + (n-l-j)_+,\\
 E_{n,L}&=\{d=n\}\quad(n<L),\qquad E_{L,L}=\{d\ge L\}.
                                                                    \tag{6}
 \end{aligned}
```
The row $`B^{00}_{00}`$ is prescribed to be one. In (6) we used
```math
L-R-|n-m-i|-|n-l-j|=2n-R-I-2Q .
```
We use the projected equation to continue the germ. The full equations along the continuation follow from the identities for that germ.

### Bounds for the blocks

Take $`1/2\le\tau<1,\ |t|\le\tau,\ h=1-\tau`$. In the rest of this proof $`O_h`$ means a bound by an absolute constant times a fixed power of $`h^{-1}`$ times the indicated size. The exponent can increase at successive steps. Assume $`p\ge D h^{-M}`$ for sufficiently large absolute constants. Define
```math
F(x)=\prod_{j\ge0}
     \frac1{(1-\tau^{2j+1}x^2)(1-\tau^{2j+2}x^2)^2},
 \qquad
 \|B\|_*=\sup_{0\le x\le e^{h/8}}
        \frac{\sum_{l,m,r,s} x^{l+m}\|B^{rs}_{lm}\|_2}{F(x)}.      \tag{7}
```
Here $`F(x)`$ denotes a scalar majorant, unrelated to the incidence polynomial. It is finite for each such $`x`$ since $`\tau\le e^{-h}`$. For fixed $`h`$ this norm is equivalent to the weighted sum at the outer radius. Also $`F(h/2)\ll1`$, by summing the logarithms of the factors. For norm bounds one can thus restrict to $`x\ge h/2`$, at the cost of an absolute constant.

Let $`0`$ designate the joint angular constants and $`+`$ all other depth pairs. Write $`K_{\sigma\sigma'}`$ for the blocks of (6), with the zero row removed. In these norms,
```math
\|K_{++}\|=O_h(\lambda),\quad
 \|K_{+0}\|+\|K_{0+}\|=O_h(\sqrt\lambda),\quad
 \|K_{00}\|=O_h(1).                                                \tag{8}
```
In a mixed block with $`\max(r,s)\ge2`$ on the nonconstant side, or the same condition on $`i,j`$, the bound is $`O_h(\lambda)`$.

Here are details of summability and of the precision used below. Factor the angular indicator in (6) as its square. On each side use the square root of the first cell bound in (4). The norm after including the power of $`p`$ is $`O(p^{-e})`$, where
```math
e=(b_{rs}+b_{ij})/2+Q\ge(R+I)/6+Q .
```
In a mixed block one can take $`e=\max(r,s)/2+Q`$ when the input is constant, and the transposed exponent when the output is constant, at an extra cost $`O(\sqrt{n+1})`$ by (4). A summand of (5) supplies a projected total index $`L'`$ with
```math
L'\le 2I+L-2n+2Q+4,\qquad L'-L\le 12e+4 .
```
For $`h/2\le x\le1`$, the factor $`x^{L-L'}`$ is bounded by $`(2/h)^{12e+4}`$. For $`1\le x\le e^{h/8}`$ it is at most $`e^{hL/8}`$. If $`n\le2L/3`$, the factor $`\tau^{L-n}\le e^{-hL/3}`$ handles either case. If $`n>2L/3`$, then $`Q\ge 2n-L-I`$, so $`e\ge L/18`$.

Consequently, for any of the fixed exponents $`e_0`$ used below, the sum of terms with $`e\ge e_0`$ has norm $`O_h(p^{-e_0})`$. To see this, keep $`p^{-e_0}`$ and use $`p^{-(e-e_0)}`$ to absorb $`(2/h)^{12(e-e_0)}`$ and retain a factor $`e^{-24(e-e_0)}`$ by taking $`D,M`$ large. This last factor handles the tail in $`I`$ and, when $`n>2L/3`$, the growth $`e^{hL/8}`$. At fixed $`I,L`$ the count of indices and summands of (5) is at most polynomial in $`1+I+L`$. Each supplying component times $`x^{L'}`$ is bounded by $`F(x)\|B\|_*`$. Summing leaves at most a fixed power of $`h^{-1}`$. This argument also applies with extra factors $`\lambda`$ or $`\lambda^2`$ from (5), and with further polynomial factors in $`I,L`$. It proves (8).

### Inverting the principal block

Use $`B(X,Y)=\sum B^{00}_{lm}X^lY^m`$ for the scalar generating function. Put
```math
U_B(X,Y)=\frac{B(X,Y)}{(1-X^2)(1-Y^2)},\quad
 r=tXY,\quad u=tY,\quad v=tX,\quad
 T_\theta B=\frac{1+(\theta-1)r}{1-r} U_B(u,v).
```
These equalities may first be read as power series. The letter $`r`$ in generating functions is independent of the angular depth. The leading part of $`K_{00}`$ is $`T_\theta B-B(0,0)`$. Indeed the terms with $`Q=0`$ have $`n\le\min(l,m)`$. In (5) take only the first sum. The probabilities of the shells are
```math
\pi_0=1-\frac{\lambda\theta}{(1+\lambda)^2},\qquad
 \pi_n=\lambda^n\theta\frac{1-\lambda}{(1+\lambda)^2}\quad(n\ge1)
```
for exact valuation, with the factor $`1-\lambda`$ removed for the tail at $`n=L>0`$. For $`Q=0,\ L>0`$ the tail cannot occur. Replacing $`p^n\pi_n`$ by one at zero and by $`\theta`$ otherwise costs $`O_h(\lambda)`$ in operator norm by the summation above. This proves the leading formula, with $`O_h(\lambda)`$ error.

Let $`T=T_1`$, and $`T_*B=T B-B(0,0)`$. The inverse of $`1-T_*`$ has norm $`O_h(1)`$. In fact the solution $`\mathcal B=T\mathcal B,\ \mathcal B(0,0)=1`$ is
```math
\mathcal B(X,Y)=\prod_{j\ge0}
    \frac1{(1-q^jr)(1-q^{j+1}X^2)(1-q^{j+1}Y^2)}.                \tag{9}
```
Its absolute coefficient sum at radius $`x`$ is bounded by $`F(x)`$. The scalar operator with $`t=\tau`$ acting on absolute coefficients at $`x`$ is multiplication by $`F(x)/F(\tau x)`$ after evaluation at $`\tau x`$. Thus
```math
(1-T_*)^{-1}f=f(0,0)\mathcal B+
            \sum_{j\ge0} T^j(f-f(0,0)).
```
For the summands use the telescoping weight ratio $`F(x)/F(\tau^j x)`$. A series $`g`$ vanishing at the origin has absolute coefficient sum at $`y\le h/2`$ at most $`2y F(h/2)\|g\|_*/h`$. The resulting series of norms is bounded by a constant times $`\sum_{j\ge0}\min(1,4\tau^j/h)`$, hence $`O_h(1)`$. The same estimates show uniqueness by iterating a homogeneous equation with zero constant.

Since $`|\theta-1|\ll p^{-1/2}`$, (8) gives a perturbation of size $`O_h(p^{-1/2})`$ from the direct sum of $`T_*`$ and zero. The inverse for (6) exists by the geometric series after increasing $`D,M`$. The solution has norm $`O_h(1)`$, and is holomorphic in $`t`$ in this disk by operator norm convergence. One can enlarge $`\tau`$ to $`(1+\tau)/2`$ at the cost of changing the absolute constants. For fixed $`p`$, the formal germ lies in this space near zero by the exponential coefficient bound of the recurrence note and $`l,m\le k`$ at level $`k`$ in its projection. It agrees there with this inverse. In particular $`B=\mathcal B+O_h(\sqrt\lambda)`$ and $`B^+=O_h(\sqrt\lambda)`$. Retaining $`\theta`$ in the principal block gives $`B=\mathcal B_\theta+O_h(\lambda)`$, where
```math
\mathcal B_\theta=\mathcal B
                    \prod_{j\ge0}(1+(\theta-1)r q^j).
```

## 4. The term of order $`1/p`$

Let $`R_1,R_2`$ count the roots in the opposite coordinate modulo $`p`$ as functions of the first and second directions. Put
```math
\mu=\frac{n_p}{p+1},\qquad
 \phi_1=R_1-\mu,\quad \phi_2=R_2-\mu,\quad
 \psi=\lambda^{-1/2}P_{11}{\bf1}_{d\ge1}.
```
Then
```math
\|\phi_i\|^2=1+O(\lambda),\qquad
 \|\psi\|^2=1+O(\sqrt\lambda).                                    \tag{10}
```
Indeed $`R_i^2=2R_i`$ except on at most four branch directions, with $`\mu=1+O(\sqrt\lambda)`$. For the other norm subtract the constant and the two one-coordinate projections from the edge indicator. Their squared norms total $`O(\lambda^2)`$, while the indicator has squared norm $`\lambda\theta/(1+\lambda)^2`$.

For $`n\ge1`$, $`P_{10}{\bf1}_{d\ge n}=\lambda^n\phi_1/(1+\lambda)`$, and likewise for $`P_{01}`$. Also $`P_{11}{\bf1}_{d\ge n}=\lambda^{n-1/2}\psi`$. This follows by smooth lifting in the product of the depth-one cells. For exact positive valuation multiply by $`1-\lambda`$. For exact valuation zero the three nonconstant projections are the negatives of those for $`d\ge1`$.

Use the abbreviations
```math
\mathcal U=U_{\mathcal B},\quad
 V(Y)=[X^1]\mathcal U(X,Y),\quad S(X,Y)=r\mathcal B(X,Y).
```
The three projected functions at depths $`10,01,11`$ satisfy
```math
(B^{10},B^{01},B^{11})=
            \sqrt\lambda\,S(\phi_1,\phi_2,\psi)+O_h(\lambda),      \tag{11}
```
where the product means $`S`$ times each vector. All other nonconstant projections together are $`O_h(\lambda)`$. To prove (11), terms involving $`K_{++}`$ cost $`O_h(\lambda^{3/2})`$, and in $`K_{+0}`$ we can replace $`B`$ by $`\mathcal B`$ at cost $`O_h(\lambda)`$. The only remaining terms to this precision have $`1\le n\le\min(l,m)`$. For these the three projections just computed give the same scalar multiplier $`\sqrt\lambda(1+O(\lambda))`$. Summing the leading extensions in (5) yields $`r\mathcal U(u,v)/(1-r)=S`$ for that scalar series. This also verifies the index restrictions on all three outputs because $`S`$ is divisible by $`XY`$.

### Return to the constant component

The scalar equation to the next order, including the row at zero, is
```math
B=T_\theta B+\lambda G+O_h(\lambda^{3/2}),
 \qquad B(0,0)=1,\qquad
 G=-(2r+u^2v^2)\mathcal B+
 \frac{ \big(u/(1-u^2)+X\big)V(v)+
         \big(v/(1-v^2)+Y\big)V(u)}{1-r}.                         \tag{12}
```
All errors are in the norm (7). Here are the contributions.

1. In the part $`Q=0`$ of the constants, the probabilities after scaling are $`1-\lambda+O(\lambda^{3/2})`$ for $`n=0`$ and $`\theta-3\lambda+O(\lambda^{3/2})`$ for $`n\ge1`$. Their contribution to $`G`$ is $`1-(1+2r)\mathcal B`$. The one removes the zero row.
2. The second term of (5) in the same part gives $`(uV(v)/(1-u^2)+vV(u)/(1-v^2))/(1-r)`$. When $`Q=1`$ the constant input instead has one index equal to $`1`$, and the other nonpositive. For instance $`n=m+1\le l,\ l=m+1+b`$ gives the weight $`X r^m v^b`$ for the coefficient $`[Y^b]V(Y)`$. The sum from both possibilities is $`(X V(v)+Y V(u))/(1-r)`$. The tail $`n=L`$ in the constant block has $`Q=L\ge2`$ because $`l,m`$ have equal parity.
3. The return from (11) contributes
```math
\frac{r}{1-r}S(u,v)
   \left(\frac1{u^2(1-v^2)}+
         \frac1{v^2(1-u^2)}+\frac1{u^2v^2}\right)-1
              =(1-u^2v^2)\mathcal B-1 .                          \tag{13}
```
For example at depth $`10`$, write $`a=m+2-n,\ b=l-n-2j`$ for the supplied indices of $`S`$ using (5) in the second variable. The restrictions $`Q=0,\ n\ge1`$ become $`a\ge1,\ b\ge0,\ j\ge0,\ n\ge1`$. The monomial is $`r^n u^{a-2}v^{b+2j}`$. The transposed contribution exchanges $`u,v`$. At depth $`11`$ the supplied indices are $`a=m+2-n,\ b=l+2-n`$. The case $`a=b=n=1`$ gives the omitted zero row, contributing exactly one before subtraction. Other terms have $`n\le L`$, including the tail at $`l=m=1,\ n=2`$. The norms in (10) enter through the angular inner products with the projecting indicator. The algebra in (13) uses $`S(u,v)=tuv\,\mathcal B(u,v)`$, $`uv=tr`$ and $`\mathcal B=\mathcal U(u,v)/(1-r)`$.

Each of these computations uses $`\mathcal B`$ for input to the correction, with error $`O_h(\lambda^{3/2})`$ in the original equation by (8) and (11). The other mixed depths contribute $`O_h(\lambda^2)`$. For the remaining terms the block exponents in §3 are at least $`2`$ in the constant block or at least $`3/2`$ in the three mixed blocks when $`Q>0`$. The exceptional mixed projections at $`n=0`$ gain a further $`\lambda`$. These bounds justify all the omitted sums. Apparent negative powers in (13) cancel using the stated factors of $`S`$ and $`r`$.

Write $`J=(1-T_*)^{-1}G`$. Since $`G(0,0)=0`$, we have $`J(0,0)=0`$. From (12),
```math
B=\mathcal B_\theta+\lambda J+O_h(\lambda^{3/2}).
                                                                    \tag{14}
```
Replacing $`T_\theta`$ by $`T`$ in the equation for the correction costs $`O_h(\lambda^{3/2})`$, since $`T_\theta-T=(\theta-1)rT`$.

## 5. Restricting to the curve

Let $`W^0(t)`$ be the normalized curve mean of $`(1-\lambda)H^0`$ at
$`z=w=\sqrt{pt}`$. Thus $`A=B=t/\lambda,\ C=\lambda`$ in the variables of the recurrence. Write $`x=\sqrt t`$, choosing the same square root in both variables. The trace estimate is
```math
W^0(t)= U_B(x,x)
       +\lambda\left(\frac{2V(x)}{x(1-x^2)}
                          -q\mathcal U(x,x)\right)
       +O_h\big(\lambda^{3/2}F(\sqrt\tau)\big),\qquad |t|=\tau .
                                                                    \tag{15}
```

First justify the restriction and error estimates. At depths $`i,j`$, $`I=i+j`$, the normalized curve mean of $`f`$ has modulus at most
$`C\sqrt{I+1}\,p^{\min(i,j)/2}\|f\|_2`$. Use smooth lifting of the tube at $`n=\max(1,i,j)`$, (4), and $`\theta`$ bounded away from zero. The original spectral indices $`a,b`$ therefore give a contribution bounded by
```math
C\sqrt{I+1}\,p^{-\max(i,j)/2-D}
       |x|^{-a-b}\|\widetilde B^{ij}_{ab}\|_2,\qquad
                      D=(a-i)_++(b-j)_+ .
```
For a positive depth $`i`$ the supplying index $`l=i+|a-i|`$ has $`-a=l-2i-2(a-i)_+`$, and at most two indices $`a`$ give that same $`l`$. The factors from $`|x|^{-2I-2D}`$ then cost at most $`2^{I+D}`$. At zero depth the negative extension sums by a geometric series. For example
$`\sum_{k\ge0}|x|^k\sum_{j\le k/2}|B_{k-2j}| =(1-\tau)^{-1}\sum_l |x|^l|B_l|`$, and the last two terms in (5) satisfy the analogous bounds with their small factors. Consequently a block with $`\max(i,j)\ge m`$ contributes $`O_h(p^{-m/2} F(\sqrt\tau))`$ times its norm for each fixed $`m`$, with an additional factor $`p^{-1}`$ if $`D>0`$. This proves absolute convergence and the required bounds.

For each fixed $`p`$ the resulting trace is holomorphic inside the circle. In fact a spectral coefficient with indices $`a,b`$ vanishes to order at least $`\max(0,a,b)`$ at $`t=0`$ by (1) of the energy note. Multiplication by $`t^{-(a+b)/2}`$ is regular by parity. The tails of the sums just bounded converge uniformly on the circle. This follows either by continuity into (7) and compactness of the circle, or by using the extra radius $`e^{h/8}>\sqrt\tau`$ on supplied indices and a geometric tail in the negative extensions. The maximum principle now applies to partial sums. Near zero their sum agrees with the initial trace by the coefficient bounds of the recurrence. This justifies continuing the trace identity without assigning arbitrary $`L^2`$ functions a value on the curve.

For the constant component, the leading extensions at $`a,b\le0`$ give $`U_B(x,x)`$. The odd-index term of (5) and the cases with one positive index equal to one give, before multiplying by $`1-\lambda`$,
```math
2\lambda\left(\frac{x}{1-x^2}+\frac1x\right)V(x)
                   =\frac{2\lambda V(x)}{x(1-x^2)} .
```
By smooth lifting, the mean on the curve of $`\phi_i`$ is
$`\|\phi_i\|^2/\mu=1+O(\sqrt\lambda)`$, and the mean of $`\psi`$ is $`\lambda^{-1/2}(1+O(\lambda))`$ since $`P_{11}{\bf1}_{d\ge1}`$ equals $`1+O(\lambda)`$ on every edge. Thus the three terms of (11) with $`D=0`$ give
```math
\lambda S(x,x)
  \left(\frac{2}{x^2(1-x^2)}+\frac1{x^4}\right)
                  =\lambda(1-q)\mathcal U(x,x)
```
to the stated precision. Here one sums $`a\le i,\ b\le j`$ using the same extension rule. All other terms obey the error bound by (8), (11) and the trace estimate. Multiplication by $`1-\lambda`$ now gives (15).

## 6. The telescoping sum

Set $`x_j=t^jx,\ r_j=q^{j+1}`$, and
```math
D_j=\frac{V(x_j)}{x_j(1-x_j^2)\mathcal U(x_j,x_j)}
       =\frac{t}{1-q}\prod_{k\ge j}(1-r_k)(1-t r_k).
```
Indeed taking the linear coefficient in (9) gives
$`V(y)=ty\,\mathcal U(0,y)/(1-q)`$. It follows that
```math
D_{j+1}-D_j=r_j(1+t-tr_j)D_{j+1}.
```
Since $`J=T J+G`$, divide by $`\mathcal B`$ and iterate along the diagonal using (9). The remainder tends to zero because $`J(0,0)=0`$. By (12),
```math
\begin{aligned}
 \frac{J(x,x)}{\mathcal B(x,x)}
 &=\sum_{j\ge0}\frac{G(x_j,x_j)}{\mathcal B(x_j,x_j)}\\
 &=\sum_{j\ge0}
       \left[-2r_j-q r_j^2+2(D_{j+1}-D_j)\right]\\
 &=-\frac{2q}{1-q}-\frac{q^3}{1-q^2}+\frac{2t}{1-q}-2D_0 .
 \end{aligned}
```
In particular the term $`2D_0`$ contributed by the trace in (15) cancels. With
```math
\mathcal U_\theta(x,x)=\mathcal U(x,x)
              \prod_{j\ge1}(1+(\theta-1)q^j),
```
(14)–(15) give
```math
\begin{aligned}
 W^0(t)=\mathcal U_\theta(x,x)
 \left[1+\lambda\left(
       \frac{2t}{1-q}-\frac{2q}{1-q}-\frac{q}{1-q^2}\right)\right]
            +O_h\big(\lambda^{3/2}F(\sqrt\tau)\big).               \tag{16}
 \end{aligned}
```
Replacing $`\mathcal U`$ by $`\mathcal U_\theta`$ in the first-order term is justified by (14) or directly by the product.

The prescribed curve value (18) of the recurrence note is
```math
W(t)=\prod_{j\ge1}\frac1{(1+q^j)(1+\lambda q^j)}
       \prod_{j\ge0}\frac1{(1-tq^j)^2(1-\lambda t q^j)^2}.
```
Its quotient by the same product at $`\lambda=0`$ equals
```math
1+\lambda\left(\frac{2t}{1-q}-\frac{q}{1-q}\right)
                              +O_h(\lambda^2).
```
This follows by summing the absolute tails of the logarithms. If $`t=\tau`$ is positive real, then $`\mathcal U(x,x)=F(\sqrt\tau)/(1-\tau)^2`$ and $`\mathcal U_\theta/\mathcal U=1+O_h(\sqrt\lambda)`$. Thus the absolute remainder in (16) is a relative $`O_h(\lambda^{3/2})`$. For complex $`t`$ on a fixed circle the same statement holds with constants depending on $`\tau`$, by nonvanishing of the products. In fact the complex loss can be bounded by $`\exp(C/h)`$: use
```math
\sum_{j\ge1}-\log(1-\tau^j)
      =\sum_{k\ge1}\frac{\tau^k}{k(1-\tau^k)}
      \le \frac1h\sum_{k\ge1}\frac1{k^2}.
```
The absolute values of the products and their reciprocals have this type of bound. In the complex case take $`p\ge\exp(C'/h)`$ with sufficiently large $`C'`$. The circle estimates apply on the whole closed disk by the maximum principle for the difference divided by the nonzero leading product in (16), with $`\mathcal U_\theta`$ holomorphic and nonzero there for the indicated primes. Thus $`W^0`$ has no zero there, and the same conclusion along the real segment uses only the polynomial threshold by applying the real estimate at each radius above $`1/2`$ and the fixed disk estimate below it.

Now $`c_p(t^2)=W(t)/W^0(t)`$ by the germ identity and continuation. This quotient is even by the germ and the identity theorem in the disk. On the real segment it agrees with the same continued germ. Division gives
```math
\frac{c_p(q)}
 {\displaystyle\prod_{j\ge1}
    \frac{1-q^j}{(1+q^j)(1+(\theta-1)q^j)}}
     =1+\lambda\left(\frac{q}{1-q}+\frac{q}{1-q^2}\right)
                                  +O_h(\lambda^{3/2}) .
```
Here and in the remaining calculation the $`O_h`$ bound is for the positive real segment. For complex $`t`$ one uses the exponential loss just established. Changing the denominator product on the left to
$`\prod_{j\ge1}(1-q^j)/[(1+q^j)(1-\lambda a_p q^j+\lambda q^{2j})]`$
multiplies the right side by
```math
\prod_{j\ge1}
    \frac{1-\lambda a_p q^j+\lambda q^{2j}}{1+(\theta-1)q^j}
          =1-\lambda\frac{q}{1-q^2}+O_h(\lambda^{3/2}),
```
since $`\theta-1=\lambda-\lambda a_p`$ and $`|a_p|\le2\sqrt p`$. The remaining correction $`\lambda q/(1-q)`$ is exactly the linear term of $`\prod_{j\ge1}(1-\lambda q^j)^{-1}`$. This proves (1) and (2) away from zero. In a fixed disk the difference from one vanishes at $`q=0`$, so the maximum principle after division by $`q`$ supplies the factor $`|q|`$. This completes the proof of the estimates under the stated formal local inputs.

## 7. A low-degree check

At $`q^1`$ the normalized tie constant from the initial pencil calculation is
$`(1+\lambda)^2-\lambda^2 a_p-\lambda n_p-2`$. The zero-mean tie constant is $`-\lambda n_p/(p+1)^2`$. Their difference is
```math
-2+\lambda a_p+\lambda-\lambda^2 a_p
                     +\lambda^2+\frac{\lambda n_p}{(p+1)^2}.
```
The coefficient of $`q`$ in $`C_p`$ is $`-2+\lambda a_p+\lambda`$. The residual is $`O(p^{-3/2})`$, and dropping the new factor would leave a term of order $`p^{-1}`$.
