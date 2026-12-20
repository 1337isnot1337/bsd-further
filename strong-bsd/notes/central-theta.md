# A common finite sum for the origin and primitive pairs

Work. A matrix coefficient fixed by Fourier transformation **in either column** has an elliptic Dirichlet series at the origin. On pairs of primitive columns its average selects the split directions, with a power saving at a fixed pair. The two contributions have the same growth at a single varying cutoff. This is a reduction. There is flexibility in choosing the value at the origin, investigated below.

## 1. Coefficients

Keep $`F,E,S,\mathcal N_p,N_p`$ from [`finite-pairs.md`](finite-pairs.md). Take $`S`$ to contain all bad primes of both $`E`$ and $`F`$, with $`p/3\le N_p\le2p/3`$ off $`S`$. We can include any finite auxiliary set here. Write $`n_p=p+1-a_p`$ off $`S`$. At such a prime put
```math
l_x(u)=\mathbf1_{[u,x]=0\bmod p},\qquad
    A(u)=\sum_{x\in\mathbb P^1(\mathbb F_p)}l_x(u)
             =1+p\mathbf1_{p\mid u},\qquad H(u)=\sum_{x\in\mathcal N_p}l_x(u).
```
Here $`p\mid u`$ means divisibility of both entries. Recall that $`2N_p=p+1+a_p-b_p`$ with $`b_p`$ the number of branch directions modulo $`p`$. Set
```math
\beta_p=(p+1+a_p)/N_p,\qquad
  \tau_p=\big((p+1)^2+(2p+1)a_p+1\big)/N_p.
```
Define
```math
\begin{split}
  K_p(u,v)&=A(u)A(v)-\beta_p\big(H(u)A(v)+A(u)H(v)\big)
                       +\tau_p\sum_{x\in\mathcal N_p}l_x(u)l_x(v),\\
  D_{p,j}(u)&=\frac{\mathbf1_{p\mid u}+
                    p^{j-2}\mathbf1_{p^{j-1}\mid u}}{1+p^{j-2}}
                         \qquad (j\ge2),\\
  K_{p^j}(u,v)&=n_pD_{p,j}(u)D_{p,j}(v)\qquad(j\ge2).
 \end{split}                                                       \tag{1}
```
Use $`K_1=1`$, extend multiplicatively, and put $`K_n=0`$ if $`n`$ has a prime factor in $`S`$. In particular these are different coefficients from the kernels in the finite pairs note.

For each $`n`$, the symplectic transform
```math
f\longmapsto \frac1n\sum_{u\bmod n}
                                f(u)e([u,h]/n)
```
in either column fixes $`K_n`$. Indeed each $`l_x`$ is fixed in level one. At level $`j`$ the transform sends $`\mathbf1_{p^i\mid u}`$ to $`p^{j-2i}\mathbf1_{p^{j-i}\mid h}`$, proving the second assertion of invariance. The CRT unit twists disappear by separate unit invariance. Thus for example, for any Schwartz $`\Phi`$,
```math
\sum_{u,v\in\mathbb Z^2} K_n(u,v)\Phi(u/Y,v/Z)
  =\frac{(YZ)^2}{n^2}\sum_{h,k\in\mathbb Z^2} K_n(h,k)
                                  \widehat\Phi(Yh/n,Zk/n).
                                                                    \tag{2}
```
This identity concerns the full lattice sum.

At the origin $`K_p(0,0)=1-a_p`$ and $`K_{p^j}(0,0)=n_p`$ for $`j\ge2`$. Consequently, with the superscript $`S`$ deleting the Euler factors in $`S`$,
```math
\sum_n K_n(0,0)n^{-s}=\frac{\zeta^S(s)}{L^S(E,s)}
                                      \quad(\Re s>3/2).            \tag{3}
```
For any primitive rationally split column $`e`$, the slice $`K_p(u,e)=A(u)-\beta_p H(u)`$ takes the values $`1,1-\beta_p,-a_p`$ on nonzero non-inert, nonzero inert, and zero columns respectively. In particular the elliptic trace already occurs in one column. On primitive split pairs the coefficients are exactly $`\mu^2(n)\mathbf1_{(n,S)=1}`$, including when the two directions coincide modulo primes.

## 2. Summatory functions on primitive pairs

Define
```math
Q_m(u,v)=\sum_{nj=m}(-1)^{j-1}K_n(u,v),\qquad
      c_S=\prod_{p\in S}(1-p^{-1})/\zeta^S(2).
```
This convolution lets us use the power estimate of §5 of [`finite-pairs.md`](finite-pairs.md). For primitive integral $`u,v`$ of nonzero determinant and every $`M\ge1`$ one has
```math
\sum_{m\le M}Q_m(u,v)=M(\log2)c_S\,\mathbf1_{u,v\ {\rm split}}
             +O_{F,S}\big(M^{3/4}\|u\|^6\|v\|^6\big).               \tag{4}
```
To check, on primitive pairs only squarefree $`n`$ occur. Off $`S`$, the determinant and the prime factors of nonzero $`F(u),F(v)`$, one has
$`K_p=\chi_u(p)+\chi_v(p)-1+O(p^{-1})`$ with the characters of that note, since $`\beta_p=2+b_p/N_p`$. At other primes off the determinant $`K_p\ll1`$, and at primes of the determinant $`K_p\ll p`$. The Euler product for $`K_n`$ is $`L(s,\chi_u)L(s,\chi_v)H(s)/\zeta(s)`$, now with
```math
H_p(s)=\frac{(1+K_p x)(1-\chi_u(p)x)(1-\chi_v(p)x)}
                         {1-x},\qquad x=p^{-s}.
```
The bounds just given imply (17) of that note for the coefficients of this $`H`$, with the same proof. For a split pair $`H(1)=c_S`$. Since $`\sum_{m\le M}Q_m=\sum_{n\le M}K_n(\lfloor M/n\rfloor-2\lfloor M/(2n)\rfloor)`$, its (18) proves (4).

## 3. Logarithmic weighting at the origin

Take a nonzero nonnegative smooth $`g`$ supported in $`(1,2)`$ with $`\|g^{(j)}\|_\infty\le C^{j+1}(j!)^2`$. For instance one can use the product of two one-sided bumps $`e^{-1/x}\mathbf1_{x>0}`$ at the endpoints of a smaller interval. Their derivative estimates follow from Cauchy on a circle of radius $`x/2`$ and maximizing $`x^{-j}e^{-c/x}`$. Put
```math
I_r=\int_1^2 t^r g(t)\,dt,\qquad
 B_S=\prod_{p\in S}(1-p^{-1})L_p(E,1).
```
Suppose the Hasse–Weil function has all its nontrivial zeros on $`\Re s=1`$, and write $`r`$ for its order at one and $`C_E=L^{(r)}(E,1)/r!`$. Then
```math
\lim_{T\to\infty}\frac1{T^{r+1}}
   \sum_m\frac{g((\log m)/T)}m Q_m(0,0)
                =\frac{(\log2)B_S}{C_E}\frac{I_r}{r!}.             \tag{5}
```
This is a smoothed consequence of elliptic RH, which is a hypothesis here.

Indeed put $`G(z)=\int g(t)e^{zt}dt`$ and
```math
J(s)=(1-2^{1-s})\zeta(s)\zeta^S(s)/L^S(E,s).
```
The factor $`(1-2^{1-s})\zeta(s)`$ comes from the convolution and is regular at one with value $`\log2`$. By (3) and Mellin inversion the unscaled sum equals
```math
\frac1{2\pi i}\int_{(T)} G(z)J(1+z/T)\,dz .
```
For $`T>1`$ shift to $`\Re z=1`$. Here are details controlling large ordinates. The usual completed elliptic function is entire of order one, with gamma factor $`(2\pi)^{-s}\Gamma(s)`$ and conductor power. Under the zero hypothesis, for $`1+T^{-1}\le\sigma\le2`$ one has
```math
|1/L(E,\sigma+iy)|\le
                   \exp(C_E' \log(3+|y|)\log(2T)).
```
For a direct proof use the logarithmic derivative of its Hadamard product at $`2+iy`$. Its real part is a constant plus $`\sum_\gamma(1+(y-\gamma)^2)^{-1}`$, including multiplicities, and is $`O_E(\log(3+|y|))`$ by the Euler product and Stirling. Subtract that logarithmic derivative from the one at $`\sigma+iy`$. The contribution of zeros at distance over one vertically is $`O_E(\log(3+|y|))`$ by the same sum, while each of $`O_E(\log(3+|y|))`$ closer zeros costs at most $`O(1+1/(\sigma-1))`$. Integrating horizontally and removing the gamma and conductor factors proves the bound. The finitely many deleted factors have bounded inverses on this strip. The zeta factors satisfy polynomial bounds away from their poles, by elementary partial summation. For fixed $`T`$, rapid vertical decay on the closed strip of integration justifies the shift.

On the final line $`z=1+i\tau`$, repeated integration by parts optimized at $`j\asymp\sqrt{|\tau|}`$ gives $`|G(z)|\ll e^{-c\sqrt{|\tau|}}`$. For $`|\tau|\le c_0 T`$ with $`c_0>0`$ sufficiently small, $`T^{-r-1}|J(1+z/T)|\ll |z|^{-r-1}`$ by the local Laurent expansion, uniformly for large $`T`$. Outside this region the preceding bound and $`T\ll|\tau|`$ cost at most $`\exp(O_E(\log^2(3+|\tau|)))`$, absorbed by the decay. Dominated convergence therefore gives (5) using
```math
T^{-r-1}J(1+z/T)\longrightarrow
       (\log2) B_S C_E^{-1}z^{-r-1},\qquad
       \frac{1}{2\pi i}\int_{(1)}G(z)z^{-r-1}\,dz=\frac{I_r}{r!}.
```
The last identity is Laplace inversion, or follows by shifting to the left past zero.

## 4. The primitive pair contribution

Fix $`k\ge2`$ and the finite witness masks $`f_\xi`$ with $`\xi\in\mathcal S_k=\operatorname{Sel}_k(E/\mathbb Q)`$ from (1) of [`finite-kummer.md`](finite-kummer.md). Include their witness primes in $`S`$. Put
```math
a_k=k^r\#E[k](\mathbb Q),\qquad e_\xi=|\{\xi,-\xi\}|,
      \qquad h_k=\#\mathrm{Ш}(E)[k].
```
Assume positive free rank $`r`$ here, without analytic hypotheses. Take $`0<\delta<1/64`$ and form the finite sum
```math
P_m=\frac1{|\mathcal S_k|}\sum_{\xi\in\mathcal S_k}
       \frac{a_k^2}{e_\xi^2}
        \sum_{\substack{u,v\in\mathbb Z^2\ \rm primitive\\
                \max(\|u\|,\|v\|)\le m^\delta,\ [u,v]\ne0}}
                     f_\xi(u)f_\xi(v)Q_m(u,v).
```
Then with $`v_r=\pi^{r/2}/\Gamma(1+r/2)`$,
```math
\lim_{T\to\infty}\frac1{T^{r+1}}\sum_m\frac{g((\log m)/T)}m P_m
            =(\log2)c_S I_r\,v_r^2\delta^r\frac{d^2}{R_E h_k}.
                                                                    \tag{6}
```
To see the uniformity, on a dyadic block $`[M,2M)`$ apply (4) by partial summation separately at each pair. The weight $`g((\log m)/T)/m`$ times its scale indicator has total variation $`O_g(1/M)`$, allowing the single jump at the size threshold. The summed error on this block is
$`O_{E,k,S,g}(M^{-1/4+16\delta})`$
since both column lengths are at most $`(2M)^\delta`$. This is summable with an exponentially small tail for $`M\gg e^T`$. The main term uses continuous integration $`dx`$ with size cutoff $`x^\delta`$.

At size $`x^\delta`$ the signed primitive split columns accepted by $`f_\xi`$ have count
```math
\mathbf1_{\xi\in\mathcal A_k}
       \frac{e_\xi}{a_k}\frac{d}{\sqrt{R_E}}
          v_r(\delta\log x)^{r/2}+o((\log x)^{r/2}),
```
where $`\mathcal A_k`$ is the rational Kummer image. This follows by lattice balls on the $`e_\xi`$ cosets as in the finite Kummer note. Deleting proportional pairs costs at most twice the single count. Squaring and weighting gives the factor $`|\mathcal A_k|/|\mathcal S_k|=1/h_k`$. Integration with $`x=e^{Tt}`$ proves (6).

## 5. Remaining comparison and a test of rigidity

Assume rank equality, elliptic RH and finite Sha. With $`b=\Omega_E\prod c_p(E)`$, define the explicit constant
```math
M_{\delta,S}=c_S v_r^2\delta^r\,r!\,b/B_S .
```
Then for all sufficiently divisible $`k`$ the desired strong formula is equivalent to
```math
\boxed{\displaystyle
         \sum_m\frac{g((\log m)/T)}m
                  \big(P_m-M_{\delta,S}Q_m(0,0)\big)=o(T^{r+1}).} \tag{7}
```
This follows from (5) and (6) since $`h_k=\#\mathrm{Ш}(E)`$ for any $`k`$ divisible by its exponent. Both terms use the **same coefficients** $`Q_m`$, and the test in (7) is finite at every $`T`$. The archimedean and Tamagawa constant in $`M_{\delta,S}`$ has been supplied by the target. Establishing (7) requires a reason for that normalization.

Here is an exact obstruction to inferring (7) from the symmetries and primitive data alone. Fix one prime $`p\notin S`$ and add
```math
\lambda D_{p,2}(u)D_{p,2}(v)
```
to $`K_{p^2}`$, extending the new coefficients multiplicatively as before. This preserves both Fourier symmetries (2), **all** values with even one primitive column, every $`P_m`$, and the entire single-column slice through a primitive split vector. In (3) it changes the local Euler factor from $`F_p(s)=(1-a_p p^{-s}+p^{1-2s})/(1-p^{-s})`$ to $`F_p(s)+\lambda p^{-2s}`$. Since $`F_p`$ has no zeros or poles on $`\Re s\ge1`$, the leading constant in (5) is multiplied by $`1+\lambda p^{-2}/F_p(1)`$. The resulting series need not be the Hasse–Weil reciprocal of a different elliptic curve. This example only separates the Fourier and primitive constraints from the use of the prescribed elliptic Euler factors. It does not decide (7) for (1).

The remaining task is to use arithmetic beyond these constraints to compare the two pieces of the full lattice sum. One possible place to look is the contribution of matrices whose columns have nontrivial common prime content, since those are exactly where the displayed deformation is visible.

## 6. Imposing projective data at every depth

There is a way to remove the freedom to change the origin while keeping the primitive data fixed. In level $`n`$, put $`P(n)=\mathbb P^1(\mathbb Z/n\mathbb Z)`$, with $`P(1)`$ a singleton. For $`x\in P(n)`$ let $`l_{x,n}(u)=\mathbf1_{[u,x]=0\bmod n}`$. Require the coefficient to belong to the span of $`l_{x,n}(u)l_{y,n}(v)`$. On primitive residue columns these products are the indicator basis of $`P(n)^2`$. Thus a member of the span is determined uniquely by primitive data. Every member is fixed under both Fourier symmetries, since a rank-one direct summand is its own symplectic annihilator. Its value at zero is the **sum**, without a normalizing divisor, over $`P(n)^2`$.

Use the same prime coefficient (1), already in that span. At each higher prime power replace (1) by
```math
K^*_{p^j}(u,v)=\frac{n_p}{N_p p^{j-1}}
          \sum_{\substack{x\in P(p^j)\\ x\bmod p\in\mathcal N_p}}
                              l_{x,p^j}(u)l_{x,p^j}(v)
                                  \quad (j\ge2).                   \tag{8}
```
Write $`K^*_n`$ for the resulting multiplicative family, retaining the same vanishing at $`S`$. Each direction lifts $`p^{j-1}`$ ways, so the value at the origin in (8) is $`n_p`$. In particular (2) and (3) are unchanged, and now
```math
U_n:=\sum_{x,y\in P(n)}K_n^*(x,y)=K_n^*(0,0).             \tag{9}
```
At $`p^j`$, on primitive columns the new term is at most $`O(p^{1-j})`$ and supported where $`p^j\mid[u,v]`$. It vanishes whenever even one column is split. For nonzero determinant, (4) still holds with $`Q^*_m=\sum_{nj=m}(-1)^{j-1}K_n^*`$. In fact in the proof replace $`1+K_p x`$ in $`H_p`$ by the whole local polynomial in $`x`$. At $`p\mid[u,v]`$ the change in the coefficient absolute norm at $`3/4`$ costs at most $`O(\sum_{j\ge2}p^{1-j-3j/4})`$, summable over all primes, and elsewhere there is no change. For a split pair $`c_S`$ remains the same.

We can now express the desired comparison using only projective pairs. For $`T>1`$ take $`X=e^{\delta T}`$, with $`\delta`$ as in §4, and define
```math
\begin{split}
   \omega_T(n)&=\sum_{j\ge1}\frac{(-1)^{j-1}}{nj}\,
                              g\big(\log(nj)/T\big),\\
   V_n(X)&=\frac1{|\mathcal S_k|}\sum_{\xi\in\mathcal S_k}
       \frac{a_k^2}{e_\xi^2}
        \sum_{\substack{u,v\in\mathbb Z^2\ \rm primitive\\
                \max(\|u\|,\|v\|)\le X,\ [u,v]\ne0}}
                f_\xi(u)f_\xi(v)\,K_n^*([u]_n,[v]_n).
 \end{split}
```
Here a primitive integral column projects to an element of $`P(n)`$ at every modulus. All these sums are finite. Set $`I_0=\int g`$. We obtain
```math
\begin{split}
    T^{-r-1}\sum_n\omega_T(n)U_n
       &\ \longrightarrow\ (\log2) B_S I_r/(r! C_E),\\
    T^{-r-1}\sum_n\omega_T(n)V_n(X)
       &\ \longrightarrow\ (\log2)c_S I_0 v_r^2\delta^r
                                           \frac{d^2}{R_E h_k}.
 \end{split}                                                       \tag{10}
```
The first line is (5) by (9). For the second, the same proof as (6) works with the fixed cutoff $`X`$ since $`X\le m^\delta`$ on the support. The main term uses the same count at $`\log X=\delta T`$ throughout, hence $`I_0`$ instead of $`I_r`$.

Under the hypotheses of §5 the remaining estimate is, for sufficiently divisible $`k`$,
```math
\boxed{\displaystyle
    \sum_n\omega_T(n)
       \left(V_n(X)-\frac{I_0}{I_r}M_{\delta,S} U_n\right)
                                            =o(T^{r+1}).}        \tag{11}
```
Thus both sums in the comparison use the same function on the same finite projective sets. One sums over all residue pairs, the other over the reductions of bounded rational pairs with a fixed Selmer weight.

The restriction to the span removes the specific deformation of §5. It does not determine the weights on the inert directions from their rationally split restrictions. For example, multiplying (8) at one fixed prime and depth by $`1+\lambda`$ changes (9) and the analytic term of (10). This also changes primitive data, yet it leaves $`c_S`$ and the leading arithmetic term unchanged. Any proof of (11) must use information about the actual curve entering the weights.
