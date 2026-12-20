# A nonreal zero of the local incidence scalar

Take the normalization and the four-dimensional continuation of [`incidence-four.md`](incidence-four.md), denoted below by (F). Write $`Y^*=(f^*,a^*,b^*,c^*)^{\mathsf T}`$ for its pencil-normalized vector, $`Y^0`$ for the formal normalization with zero mean at every positive tie, and $`c_p(q)`$ for the scalar in $`Y^*=c_p(q)Y^0`$. Thus $`c_p(0)=1`$, and (F15) continues $`c_p`$ holomorphically to $`|q|<1`$.

**Claim.** At $`p=3,\ n_p=7`$, the function $`c_3`$ has a conjugate pair of nonreal zeros in $`|q|<9/10`$. Consequently the zero-mean tie normalization has genuine poles in the disk. This says nothing about the absence or presence of zeros on $`0<q<1`$.

An example is the model of $`y^2+y=x^3-x`$ from §2 of [`incidence-audit.md`](incidence-audit.md),
```math
F(v,w)=v_0^2w_1^2-v_0v_1w_0^2-v_1^2(w_0w_1+w_1^2).
```
Both projection quadratics are primitive in every direction modulo $`3`$. Their discriminants $`4x^3-4x+1,\ w^4+4w+4`$ as binary quartics have simple roots. In the first case the affine derivative is $`-1`$ and the root at infinity is simple. In the second the derivative is $`w^3+1`$ and its root $`-1`$ gives quartic value one. This also verifies smoothness by completing the square in local charts. The first discriminant equals one at all three finite field elements and vanishes at infinity. Thus $`n_p=7`$, $`a_p=-3`$.

The certificate uses the two bounds
```math
\log\max_{|q|=R}|c_3(q)|<1500,\qquad
 \left\lfloor \frac{R^{70}}{2}[q^{70}]\log c_3(q)\right\rfloor=3496,
 \qquad R=\frac9{10}.                                             \tag{1}
```
The Taylor logarithm is the germ at zero. No numerical location of any root is required.

## 1. The logarithm test

If all zeros $`\alpha`$ in $`|q|<R`$ were real, divide $`c_3`$ by the product with multiplicity of
```math
B_\alpha(q)=\frac{\alpha-q}{R(1-\bar\alpha q/R^2)}.
```
There are finitely many such zeros by continuation past the circle. Each factor has modulus one on $`|q|=R`$, and $`|B_\alpha(0)|<1`$. The resulting function has a logarithm $`g`$ in the open disk with $`\Re g\le1500,\ \Re g(0)\ge0`$. For $`n>0`$, take the $`n`$-th Fourier coefficient of the positive harmonic function $`1500-\Re g`$ on a smaller circle. Its absolute value is at most its mean, so by passage to the limit
```math
\frac{R^n}{2}|[q^n]g|\le1500.
```
For real $`\alpha`$ and even $`n>0`$, the coefficient $`[q^n]\log B_\alpha=(-\alpha^{-n}+\alpha^n/R^{2n})/n`$ is negative. Adding these contributions back contradicts the second bound in (1). Conjugation preserves the zeros by the real Taylor coefficients.

## 2. An explicit bound on the circle

Use $`\lambda=1/3,\ \eta=\sqrt\lambda`$ and the coordinates
$`B=x^2,\ C=y/x,\ A=q/y^2`$ from (F9). Throughout this section $`|q|=R`$. In (F15) take $`|y|=\sqrt R`$ and deform the $`x`$-circle from one to $`R^{1/4}`$. All the positive root monomials in (F9) remain of modulus at most one during this deformation. For each such $`x`$ on the new circle we bound the constant term of $`Y^*`$ in $`y`$.

The candidate poles outside $`|y|=\sqrt R`$ are
```math
y_j=q^{-j}y_0,\quad j\ge0,\qquad
 y_0\in\{3x,3/x,\ \pm\sqrt3,\ \pm\sqrt{3/q}\}.                    \tag{2}
```
Their moduli are distinct apart from the sign pairs. For example the ratio between the two mixed starting radii is $`R^{1/2}`$, and a mixed radius cannot coincide with a square radius since
```math
\frac{R^{-19/4}}{\sqrt3}<0.999,\qquad
 \frac{R^{-21/4}}{\sqrt3}>1.001.                                  \tag{3}
```
Here $`19/4,21/4`$ are consecutive members of $`\mathbb Z\pm1/4`$. The inequalities follow by fourth powers. The residue vector at a pole is taken after multiplying by $`1-\lambda m`$, with $`m`$ its root monomial in (F9). The integral of $`Y^*\,dy/(2\pi i y)`$ equals the sum of these vectors divided by the respective $`y`$-degrees one or two of $`m`$. Indeed one may close on circles of radii $`rR^{-j}`$ avoiding the finitely many classes of pole radii. Iteration of (F13) gives faster than polynomial decay on those circles since both end matrices are $`O(|y|^{-2})`$ at infinity and the other two are bounded. The two minus signs from the outer contour and from differentiation of $`1-\lambda m`$ cancel.

### Initial residues

The following notation describes the vectors at $`y_0`$. Let $`U`$ denote the vector $`u`$ of (F7), and $`W(\alpha,\beta)`$ the product in (F12), with $`\alpha\beta=q`$. Let $`H_B(s)`$ be the vector $`(1-\lambda^2)(f^*,a^*,0,0)^{\mathsf T}`$ using (F11) at $`x_0=s`$, and let $`H_A(s)`$ interchange the middle entries. Write $`M_X,M_Y,M_D`$ as in (F7). In the table only, the letters on the right stand for
```math
D_1=M_D(y_0/x),\qquad E=M_Y(y_0^2),\qquad D_2=M_D(xy_0).
```
Transport to the simple walls gives
```math
\begin{array}{c|l}
 y_0 & \text{residue vector}\\ \hline
 3x & U\,W(\lambda q/x^2,3x^2)\\
 3/x & D_1 E\,U\,W(3q/x^2,\lambda x^2)\\
 \pm\sqrt3 & D_1 H_B(\sqrt\lambda\, y_0 x)\\
 \pm\sqrt{3/q} & D_1 E D_2 H_A(\sqrt\lambda\, qy_0/x).
\end{array}                                                       \tag{4}
```
Indeed the successive substitutions $`D,Y,D,X`$ take the arguments $`(x,y)`$ to $`(y,x),(1/y,x),(x,1/y),(x,qy)`$. The simple monomials encountered are $`y/x,y^2,xy,qy^2`$, respectively.

Here are bounds for (4) in the maximum norm. For any product $`\prod_{j\ge0}(1-z q^{dj})`$, with $`|z|\le0.95,\ d\ge1`$ an integer, the product and its inverse have modulus at most $`e^{30}`$. Indeed the absolute logarithm is bounded by
```math
\sum_{k\ge1}\frac{|z|^k}{k(1-R^{dk})}
          \le -10\log(0.05)<30.
```
The same holds for truncated products. In
```math
W(\alpha,\beta)^{-1}
 =\prod_{j\ge1}(1+q^j)(1+\lambda q^j)
     \prod_{j\ge0}\prod_{\xi=\alpha,\beta}
                   (1-q^j\xi)(1-\lambda q^j\xi)
```
one of $`|\alpha|,|\beta|`$ equals $`3\sqrt R`$, the other $`\sqrt R/3`$. Only the first of these requires an exception. For its first twenty factors use $`|1-3R^{j+1/2}|>0.001`$, since $`3R^{19/2}>1.001,\ 3R^{21/2}<0.999`$. The remainder has starting modulus below $`0.95`$. Thus $`|W|<e^{320}`$.

For the other two rows of (4), the arguments $`s`$ of $`H_B,H_A`$ satisfy $`|s|=R^{1/4}`$. Use (1)–(2) of [`q-hahn.md`](q-hahn.md), with $`a=a_p/\sqrt3=-\sqrt3`$. Set $`b_{-1}=0,\ b_n=t_n/(\eta q)^n`$, so $`b_0=1`$. The recurrence becomes
```math
\begin{split}
 b_{n+1}&=((a+\epsilon_n)b_n-b_{n-1})/d_n,\\
 \epsilon_n&=\eta q^{n+1}(1-\lambda+\lambda(1+q)q^n),\\
 d_n&=(1-q^{n+1})(1+\lambda q^{n+1})(1-\lambda^2 q^{2n+3}).
 \end{split}                                                       \tag{5}
```
Thus $`|\epsilon_n|\le R^{n+1}`$, $`|1-d_n|\le 2R^{n+1}`$ by expansion, and $`|1/d_n|\le16`$, improved to two for $`n\ge10`$ by bounding each factor separately. The matrix carrying $`(b_n,b_{n-1})^{\mathsf T}`$ forward has norm at most $`64`$. For $`n\ge10`$ it differs from
```math
M=\begin{pmatrix}a&-1\\1&0\end{pmatrix}
```
by at most $`14 R^{n+1}`$. All powers of $`M`$ have norm at most four. Indeed the two eigenvalues have modulus one and difference of modulus one, and the eigenvector matrix with columns $`(\xi,1)^{\mathsf T}`$ and its inverse have norms at most two. Expanding the matrix product in the differences from $`M`$, and bounding each intervening power by four, gives
```math
|b_n|\le 4\cdot64^{10}
       \prod_{j\ge10}(1+56R^{j+1})
      \le 4\cdot64^{10}\exp(560R^{11})<e^{222}.
```
In particular $`\sum |t_n|<e^{224}`$.

For $`s`$ and $`1/s`$, both factors of the Newton polynomial $`P_n`$ and both factors of the product $`D`$ in the same note satisfy the $`e^{30}`$ bound. The two factors of $`D(\sqrt3)`$ satisfy it as well. Hence
```math
|h^*(s)|,\ |h^*(1/s)|\le e^{224+6\cdot30}=e^{404}.
```
In (F11), $`|C_0(s)|\le40,\ |1/\ell|<e^{121}`$, using the four products of (12) in [`incidence-recursion.md`](incidence-recursion.md) with $`1-z,\ 1-z^2`$ included as their initial factors. Thus $`\|H_A(s)\|,\|H_B(s)\|<e^{540}`$.

### Transport

Let
```math
\mathcal T(x,y)=M_D(y/x)M_Y(y^2)M_D(xy)M_X(qy^2).
```
By (F13), each initial vector at $`y_0`$ propagates to $`y_j`$ by multiplication in succession by $`\mathcal T(x,y_1),\ldots,\mathcal T(x,y_j)`$. At $`j\ge1`$ both end arguments have modulus at least $`3R^{-1}R^{-2(j-1)}`$. Each end matrix then has norm at most $`10R^{2(j-1)}`$, directly from (F7). The initial end matrices actually used in (4) satisfy the same bound with $`j=1`$.

For every mixed argument $`T`$ occurring in this transport or in the prefactors of (4),
```math
\big||T|/3-1\big|>0.001 .
```
For starting radii $`3|x|,3/|x|`$ the ratios $`|T|/3`$ that occur are at least $`R^{-1/2}`$. For the square radii use (3). The projection $`P=Uv^{\mathsf T}/(1+\lambda)`$ of (F7) has norm below two here. Hence
```math
\|M_D(T)\|
  =\left\|I-P+\frac{T-\lambda}{1-\lambda T}P\right\|
  \le 3+2\left(3+\frac{3+\lambda}{0.001}\right)<10^4 .
```
Each initial vector is consequently bounded by $`e^{600}`$, and the transport matrices have norms at most $`10^{10}R^{4(j-1)}`$. Summing the six strings of residues gives an upper bound on the $`y`$ integral of
```math
6 e^{600}\sum_{j\ge0} \exp(24j-0.2j(j-1))<e^{1500}.
```
For example the exponent is at most $`733`$ by completing the square, and for $`j\ge130`$ the successive ratios are at most $`e^{-28}`$. Taking the remaining angular average proves the first part of (1).

### A shorter bound using the diagonal expansion

There is a second way to check the first inequality in (1). It uses the later expansion in [`incidence-diagonal.md`](incidence-diagonal.md) (2)–(4). The expansion is derived independently of the zero calculation.

On $`|q|=9/10`$, for $`|a|\le9/10`$ and any finite or infinite $`k`$, both $`(a;q)_k`$ and its inverse have modulus at most $`e^{24}`$. Indeed the logarithm of either modulus is at most
```math
\sum_{j\ge0}-\log(1-|a|(9/10)^j)
                  \le10\log 10<24 ,
```
by convexity of $`-\log(1-x)`$. The same bound applies if $`a`$ varies inside that disk with $`q`$.

In the notation of that expansion, each $`h_j`$ costs two factors, the denominator of $`J_n`$ in the constant-term integral costs two, and $`P_n`$ is a sum of $`n+1`$ terms with four factors each. Thus $`|J_n|\le(n+1)e^{144}`$. Factoring the quadratic $`F`$ using the Hasse bound gives $`|L(q)|\le e^{240}`$ from ten factors and $`|D_n|\le(5/4)e^{144}`$ from six factors and the extra quotient $`(1-\lambda^2q^{2n})/(1-\lambda^2)`$. All the arguments satisfy the indicated modulus bound since $`\lambda=1/3`$ and the two reciprocal roots of $`F`$ have modulus $`1/\sqrt3`$. The constant-term series therefore gives
```math
|c_3(q)|\le \tfrac54 e^{672}
                      \sum_{m\ge0}(2m+1)^2\,10^{-m}<e^{675}.
```
This also gives (1) with 675 in the first inequality. The integer test in §3 is unchanged.

## 3. Exact Taylor arithmetic

The following finite calculation uses the vector equations of (F7). Put $`y_{ijk}=[A^i B^j C^k]Y^0`$, taking zero for any negative index. By exchanging $`A,B`$ and the middle entries it suffices to use $`i\ge j`$. When $`k>i+j`$, clear $`1-\lambda C`$ in the $`D`$ equation to obtain, with $`h=2(i+j)-k`$,
```math
y_{ijk}=\lambda y_{ij,k-1}+ y_{ijh}-\lambda y_{ij,h+1}
                      +Uv^{\mathsf T}(y_{ij,h+1}-y_{ijh}).          \tag{6}
```
Otherwise if $`2i>k`$, use $`X`$. The first and third entries are those of
```math
y_{k-i,j,k}+\lambda(y_{i-1,j,k}-y_{k-i-1,j,k}),
```
and the second and fourth are those of $`y_{k-i-1,j,k}`$. The remaining case is $`i=j,\ k=2i`$. The first entry is $`{\bf1}_{i=0}`$. Entries two and four are those of $`y_{i-1,j,k}`$ and entry three equals entry two. These are the two end equations at a tie. Substituting the zero-mean tie condition makes this algorithm triangular.

Write $`W_i^0`$ for the diagonal coefficient $`[\alpha^i\beta^i]`$ of the weak residue for $`Y^0`$, using the first entry and dividing by $`\omega=21/16`$. At $`k>4i+1`$, (6) is a geometric tail at indices $`i,j=i`$. Taking the residue at $`C=3,\ A=\lambda\alpha,\ B=\lambda\beta`$ gives
```math
W_i^0=\frac{3^{2i+1}}{\omega}(y_{ii,4i+1})_1.
```
Since $`q=\alpha\beta`$ on the wall, (F12) yields the scalar identity of germs
```math
c_3(q)\sum_{i\ge0}W_i^0 q^i
                    =\sum_{i\ge0}[\alpha^i\beta^i]W(\alpha,\beta)q^i.   \tag{7}
```

The companion file [`incidence-zero-check.py`](../checks/incidence-zero-check.py) evaluates (6)–(7) through $`i=70`$ by integer arithmetic. Here are the scalings and checks. Put
```math
G_{ijk}=3^{i+j}768^k y_{ijk},\qquad D_*=336\cdot768^4 .
```
In this example $`768Uv^{\mathsf T}=(21,16,16,16)^{\mathsf T}(16,3,3,37)`$. For $`h\ge-1`$ the nongeometric part of (6) becomes
```math
768^{k-h-2}
   \big(768^2 G_{ijh}-256 G_{ij,h+1}
       +(768Uv^{\mathsf T})(G_{ij,h+1}-768G_{ijh})\big).
```
The exponent is nonnegative. The geometric term is $`256G_{ij,k-1}`$. In the $`X`$ equation, the first and third entries are those of
$`G_{i-1,j,k}+3^{2i-k}(G_{k-i,j,k}-G_{k-i-1,j,k})`$
and the others come from $`3^{2i-k+1}G_{k-i-1,j,k}`$. Thus the arrays are integral. It suffices to retain $`k\le140`$ except while taking the tail of a diagonal row, since $`2i>k`$ is needed for any strict $`X`$ step.

For $`i\ge1`$, $`D_*^i W_i^0=336^{i-1}(G_{ii,4i+1})_1`$. For the right hand side of (7), multiply the two-variable series by the successive reciprocal factors of $`W`$ by geometric summation, retaining coefficients with both indices at most 70. Scaling each coefficient by $`3^{i+j}`$ makes this calculation integral as well. The diagonal is then rescaled by $`(D_*/9)^i`$. After division in (7), put
```math
C_i=D_*^i[q^i]c_3,\qquad
     L_i=i C_i-\sum_{j=1}^{i-1} L_j C_{i-j}
        =i D_*^i [q^i]\log c_3 .
```
The first terms of $`c_3`$ are $`1-299q/144+1423q^2/1296-4769q^3/11664`$. The floors of $`9^i L_i/(2 i (10D_*)^i)`$ at $`i=58,68,70`$ are $`562,2439,3496`$. This proves the second part of (1) with a finite computer check. No floating point approximations enter that check.

## 4. Consequences for normalization

The pencil-normalized vector remains nonzero at each zero of $`c_3`$, by its prescribed weak residue at generic arguments in (F12). The same holds for the angular and spectral vector by §5 of (F). Thus $`Y^0=Y^*/c_3`$ has genuine poles, including as a vector on the spectral torus for $`t^2=q`$. This rules out a zero-free assertion valid for every good odd prime throughout the complex disk. One can exclude this prime in a finite exceptional set. The diagonal expansion treats the positive real axis up to the boundary.

For the global comparison in [`affine-residues.md`](affine-residues.md), let a common scalar $`D(u)`$ multiply the incidence family, $`u=a+b+s-2`$. Work first where this is holomorphic and nonzero. Each of the coefficients $`T,N,R`$ of that note is multiplied by $`D(u)`$. For $`N`$ this follows in the coordinates of (1) there with $`u`$ fixed. For $`T`$ and $`R`$, take the indicated residues on generic points of the simple divisors before restriction. Derivatives of $`D`$ do not contribute. Hence the two factors in the numerator of $`T^2/(NR)`$ cancel the two in the denominator. This identity persists wherever both quotients continue meromorphically, including at common isolated zeros or poles of a scalar.

The cancellation applies to finite changes of local normalization and to an infinite scalar product when defined on a common initial open set. It gives no holomorphic continuation of the individual zero-mean tie weights through the poles just exhibited. Even proving nonvanishing of every scalar on the real axis would leave (6) of the residue note unchanged. The independent evaluation of the limit in terms of periods, Tamagawa numbers and locally soluble torsors still requires an arithmetic input.
