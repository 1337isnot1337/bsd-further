# A uniqueness theorem for a polynomial height formula

Here is a sufficient criterion for rationality of the leading coefficient divided by the period and regulator. It concerns **regular polynomial expressions**, including arbitrary sums of products. It does not assume invariance under changing the Mordell–Weil basis. A formula of the stipulated type for the analytic leading coefficient has not been obtained.

## 1. The matrix and the two choices

Let $`P_1,\dots,P_r`$ be a full free basis of $`E(\mathbb Q)`$ modulo torsion, with $`r>0`$. Use the rational third-kind differentials $`\alpha_i`$, the minimal invariant differential $`\omega`$, and the auxiliary point $`X`$ of the height note. Use the open curve with all the poles removed. Choose a conjugation-invariant rational lift $`\delta`$ of the real period cycle, by averaging a lift with its conjugate. Similarly let $`\beta_j`$ be an invariant rational relative path with boundary $`[X+P_j]-[X]`$. Put
```math
a=\int_\delta\omega=\Omega_E/c_\infty,\qquad
 x_j=\int_{\beta_j}\omega,\qquad
 U_i=\int_\delta\alpha_i,\qquad
 Z_{ij}=\int_{\beta_j}\alpha_i+F_{ij}.
```
Here $`c_\infty`$ is the number of real components and $`F_{ij}`$ is the negative sum of the finite local pairings for the divisors $`(P_i)-(O)`$ and $`(X+P_j)-(X)`$. These are explicit rational linear combinations of logarithms of primes. For a rational differential the imaginary-normalized correction is $`-U_i\omega/a`$, since real parts vanish automatically on anti-invariant cycles. Thus the height matrix $`B`$ satisfies
```math
M=\begin{pmatrix}a&x\\U&Z\end{pmatrix},\qquad
 B=Z-Ux/a,\qquad \det M=a\det B.                                   \tag{1}
```
Here $`x`$ is a row and $`U`$ a column. In particular the lower-right block need not itself be symmetric.

Changing $`\alpha_i`$ to $`\alpha_i+s_i\omega`$ adds $`s_i`$ times the top row to row $`i`$ below it. Changing $`\beta_j`$ to $`\beta_j+t_j\delta`$ adds $`t_j`$ times the first column to column $`j`$ after it. Both changes are available with arbitrary rational parameters. The finite corrections stay fixed. Jointly the replacements are
```math
x'=x+at,\qquad U'=U+as,\qquad
 Z'=Z+sx+Ut+ast=B+U'x'/a.                                         \tag{2}
```

## 2. Rigidity

**Proposition.** Let $`f`$ be a polynomial with rational coefficients in the entries of $`M`$, homogeneous of degree one in the first row and of total degree $`r`$ in the remaining rows. Suppose its numerical value is unchanged by (2) for every rational $`s,t`$. Assume the upper-triangular entries of $`B`$ are algebraically independent over $`\mathbb Q`$, as in the conditional height result. Then
```math
f(M)=q\, a\det B,\qquad
 q=f\left(\begin{pmatrix}1&0\\0&I_r\end{pmatrix}\right)\in\mathbb Q.
                                                                    \tag{3}
```
Without any period hypothesis the conclusion holds identically if the invariance is known as a polynomial identity on the locus $`a\ne0`$, $`Z-Ux/a`$ symmetric.

**Proof.** Rational parameters are Zariski dense, so (2) yields invariance for arbitrary complex parameters at the given numerical matrix. It allows both $`x'`$ and $`U'`$ to be chosen freely. Define $`F(S)=f(1,0,0,S)`$ on symmetric matrices, listing the four blocks in order. Comparing against $`x'=U'=0`$ and scaling the first row by $`1/a`$ gives
```math
f(1,b,v,B+vb)=F(B)                             \tag{4}
```
for every row $`b`$ and column $`v`$. Each coefficient in $`b,v`$ in the difference in (4) is a rational polynomial in the entries of $`B`$. By independence, (4) holds with $`B`$ replaced by a formal symmetric matrix $`S`$. Under universal invariance this step is immediate.

For symmetric $`T`$, any column $`v`$ and scalar $`z\ne0`$, set $`S=T-z^{-1}vv^{\mathsf T}`$ and $`b=z^{-1}v^{\mathsf T}`$ in (4). By first-row homogeneity,
```math
f(z,v^{\mathsf T},v,T)=z F(T-z^{-1}vv^{\mathsf T}).        \tag{5}
```
The left side is regular at $`z=0`$. Thus the polynomial $`F(T+u vv^{\mathsf T})`$ has degree at most one in $`u`$. This is where polynomiality on the whole matrix, including vanishing first entry, is used.

Fix an invertible matrix $`V`$ with columns $`v_i`$. The polynomial
```math
F\bigl(V\operatorname{diag}(u_1,\ldots,u_r)V^{\mathsf T}\bigr)
```
is separately affine in every $`u_i`$. By total homogeneity it is a multiple of $`u_1\cdots u_r`$. Hence $`F`$ vanishes on every singular symmetric matrix by diagonalization by congruence over the complex numbers. The singular symmetric matrices form the irreducible hypersurface parametrized by $`WW^{\mathsf T}`$ for $`r`$-by-$`(r-1)`$ matrices $`W`$. Its determinant equation is reduced since the derivative at $`\operatorname{diag}(1,\ldots,1,0)`$ in the last diagonal entry is one. Consequently $`F=q\det`$, and evaluation at $`I_r`$ gives $`q`$. This proves (3).

The same calculation gives two additional tests. With bottom degree larger than $`r`$, the separately affine polynomial is zero. With first-row degree $`k`$, regularity bounds the degree along every symmetric rank-one direction by $`k`$, and the maximal nonzero bottom degree is $`kr`$. At that degree the same argument first gives divisibility by the determinant. Dividing lowers the degree along each rank-one direction by one on the open set where the determinant varies linearly with nonzero slope, hence everywhere by polynomial identity. Induction gives a multiple of $`\det^k`$.

## 3. What the result would suffice to prove

Suppose an independent calculation expressed $`C_E=L^{(r)}(E,1)/r!`$ by such an $`f`$, unchanged for the two choices above. Then the rationality part of strong BSD would follow. The exact formula would reduce to the single evaluation
```math
f(I_{r+1}) =
   c_\infty\,\frac{\#\mathrm{Ш}(E/\mathbb Q)\prod_p c_p(E)}
                    {|E(\mathbb Q)_{\rm tors}|^2}.                 \tag{6}
```
The coefficient on the left is the sum of the coefficients of those monomials supported entirely on diagonal entries. It is unrelated to numerical approximation of a transcendental height determinant. For instance an integral polynomial would force the coefficient to be an integer, so denominators in a proposed integral construction must be tracked.

The regularity condition is substantive. For $`r\ge2`$, $`a\prod_i (Z-Ux/a)_{ii}`$ has both homogeneities and both invariances wherever $`a\ne0`$, yet it has a pole in (5) and is not the required determinant. The criterion gives neither polynomiality of a logarithmic Mellin integral nor a calculation of (6). In particular one cannot invoke the period orbit hypothesis to produce the expression $`f`$.
