# Audit of two pencils on the same curve

**Partial check of sections 1–3.** Uniqueness with the initial series fixed leaves open whether the reflection equations determine the normalization. This audit does not compare the global incidence residue with the double height residue.

I use the numbering of [`incidence-recursion.md`](incidence-recursion.md) (R), [`incidence-symmetrizer.md`](incidence-symmetrizer.md) (S) and [`incidence-tube.md`](incidence-tube.md) (T). Here $`p`$ is odd, the incidence model is smooth with finite projections modulo $`p`$, $`\lambda=p^{-1}`$, $`A=p^{1-2a}, B=p^{1-2b}, C=p^{1-s}`$, $`q=ABC^2=p^{-2u}`$, $`u=a+b+s-2`$. A local integral without probability normalization uses $`d\ell`$ of total mass $`1+\lambda`$. A conditional expectation or $`P_i`$ uses probability.

## 1. Local reflections

**PROVED — R (1)–(3), as covariance conditions on the weight.** They are requirements for the chosen reflected series. An arbitrary divisor weight need not satisfy the two Fourier conditions.

Use the conductor-zero character and self-dual volume on the vector plane with determinant pairing. For a unit frequency $`y`$, split the transform of $`\|v\|^{-2a}f([v])`$ into $`v=p^l v_0`$ with $`v_0`$ primitive. The shell scalar is $`p^{(2a-2)l}`$. For $`f=1`$ the primitive integral is $`1-p^{-2}`$ at $`l\ge0`$, $`-p^{-2}`$ at $`l=-1`$, and zero lower down. Their sum is
```math
\frac{1-p^{-2}}{1-p^{2a-2}}-p^{-2a}
    =\frac{1-\lambda A}{1-\lambda/A}.
```
For a pure depth $`r>0`$, integration vanishes unless $`l=-r`$, by averaging on parents for $`l>-r`$ and complete character cancellation on the lifts for $`l<-r`$. Summing scalar units on a line modulo $`p^r`$ gives $`p^r{\bf1}_{p^r\mid[v,y]}-p^{r-1}{\bf1}_{p^{r-1}\mid[v,y]}`$. The latter term sums to zero. Dividing by $`p^{2r}`$ leaves $`p^{-r}f(y)`$. Including the shell scalar gives $`A^r f(y)`$. This also proves the finite Fourier identity used in T.

Fourier homogeneity changes $`a`$ to $`1-a`$. Keeping $`u`$ fixed with $`b`$ fixed changes $`s`$ to $`s+2a-1`$, hence $`A\to A^{-1}, C\to AC`$. The same computation in $`w`$ gives $`Y`$. In a quadratic fiber the divisor polynomial at a direction of valuation $`d<\infty`$ reverses in degree $`d`$ at $`i=j=0`$. For the lattice with prescribed vector multiplied by $`p^i`$, the degree becomes $`2i+d`$ by the index computation below. The other coordinate contributes $`2j`$ in the joint covariance. Equivalently $`|F|^{1-s}=C^{-d}`$ on primitive representatives and homogeneity of bidegree $`(2,2)`$ shifts each height exponent by $`s-1`$ when $`s\to2-s`$. Thus $`D`$ sends $`(A,B,C)`$ to $`(AC^2,BC^2,C^{-1})`$. The off-curve quotient in the unweighted variable is $`C^{-d}`$, not a valuation of the discriminant of the pencil. The order reflection $`s\to1-s`$ on a single angular mean is a different, composite operation.

At fixed $`j,k`$, writing $`f(A)`$ for a depth component, $`A^k f(1/A)=A^r f(A)`$ at positive depth. For depth zero it is $`(1-\lambda A) f(A)`$ that reverses in degree $`k`$. These give exactly R (2), including negative-index zeroes. The third reflection reverses $`k`$ in degree $`2i+2j+d`$. No equation by evaluation of $`C^{-d}`$ is imposed on the curve.

## 2. Existence, uniqueness and independent coefficient test

**PROVED — R §5.** For $`Q=ax^2+bxy+cy^2`$ the matrix with rows $`(0,-c),(a,b)`$ satisfies $`[v,Tv]=Q(v)`$. If $`Q`$ is primitive, evaluation at the two basis vectors and their sum finds an $`e`$ with unit $`Q(e)`$. Then $`e,Te`$ identify the lattice with $`\mathcal R=\mathbb Z_p[T]`$. The least stable lattice containing $`h=p^i v`$ is $`h\mathcal R`$, of index $`p^{2i+d}`$ by the two columns $`h,Th`$. For finite $`d`$, $`h`$ is invertible in the rational algebra even in the repeated-root case. The coefficient-of-$`T`$ form $`\ell(xy)`$ is unimodular with matrix $`\left(\begin{smallmatrix}0&1\\1&b\end{smallmatrix}\right)`$. Its twist $`\ell(h^{-1}xy)\bmod\mathbb Z_p`$ has radical exactly $`h\mathcal R`$ on $`\mathcal R`$. Complements in the quotient are stable by associativity and exchange index exponents $`k,2i+d-k`$. This proves the reversal for the count weighted by $`\lambda^i`$.

Removing a common factor $`p^e`$ from a stable lattice costs $`(\lambda AC^2)^e`$ in its series. A primitive sublattice of index $`p^t>1`$ is the inverse image of a free line modulo $`p^t`$, stable precisely when that line is a root of $`Q`$. For the remaining vector $`p^r v`$ it must agree with the line of $`v`$ through depth $`t-r`$ if positive. Thus the count times $`\lambda^r`$ equals the depth $`t-r`$ mean of the root indicator for $`r<t`$, and $`(1+\lambda)\lambda^{r-t}`$ times its full mean otherwise. Summing these terms gives $`\sum_{r=0}^{t-n} A^r`$ on depth $`n>0`$ times the corresponding root component. On constants the cleared factor is $`1+(1-\lambda)\sum_{r=1}^{t-1} A^r+A^t`$ for $`t>0`$, and 1 at $`t=0`$. Reversal is exact. The common-factor denominator $`1-\lambda AC^2`$ is Fourier invariant. For content $`p^m`$ the auxiliary multiplier $`((1+C)(1+AC))^m`$ is Fourier invariant and has divisor ratio $`C^{-m}`$. This extension need not count stable lattices for the nonprimitive form.

**PROVED — R §§1–4, 6–7.** At a visited $`(k,i,j)`$, put $`R_0=k-2i,S_0=k-2j`$. Earlier positive-depth data prescribe precisely $`r>R_0`$ in the first coordinate. If $`R_0<0`$ the earlier cleared constant data prescribe the mean as well. Beyond $`i=k`$ only the geometric tail remains. The two forced parts commute on their overlap by substitution of the earlier equations in the other coordinate. Thus $`X+E_{R_0}^vY`$ gives the forced part and the free part is constant on the product cells, or zero if a depth is negative. The backward divisor test concerns $`d<R_0+S_0`$. Valuations $`\ge k>0`$ in a surviving depth-$`k`$ cell can all be realized by varying a coordinate with unit derivative.

For consistency fix $`j,w`$ and work first with the two equations in $`A,C`$. A first discrepancy can only be a combination of depth-$`R_0`$ balls in $`d\ge M=2k-2i-2j`$. Center such a ball at the first vector and set $`g=\operatorname{diag}(1,p^{R_0})`$. The form $`Q'=p^{-M}Q(g\,\cdot)`$ is integral by interpolation at $`0,\pm1`$. With $`\delta=\log_p\|g^{-1}v\|`$ on primitive lifts the translated seed is $`A^i C^k(\lambda A)^\delta G_{Q'}([g^{-1}v])`$. Its leading coefficient is the ball indicator. The relation $`d=M+d_{Q'}-2\delta`$ gives the required divisor exponent $`-2j-d`$. In the transform, $`[v,gx]=\det(g)[g^{-1}v,x]`$ and the Jacobian give $`|\det g|^{2a-1}=A^{R_0}`$, exactly the missing factor since $`i+R_0=k-i`$. Each fixed $`C`$-degree has a cleared polynomial identity. Subtracting these seeds successively therefore extends every admissible finite prefix on a slice. The argument works also for a $`j`$ in an earlier tail since its backward divisor test there is empty.

The residual correction on the allowed part of a cell is consequently constant on each coordinate slice, and zero if the corresponding depth is negative. For two positive depths one unit derivative excludes at most a fraction $`p^{-S_0}`$ of the first ball for each fixed second point, or the transpose. Two such exclusions cannot cover the ball. The resulting three moves connect any allowed pair. With one zero depth the allowed set is independent of lifts in the other ball and at most two residue directions are excluded already at depth one. This proves consistency at tangencies as well. Only $`R_0=S_0=0`$ leaves a scalar. Multiplication by $`q^m`$ shifts $`(i,j,k)`$ by $`(m,m,2m)`$ preserving every cleared equation. Successively canceling the tie differences gives a unique invertible scalar series of constant term one.

### Exact finite calculation

**PROVED — finite enumeration for all $`i+j+k\le4`$.** I used $`E\colon y^2+y=x^3-x`$ (37a1), with $`v=x,\ w=y/x`$. The polar divisors are $`2O`$ and $`O+(0,-1)`$. At $`(0,0)`$ the slope is $`-1`$. Substitution and homogenization give
```math
F(v,w)=v_0^2w_1^2-v_0v_1w_0^2-v_1^2(w_0w_1+w_1^2).
```
The two involutions have distinct centers, so the maps separate pairs and tangents. This works modulo 5 and 7 as well since the discriminant is 37 and the centers remain distinct. The pencil discriminants in affine coordinates are $`4x^3-4x+1`$ and $`w^4+4w+4`$.

Here is the complete coefficient table in compressed form. Let $`K_l={\bf1}_{p^l\mid F}`$, $`r_l(w)`$ the number of first-coordinate roots modulo $`p^l`$, $`n=\#E(\mathbb F_p)`$. Include transposes in the first five nonconstant rows whenever the columns are exchanged. The index restrictions in the heading apply throughout.

| Indices | Coefficient |
|---|---|
| $`ij0`$ | $`\lambda^{i+j}`$ |
| $`00k,\ k>0`$ | $`K_k`$ |
| $`i01,\ i>0`$ | $`\lambda^i r_1(w)`$ |
| $`102`$ | $`\lambda+E_1^v K_2`$ |
| $`202`$ | $`\lambda^2(1+r_2(w))`$ |
| $`103`$ | $`\lambda K_1+E_2^v K_3`$ |
| $`ij1,\ i,j>0`$ | $`\lambda^{i+j}n`$ |
| $`112`$ | $`\lambda K_1+c`$ |

For the zero-mean solution $`c_0=-\lambda n/(p+1)^2`$. For R (17), $`c=(1+\lambda)^2-\lambda^2 a_p-\lambda n-2`$. To verify the latter independently of a choice at a tie, clear both radial factors and evaluate the double mean at $`A=B=\lambda`$. Its $`C^2`$ coefficient by R (2) is $`\lambda^2(\lambda n+2+c)`$. In fact, with $`m=\lambda n/(p+1)^2`$, the four lower means at $`k=2`$ are $`m,\lambda+m,\lambda+m,m+c`$. The cleared polynomial is reciprocal of bidegree $`(2,2)`$. On the other hand the local product in T (18) has $`z^2`$ coefficient $`(1+\lambda)^2-\lambda^2 a_p`$ with $`z=\lambda C`$, by expanding the product in §4 below. This fixes the shift $`c-c_0`$. Only $`112`$ is affected through total degree four.

For the brute-force count on each grid I enumerated all lattices with basis $`(l,0),(h,n')`$, $`ln'=p^k,\ 0\le h<l`$. Membership of $`(X,Y)`$ means $`n'\mid Y,\ l\mid X-hY/n'`$. I tested both basis images under the matrix of §2 for membership and counted surviving lattices containing $`p^i v`$, then exchanged the two coordinates. For $`00k`$ I marked the primitive directions of all surviving primitive lattices and compared with $`F`$ directly, including the line at infinity. For the mixed entries I counted incidences on the first grid and all lifts inside each pair of first-level disks on the second. For $`112`$ the latter count divided by $`p^2`$ and centered was compared with $`\Delta_1^v H_{012}+E_0^v\Delta_1^w H_{102}`$ from the lattice arrays. The recursion gives $`103`$ by taking the depth-two part from $`K_3`$ and the depth-one correction from divisor reversal. For example on a simple residue root the depth-two mean when $`d\ge2`$ is $`\lambda`$. At a double residue root it is $`K_3`$, since lifting at depth two does not change the valuation test modulo $`p^3`$. The $`k=0`$ and geometric tails were checked by scalar multiplication. All comparisons used integer or rational arithmetic.

| $`p`$ | $`a_p`$ | Totals of $`K_1,K_2,K_3,K_4`$ | $`c_0`$ | $`c`$ | Grid entries over 35 coefficients | Mismatches |
|---:|---:|---|---:|---:|---:|---:|
|5|−2|8, 40, 200, 1000| $`-2/45`$ | $`-52/25`$ |635775|0|
|7|−1|9, 63, 441, 3087| $`-9/448`$ | $`-96/49`$ |8009999|0|

Each coefficient uses its own full depth-$`k`$ grid, with the singleton at $`k=0`$. The totals of all entries with zero-mean tie were $`537187/125`$ and $`28788961/2401`$. The freely chosen scalar itself has no independent lattice count. The last normalization check uses the marginal, not a prediction of that scalar by the three equations.

## 3. Marginals and scalar choice

**PROVED — R §§8–9 with the factors in (17).** The raw probability mean alone is not the normalized single-pencil solution.

Set $`B=\lambda,\ x=\sqrt\lambda C,\ z=\sqrt\lambda x,\ z'=\sqrt\lambda/x,\ q=Ax^2`$. In a fixed nonsingular fiber of order exponent $`h`$ a transposed seed at $`(j,k)`$ has $`R_0=k-2j,\ M=2k-2j-2i`$. Primitivity gives $`M\le2R_0`$ by the three coefficient scalings, so $`j\le i`$. Removing content $`p^m`$ from the scaled quadratic leaves order exponent $`h'=h+R_0-M-m=h-k+2i-m\ge0`$ by the determinant square in the discriminant. Therefore only finitely many seeds enter a fixed row at a nonsingular direction.

Write $`R_t`$ for the projective root counts including $`R_0=1`$ in this formula. The primitive seed mean in §2 at $`B=\lambda`$ uses the value $`1+\lambda`$ of the cleared polynomial for $`t>0`$. Thus
```math
(1-\lambda^2)(1-z)(1-z^2)P_w G_Q(\lambda,C)
  =(1-z)\sum_{t\ge0}R_t z^t=\Phi_x.
```
Completing the square gives $`p^{\lfloor t/2\rfloor}`$ roots through $`2h'`$, $`(1+\chi)p^{h'}`$ at $`2h'+1`$, then $`2p^{h'}`$ for split and zero otherwise. Hence
```math
\Phi_x=(1+\chi z)\left(\sum_{l=0}^{h'}x^{2l}
              -\chi z\sum_{l=0}^{h'-1}x^{2l}\right).
```
For a shifted ball the projective Jacobian multiplied by the norm twist at $`b=1`$ leaves $`\lambda^{R_0}`$. The contribution to the cleared mean is
$`\lambda^{j+R_0}C^k(1+C)^m(1+\lambda C)^m\Phi_x`$.
After division by $`1+\chi z`$ its reversal degree in $`x`$ is $`2k+2m+2h'=4i+2h`$.

With $`L=\prod_{n\ge1}(1-q^nz)(1-q^nz')(1-q^{2n}z^2)(1-q^{2n}(z')^2)`$, the extra factors $`(1-z)(1-z^2)L`$ are invariant under $`x\mapsto q/x`$ by exchanging the two strings. The factor $`L`$ alone is invariant under inversion at fixed $`q`$, so its $`A^l`$ coefficient reverses in degree $`4l`$. Thus $`J=(1-\lambda^2)(1-z)(1-z^2)L P_w H`$ has both required formal symmetries. To check uniqueness, cancel earlier $`A`$-rows by scalar shifts. At row $`i`$, the Fourier equations force zero below $`k=2i`$ and a constant there, removable by $`q^i`$. A first remaining difference at $`k=2i+t`$ would have depth at most $`t`$, but reversal forces $`h\ge t`$. Simple discriminant roots permit a perturbation of depth $`t>0`$ giving valuation $`t<2t`$ on every ball meeting that locus. This excludes the difference. Singular fibers alone cannot support a locally constant coefficient.

**PROVED — check against the explicit solution.** I used [`joint-reflections.md`](joint-reflections.md) (1)–(4), [`q-hahn.md`](q-hahn.md) (1)–(5), and [`global-reflections.md`](global-reflections.md) §1. Write $`C_0(x)=(1-\lambda x^2)/(1-x^2)`$. The affine identity $`\Phi_x=C_0(x)+C_0(1/x)W_x`$ follows by summing the preceding geometric series with $`W_x=\Phi_x/\Phi_{1/x}`$ as a rational function. Hence $`G_x^*=h^*(x)\Phi_x+C_0(x)(h^*(1/x)-h^*(x))`$ obeys the order reversal. Its positive depths come from $`h^*(x)(R_j-R_{j-1})z^j`$ after centering depth one. For $`j\ge2`$ each parent average of $`R_j`$ is $`R_{j-1}`$ by simple lifting of the discriminant at a branch residue, or ordinary root lifting elsewhere. Thus $`h^*(x)=h^*(q/x)`$ gives the Fourier rule off the mean. The cleared mean condition is symmetry of
```math
(1-\lambda q/x^2)\big[(1-a_p z/(p+1))h^*(x)
                +C_0(x)(h^*(1/x)-h^*(x))\big].
```
For reproducibility, subtract the expression at $`q/x`$, divide by $`x-q/x`$, and substitute $`h^*=D(\sqrt p)g/D(x)`$ from the explicit series. Using $`D(qx)/D(x)=(1-\lambda q/x^2)/(1-\lambda qx^2)`$ leaves the operator (4) there minus $`\lambda a_p/\sqrt p`$. On $`P_n=(\sqrt\lambda x,\sqrt\lambda q/x;q)_n`$ its three unshifted-operator coefficients at indices $`n+1,n,n-1`$ are
```math
\lambda^{3/2}q,\quad
 -\lambda^{3/2}q^{n+1}(1-\lambda+\lambda(1+q)q^n),\quad
 \sqrt\lambda q^{-1}(1-q^n)(1+\lambda q^n)(1-\lambda^2q^{2n+1}).
```
Indeed symmetry removes the apparent poles, vanishing at $`\sqrt p\,q^{-j}`$ for $`0\le j<n-1`$ excludes lower indices, the two leading powers give the first two scalars, and substitution at $`\sqrt p\,q^{1-n}`$ gives the last for $`n>0`$. These are precisely the three coefficients of the defining recursion, proving the mean identity.

The recursion gives $`t_n=O(q^n)`$ in formal order and a geometric majorant for small $`q`$ since the last coefficient at $`n+1`$ starts with $`\sqrt\lambda/q`$. At order $`q^l`$ the Laurent support of $`h^*`$ is within $`[-2l,2l]`$ by the product exponents. Substitution $`q=Ax^2`$ removes negative powers. The difference removes the poles of $`C_0`$ at $`\pm1`$, and $`1+\chi z`$ divides its numerator for $`\chi=\pm1`$. For fixed generic $`A`$ and small $`C`$ the Newton products at $`x`$ have small arguments $`x,q/x`$ up to constants. At $`1/x`$ only the first numerator can grow like $`1/x`$, attached to $`q^n,\ n\ge1`$. The sole constant-in-$`C`$ denominator there is $`1-\lambda A`$. These estimates and $`R_t\le2p^{t/2}`$ justify coefficient comparison at $`A`$ and $`A^{-1}`$ after clearing. This verifies the formal hypotheses used above. At $`x=\sqrt p`$ the nonconstant Newton terms vanish, giving $`h^*(\sqrt p)=1`$. Both pencils have the same trace $`a_p`$, so their angular means at $`A=B=\lambda`$ agree with identical nonzero constant term after clearing. Fubini at each $`C`$-degree and injectivity of $`q\mapsto\lambda^2 C^2`$ force the two normalizing scalars to coincide.

**PROVED — direct cross-check with [`ideal-mean.md`](ideal-mean.md) (1).** For degree two, a primitive ideal of index $`p^t`$ has cyclic quotient, hence is counted by $`R_t`$ by evaluation, and common $`p`$-powers give $`Z_A(z)=\sum R_tz^t/(1-z^2)`$. With $`n=p+1-a_p`$, the degree-two extraction divided by $`n(p+1)`$ gives
```math
\mathbb E Z_A(z)=\frac1{1-z^2}+
       \frac{n}{p+1}\frac{z}{(1-z)(1-z^2)}
      =\frac{1-a_pz/(p+1)}{(1-z)(1-z^2)} .
```
The two terms use either one degree-two choice or two different degree-one slots. Equivalently the total count of roots at depth $`t\ge1`$ over all base directions is $`np^{t-1}`$ by smooth lifting, so the mean $`R_t`$ is $`n/(p+1)`$. At $`A=0`$ the raw double mean $`P_vP_wH(0,\lambda,C)`$ is $`\mathbb E Z_A(z)/(1-\lambda^2)`$. This checks the extra radial factor as well as both ideal factors against the earlier audit [`constants-audit.md`](constants-audit.md). At general $`A`$, R (17) includes the extra $`L`$ and the deformed single-pencil weight.

---

The [coefficient tests](../numerics/incidence-audit/) accompany this audit. The weak residue at $`s=0`$, the global pole at $`s=2`$ and the comparison with the height residues still require separate checks.
