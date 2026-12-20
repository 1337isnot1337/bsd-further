# Recovering a leading determinant from integral jets

> The [odd-prime extension](odd-prime.md) proposes a parity adjustment. Its use of the October argument in higher rank is conditional.

Arithmetic note. The algebra in §§1–3 and §5 is independent of BSD. Section 4 explains what it gives for a proposed odd-prime deformation, assuming the cited arithmetic inputs. Section 6 exhibits a failure of a proposed passage to real volumes. In particular, a comparison with the complex leading coefficient of a rational elliptic curve is still missing.

## 1. A stabilized torsion quotient

Let $`R=\mathbb Z_p[[z]]`$, let $`\Phi(z)`$ be a square $`d`$-by-$`d`$ matrix over $`R`$ with nonzero determinant, and write
```math
\det\Phi(z)=z^s(a+O(z)),\qquad a\ne0.
```
Let $`e_i`$ be its Smith exponents over $`\mathbb Q_p[[z]]`$, so that $`\sum e_i=s`$. Set $`e=\max e_i`$. Write $`T_j`$ for multiplication by $`\Phi`$ modulo $`z^j`$, in coefficient order $`1,z,\ldots,z^{j-1}`$, and $`C_j=\operatorname{coker} T_j`$ as a $`\mathbb Z_p`$-module. Use the zero module for $`j=0`$. Put $`t_j=\operatorname{length}_{\mathbb Z_p}((C_j)_{\rm tors})`$. Then
```math
\boxed{t_{j+1}-t_j=v_p(a)\qquad (j\ge e).} \tag{1}
```
The ratio of kernel sizes in the finite truncations gives the same invariant. For each fixed $`j\ge e`$ and all sufficiently large $`m`$,
```math
\frac{\#\ker(\Phi\bmod (p^m,z^{j+1}))}
      {\#\ker(\Phi\bmod (p^m,z^j))}
   =p^{v_p(a)}. \tag{2}
```
If $`e\le2`$, only $`\Phi_0,\Phi_1,\Phi_2`$ in $`\Phi=\sum_{i\ge0}z^i\Phi_i`$ are needed. This bound is on the **largest** Smith exponent. It allows arbitrarily large $`s`$.

**Proof.** Write $`C=\operatorname{coker}\Phi`$, $`N=C[z^\infty]`$, $`C'=C/N`$. The presentation is injective over the domain $`R`$. By the depth lemma $`C`$ has no nonzero finite-length submodule. The ascending chain of kernels of powers of $`z`$ stabilizes since $`C`$ is Noetherian. Thus a power of $`z`$ kills $`N`$, and $`N`$ is finite over $`\mathbb Z_p`$. Its $`p`$-torsion would have finite length over $`R`$, so $`N`$ is free over $`\mathbb Z_p`$.

Pass to the completion of $`R_{(z)}`$, namely $`\mathbb Q_p[[z]]`$. This is flat over $`R`$. The completed cokernel is the direct sum of the cyclic factors of lengths $`e_i`$ over this DVR. Since $`z`$ acts injectively on $`C'`$, the completed cokernel comes entirely from $`N`$. For a module killed by a power of $`z`$, this base change is just inversion of $`p`$. It follows that $`N`$ has rank $`s`$ over $`\mathbb Z_p`$ and
```math
z^eN=0
```
already integrally.

In a $`\mathbb Z_p`$-basis of $`N`$, let $`Z`$ denote the nilpotent action of $`z`$. Then $`zI-Z`$ presents $`N`$ over $`R`$ with determinant $`z^s`$. Indeed evaluation at $`Z`$ is a finite sum and division by $`zI-Z`$ gives its kernel. Since $`z`$ acts injectively on $`C'`$, this torsion $`R`$-module has depth at least one when nonzero. The Auslander–Buchsbaum formula over the two-dimensional regular local ring gives a square free resolution of length one. Determinants of these presentations multiply up to a unit in the sequence $`0\to N\to C\to C'\to0`$, by taking a block triangular resolution. Consequently the determinant presenting $`C'`$ specializes at $`z=0`$ to $`a`$ up to a $`p`$-adic unit. Thus
```math
\operatorname{length}(C'/zC')=v_p(a).
```

For $`j\ge e`$, multiplication by $`z^j`$ gives the first map of
```math
0\longrightarrow C'/zC'\longrightarrow C_{j+1}
                        \longrightarrow C_j\longrightarrow0.
```
Indeed the kernel of $`z^j:C\to C`$ is exactly $`N`$. The first term is finite, and the sequence remains exact on torsion because any lift of a torsion element becomes torsion after multiplication by a power of $`p`$. This proves (1). Finally $`\operatorname{rank}_{\mathbb Z_p} C_j=\sum_i\min(j,e_i)=s`$ in the indicated range. The order of $`C_j/p^m C_j`$ is $`p^{ms+t_j}`$ once $`p^m`$ kills its torsion. The finite matrix $`T_j\bmod p^m`$ is square, so its kernel and cokernel have equal cardinality. This proves (2).

## 2. A direct two-step calculation

Retain the source and target lattices of $`\Phi`$ separately. Write
```math
A=\ker\Phi_0,\qquad D=\operatorname{coker}\Phi_0,\qquad
 T=D_{\rm tors},\qquad B=D/T .
```
The first obstruction is $`\beta_1:A\to B,\ x\mapsto[\Phi_1 x]`$. Set $`W=\ker\beta_1`$, $`B_1=\operatorname{sat}_B(\beta_1 A)`$. Here saturation is the intersection of the rational span with $`B`$. There is a residual obstruction
```math
\theta:W\to T,\qquad x\longmapsto[\Phi_1x]\text{ in }D.
```
Put $`W_0=\ker\theta`$. Precisely for $`x\in W_0`$ there is an **integral** $`y`$ satisfying $`\Phi_0 y=-\Phi_1x`$. The second map is
```math
\beta_2:W_0\longrightarrow B/B_1,\qquad
 x\longmapsto[\Phi_2x+\Phi_1y].
```
Changing $`y`$ adds the image of a member of $`A`$, so this map is well defined.

Suppose that $`\beta_2`$ is invertible rationally, allowing both spaces to be zero. Then $`e\le2`$, and, writing $`\ell`$ for $`\mathbb Z_p`$-length,
```math
\boxed{v_p(a)=
 \ell(T/\theta W)+
 \ell(B_1/\beta_1 A)+
 \ell\big((B/B_1)/\beta_2 W_0\big).} \tag{3}
```
To see the exponent assertion, work over $`\mathbb Q_p`$. A nonzero constant vector lifting to a kernel modulo $`z^3`$ lies in $`W_{\mathbb Q_p}`$ and its second obstruction vanishes. Conversely a zero obstruction gives such a lift, since the first correction can be changed by an element of $`A_{\mathbb Q_p}`$. In Smith coordinates this nonzero vector exists exactly when $`e\ge3`$. The orders satisfy $`s=\operatorname{rank} A+\operatorname{rank}W`$ when $`e\le2`$.

The kernel of $`C_3\to C_2`$ is the target lattice modulo
```math
\{\Phi_2x+\Phi_1y+\Phi_0u:
           \Phi_0x=0,\ \Phi_0y=-\Phi_1x\}.
```
First quotient by the $`\Phi_0u`$ and by the choices $`x=0,\ y\in A`$. The resulting module maps onto $`B/B_1`$ with a finite kernel that is an extension of $`B_1/\beta_1A`$ by $`T/\theta W`$. The remaining relations are parametrized by $`W_0`$ and map injectively into $`B/B_1`$ via $`\beta_2`$. Thus they do not intersect the finite kernel. The kernel length from §1 is exactly (3).

The torsion correction matters even in size two. For
```math
\Phi(z)=\begin{pmatrix}p&z\\ z&0\end{pmatrix}
```
we have $`s=e=2,\ a=-1`$. Here $`T=\mathbb Z/p`$, $`W=A=\mathbb Z_p e_2`$, $`\theta`$ is surjective and $`W_0=pW`$. The rational second obstruction in bases of $`W,B`$ is $`-1/p`$, while $`\beta_2:W_0\to B`$ is an isomorphism. In particular $`t_1=1`$ and $`t_2=t_3=0`$. Both dropping $`\theta`$ and extrapolating (1) to $`j=1`$ would give a wrong answer.

## 3. Dependence on the lattices

Choose rational bases of $`A_{\mathbb Q_p}`$ and $`B_{\mathbb Q_p}`$. Over $`\mathbb Q_p[[z]]`$, cancel the invertible blocks of $`\Phi`$ at zero. Denote the residual differential in these bases by $`H(z)`$, and the first nonzero coefficient of $`\det H`$ by $`\Delta`$. If the coordinate matrices of integral bases of $`A,B`$ in the chosen rational bases have determinant valuations $`u_1,u_2`$, then
```math
v_p(a)=\ell(T)+u_1-u_2+v_p(\Delta). \tag{4}
```
Indeed put $`\Phi_0`$ in integral Smith form and take the Schur complement of its nonsingular block over $`\mathbb Q_p[[z]]`$. That block contributes valuation $`\ell(T)`$. Passing from the chosen rational bases to the integral bases multiplies the residual leading determinant by the source determinant divided by the target determinant. Changes of lifts inducing identity on the two central cohomology spaces contribute only a unit with constant coefficient one.

For comparison with the finite-field identity in [`frobenius.md`](frobenius.md), §3, take a unimodular symmetric lattice $`L`$, isometry $`F`$ and semisimple eigenvalue $`1`$ as there. Put $`\Phi=1-F+zF`$. Now $`A=\ker(1-F)`$, $`B=A^*`$ by restriction, and $`\beta_1`$ is the Gram map on $`A`$. Semisimplicity gives $`e\le1`$ and $`a=\det'(1-F)`$. Equation (3) then gives precisely that identity, including at 2. In this example the Gram form is integral and is intrinsically the first obstruction. An arbitrary deformation need not have this property.

## 4. What the odd-prime arithmetic model supplies

This application is conditional on the integral marked models of the October 7 low-corank paper and the proposed higher-rank extensions in [`mixed.md`](mixed.md), §§2–5, and [`odd-prime.md`](odd-prime.md), §§1–2. I use the following local sources at commit da599f2cecbc41da346df8a6f7af76ef37f27771.

- [exact-low / build/sections/03-models.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/03-models.tex), lines 297–309, 423–481 and 512–534.
- [exact-low / build/sections/04-vertical.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/04-vertical.tex), lines 158–169.
- [exact-low / build/sections/06-pair.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/06-pair.tex), lines 329–364.
- [exact-low / build/sections/10-center.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/build/sections/10-center.tex), comparison of the Kummer, strict and full local conditions.

Take $`p`$ odd and a line defined integrally in the enlarged tame deformation, with $`t=0`$ in the genuine variable. Use the square differential $`\Phi`$ for the strict-at-$`w`$, full-at-$`\bar w`$ complex in degrees one and two. The ordinary multiplication sequence gives
```math
0\to A/p^m A\to\ker(\Phi_0\bmod p^m)\to T[p^m]\to0.
```
The middle group uses derived strict and full conditions. Ordinary finite Selmer and $`\mathrm{Ш}[p^m]`$ occur instead for the all-Kummer complex. Passing between them requires the local indices.

On the line of §5 of the mixed note the second rational obstruction on the kernel of the first is nonsingular. This is the precise hypothesis giving $`e\le2`$. It cannot be inferred from the order $`2r-2`$ of the determinant alone. Under that hypothesis the valuation of the leading coefficient of the strict determinant is the ratio calculation (2) at $`j=2`$, or the three lengths in (3). These calculations require no unit theorem for the separate Heegner series.

### Tracking the index on the point kernel

Let $`M=E(K)^\wedge_p`$ for the imaginary quadratic field of the odd-prime construction and $`U=E(K_w)^\wedge_p`$. Put $`M_f=M/M_{\rm tors}`$ and let $`X`$ be the saturated kernel of the local logarithm on $`M_f`$. Use
```math
\tau_g=\ell(M_{\rm tors}),\quad \tau_p=\ell(U_{\rm tors}),\quad
 s_K=v_p(\#\mathrm{Ш}(E/K)).
```
Choose $`Q_1`$ completing a basis of $`X`$ to one of $`M_f`$. Let $`h=v_p(\log_w Q_1)`$, with $`\log_w U=p^l\mathbb Z_p`$. The formula presumes nonzero localization on the rational free space.

First keep the Kummer conditions away from $`p`$. The first integral cohomology of the one-sided complex is
```math
A=\ker(M\to U)\ \hookrightarrow\ X.
```
Indeed first impose strictness at $`w`$. Relaxing the conjugate condition then introduces a free local degree-one line whose boundary is rationally injective by the adjoint of the nonzero localization. Global torsion embeds in the local points. Consequently the obstruction for a vector of $`X`$ to lie in $`A`$ is precisely its torsion component modulo the global torsion. Put
```math
i=\ell(X/A)=\ell\operatorname{im}(X\to U_{\rm tors}/M_{\rm tors}),
 \qquad c=\ell(U/\operatorname{loc} M)=h-l+\tau_p-\tau_g-i .
```
By integral conjugate duality the free degree-two lattice at this stage is $`A^*`$. The inverse determinant valuation in a basis of $`X`$ and its rational dual is
```math
2\tau_g-s_K-2(h-l+\tau_p).
```
This follows from the all-Kummer torsion lengths $`\tau_g,s_K,\tau_g`$ and the two adjoint localization triangles. Use the full exterior basis, removing $`Q_1`$ and its dual and retaining all kernel coordinates. The torsion lengths of the local Kummer modules must be included. Since the two coordinate determinants of $`A,A^*`$ in $`X,X^*`$ have valuations $`i,-i`$, (4) or the inverse determinant convention gives degree-two torsion length $`s_K+2c`$ at this stage.

Now relax the non-$`p`$ conditions. For the support and moving-prime hypotheses of the odd-prime note put
```math
S=2\sum_{q\in S^\circ}\tau_q+2v_p(F),\qquad
 \tau_q=\ell(E(\mathbb Q_q)[p^\infty]),\qquad
 F=\prod_j(\operatorname{tr}\gamma_j-2).
```
The fixed local quotients are concentrated in degree two. The moving singular two-term differentials at the center have nonzero determinant, hence are integrally injective, with the indicated determinant lengths for the two places together. The intermediate strict complex has zero degree three by duality and torsion-freeness of its first cohomology. Thus the first lattice is unchanged and the second cohomology acquires a finite quotient of length $`S`$. Write $`j_0=\ell(B/A^*)`$ for the enlargement of its free lattice, using the rational dual identification. Then
```math
\ell(T)=s_K+2c+S-j_0,\qquad
  u_1=i,\qquad u_2=-i-j_0 .
```
In particular
```math
\boxed{\ell(T)+u_1-u_2
     =s_K+2(h-l+\tau_p-\tau_g)+S=-d_0,} \tag{5}
```
where $`d_0`$ is the inverse determinant valuation used in §2 of the odd-prime note. Equation (4) gives $`v_p(a)=v_p(\Delta)-d_0`$. The point-coordinate correction $`-d_0`$ is generally distinct from the bare torsion length. No self-duality of the relaxed complex over the integral ring was used.

This supplies an arithmetic counterpart of the finite-field determinant calculation. Its obstruction matrices depend on the chosen $`p`$-adic deformation. It supplies neither a real height pairing on those matrices nor a statement that the complex $`L`$-function is their characteristic determinant. The algebra of (1)–(4) holds at 2, but this application of the odd-prime construction is specific to its own hypotheses.

## 5. A real volume quotient

Take instead $`\Phi`$ over $`\mathbb R[[z]]`$ with nonzero determinant, retaining the notation $`s,a,e_i,e,T_j`$ over this field. Give coefficient blocks their standard Euclidean metric and use orthogonal direct sums. For a matrix $`T`$ let $`P(T)`$ denote the product of its nonzero singular values, with empty product one. Then
```math
\boxed{\frac{P(T_{j+1})}{P(T_j)}=|a|
                         \qquad(j\ge e).} \tag{6}
```

Write $`\Phi=U\operatorname{diag}(z^{e_i})V`$ with $`U,V`$ invertible over the series ring. Subscripts on the three factors in the following argument mean truncation to $`j`$ blocks. The diagonal truncation $`D_j`$ is a partial isometry. Let the columns of $`L_j,R_j`$ be the matching orthonormal coordinate bases for its image and its transposed image, so $`D_j=L_j R_j^t`$. Put $`\operatorname{vol}(G)=\sqrt{\det(G^tG)}`$ for a full column rank matrix. By the top nonzero exterior power,
```math
P(T_j)=\operatorname{vol}(U_j L_j)
             \operatorname{vol}(V_j^t R_j).
```
For $`j\ge e`$, the next left coordinate space gains the full last block. The lower triangular $`U_{j+1}`$ sends it to that block by $`U(0)`$. Projecting the other columns perpendicular to this block gives $`U_jL_j`$. Thus the left volume gains $`|\det U(0)|`$. The next right space is the full first block plus the old right space shifted one step. The upper triangular $`V_{j+1}^t`$ gives a volume factor $`|\det V(0)|`$ by the same calculation at the first block. Their product is $`|a|`$.

For one series with integer matrix coefficients, the two calculations agree without taking an infinite limit. For an integer square matrix $`T`$,
```math
P(T)=\#(\operatorname{coker}T)_{\rm tors}\,
 \operatorname{covol}(\ker T\cap\mathbb Z^n)\,
 \operatorname{covol}(\ker T^t\cap\mathbb Z^n).
```
Indeed the projection of the domain lattice to the orthogonal complement of its kernel has covolume reciprocal to that of the primitive kernel. The image lattice has index equal to the torsion order in its saturation. Its saturation has the covolume of the primitive transposed kernel by unimodularity. Taking their volume ratio proves the formula. In passing from $`j`$ to $`j+1`$ for $`j\ge e`$, the kernel shifts by one coefficient block, while the transposed kernel is extended by a terminal zero block. These are inclusions by the Toeplitz form and equalities by the rank formula. Hence both covolumes cancel.

## 6. A test for passage between the two quotients

Equation (6) recovers precisely the normalization given to the real differential. The following example tests whether one could recover that normalization by taking pointwise $`p`$-adic limits of rational differentials.

Fix any $`c>0`$ and set
```math
\lambda_N=\frac{1+N!\lfloor cN\rfloor}{1+N!N}.
```
This tends to $`c`$ over the reals and to $`1`$ in each fixed $`\mathbb Q_p`$. Compare the scalar series $`z`$ and $`\lambda_N z`$. For any fixed finite set of primes they are eventually related by integral units there. All the corresponding kernel counts agree at every precision and jet order. Even the coefficients agree in the limit at each of those primes. The real quotient (6) for the second series tends to $`c`$, while that of the first is 1. The product formula still holds for each rational $`\lambda_N`$. Its contribution outside every fixed set of primes is uncontrolled in the limit. Each series in this example is integral at the primes currently tested. A common globally integral presentation with a fixed determinant normalization would be a strictly stronger input.

Thus fixed-prime convergence cannot justify the interchange. Computing a real jet quotient for a proposed arithmetic object would require independent control of its determinant normalization and a link to the complex analytic numerator. No such link is proved here.

## Checks

I checked the formulas by exact integer arithmetic on the four matrices of §2 with $`p=2,3,5,7`$ and the family
```math
\begin{pmatrix}a&0\\0&0\end{pmatrix}
 +z\begin{pmatrix}d&b\\c&0\end{pmatrix}
 +z^2\begin{pmatrix}c&d\\a&b\end{pmatrix}
 +z^3\begin{pmatrix}b&c\\d&a\end{pmatrix},
 \quad a,b,c,d\in\{-2,-1,0,1,2\}.
```
Among 629 input cases, 580 had nonzero determinant and $`e\le3`$. For each $`0\le j\le4`$ I used all minors of size $`\operatorname{rank} T_j=\sum_i\max(0,j-e_i)`$, taking the empty determinant as one. Their gcd gives the torsion order, and the sum of their squares gives $`P(T_j)^2`$ by Cauchy–Binet. All 1,096 comparisons with $`e\le j\le3`$ gave the predicted ratios. In 1,062 comparisons with $`j<e`$ at least one ratio failed. These finite calculations test the algebra only. The proofs and applications have not been independently or formally verified.
