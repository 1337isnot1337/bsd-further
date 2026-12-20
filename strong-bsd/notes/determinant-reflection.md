# Fourier reflection of the determinant in the two-direction kernel

Note continuing [`pair-period.md`](pair-period.md). A power of the determinant gives an exact Fourier identity in **both** columns. The angular weight, including the quartic data, is unchanged. The central difficulty is restricting these distributions to rational matrices.

## 1. Local statement

Use $`k=\mathbb R`$ or $`\mathbb Q_p`$, the standard additive character $`\psi`$ and self-dual additive measure. Write $`[U,V]=\det(U,V)`$ on $`k^2`$. Use the symplectic Fourier transform in each column with character
```math
\psi([U,A]+[V,B]).
```
Let $`Z_k(s)=(1-p^{-s})^{-1}`$ at a finite place and $`Z_\mathbb R(s)=\pi^{-s/2}\Gamma(s/2)`$. With $`\gamma_k(s)=Z_k(s)/Z_k(1-s)`$, the Fourier transform of $`|x|^{s-1}`$ is $`\gamma_k(s)|\xi|^{-s}`$ as distributions. Fix a real $`0<s<1/4`$. Use unit representatives of directions in $`k^2`$, primitive at finite places. For a finite complex measure $`\mu`$ on $`\mathbb P^1(k)`$, set
```math
L(U,V)=\int |[U,x][V,x]|^{-2s}\,d\mu(x),\qquad
  f_t(U,V)=|[U,V]|^t L(U,V).
```
The torus case uses $`d\mu=U_v(F(x),s)d\lambda_v(x)`$ from the pair-period note with $`s`$ small. The formulas make sense for arbitrary finite angular measure, even for atoms. They refer to locally integrable functions when $`\Re t>-1`$, and to distributions more generally. Put $`t'=4s-2-t`$.

**Reflection.** The distribution
```math
\mathcal D_t=\frac{f_t}{Z_k(1+t)Z_k(2+t-4s)}        \tag{1}
```
is entire in $`t`$ and satisfies
```math
\boxed{\widehat{\mathcal D_t}
                                             =\mathcal D_{t'}.}     \tag{2}
```
For the unnormalized kernel this reads
```math
\widehat f_t=\gamma_k(1+t)\gamma_k(2+t-4s) f_{t'}.
                                                                    \tag{3}
```
In particular $`t=2s`$ turns $`f_t`$ into the torus integral $`J_v`$ of (1) in the pair-period note, since (3) there absorbs the determinant. Its Fourier image is a multiple of the continued density $`|[A,B]|^{-2}J_v((A,B),s)`$. The singular prescription in (1) is essential. At $`t=2s-1`$ the transform is the identity on this family.

## 2. Proof

It suffices to handle a point mass at $`x=(1,0)^{\mathsf t}`$. Indeed the rotation group at infinity, or $`\operatorname{SL}_2(\mathbb Z_p)`$ at $`p`$, acts transitively on the representatives, preserving the pairing and measures. Its compactness gives uniform distribution estimates for integrating over $`x`$. Write $`U=(a,c)^{\mathsf t}`$, $`V=(b,d)^{\mathsf t}`$, $`r=(a,b)`$ and $`y=(c,d)`$. The kernel is
```math
|ad-bc|^t|cd|^{-2s}.
```
Use radial coordinates $`y=\rho y_0`$ with $`y_0`$ a unit direction, and change the $`r`$-coordinates by a compact matrix so that $`[r,y_0]`$ is one coordinate $`r_1'`$. In the real case one may use signed $`\rho`$ and all unit directions with factor $`1/2`$. At a finite place one may use all $`\rho\in k^\times`$ with the average over primitive vectors and a constant factor. The two variable powers against additive measures are
```math
|\rho|^{1+t-4s}\quad\text{and}\quad |r'_1|^t .
```
The angular factor $`|(y_0)_1(y_0)_2|^{-2s}`$ is integrable. This gives the initial claimed range. The one-dimensional power distributions divided by their corresponding $`Z_k`$ factors are entire, by Taylor subtraction and parity over $`\mathbb R`$, or local constancy and the geometric series over $`\mathbb Q_p`$. Applying this in both variables proves the asserted extension of (1). All the test seminorms needed in this argument are bounded uniformly over the compact coordinate changes.

For (3) take
```math
-1<\Re t<4s-1 .
```
Both kernels are locally integrable. Put $`\alpha=(A_2,B_2)`$, $`b'=(A_1,B_1)`$, so the character on rows is $`\psi(r\cdot\alpha-y\cdot b')`$. Fourier transformation in $`r`$ for fixed nonzero $`y`$ uses just the linear form $`ad-bc`$. The output on $`\alpha`$ is the pushforward of $`\gamma_k(1+t)|\xi|^{-1-t}d\xi`$ on the line $`\alpha=\xi(d,-c)`$. This follows by the one-dimensional transform with the other coordinate giving a delta. On inserting $`|cd|^{-2s}dy`$ and solving for $`y=(-\alpha_2,\alpha_1)/\xi`$, the Jacobian is $`|\xi|^{-2}`$. Write $`h=1/\xi`$. Apart from $`\gamma_k(1+t)`$ the transformed measure before the second Fourier step is therefore
```math
|\alpha_1\alpha_2|^{-2s}\,d\alpha\, |h|^{t+1-4s}\,dh,\qquad
                       y=h(-\alpha_2,\alpha_1).
```
All these operations are valid on test functions. For large $`|h|`$ the integral in $`\alpha`$ against a rapidly decreasing test in $`(\alpha,y)`$ is $`O(|h|^{-2+4s})`$ by scaling. At zero it is bounded. Thus the resulting power integrals converge since $`\Re t<0`$ and $`\Re t>4s-2`$. The calculation on $`y\ne0`$ extends over zero by integrability of both sides, with no atom there.

The remaining character is $`\psi(h[A,B])`$. Its one-dimensional transform in $`h`$ gives $`\gamma_k(2+t-4s)|[A,B]|^{4s-2-t}`$. This calculation may first be tested away from $`\alpha=0`$, where the linear form in $`b'`$ is nonzero. Cutting out $`\alpha`$ near zero and sending the cutoff to zero is justified by the preceding absolute bound on the partial transform, applied to the Fourier transform of the test in $`b'`$, and by local integrability of the resulting kernel. In particular no distribution supported on $`\alpha=0`$ is missed. This proves (3) on the strip. Since
```math
1+t'=4s-1-t,\qquad 2+t'-4s=-t,
```
the two gamma factors give exactly (2). Analytic continuation in the normalized distribution completes the proof.

## 3. Rank-one boundary and normalization on a finite ball

At $`t=0`$ both individual column transforms are explicit. For every Schwartz test $`\varphi`$ on matrices,
```math
\boxed{\displaystyle
    \langle\widehat f_0,\varphi\rangle
         =\gamma_k(1-2s)^2
            \int\!\!\int_{k^2}|ab|^{2s-1}
                        \varphi(a x,b x)\,da\,db\,d\mu(x).}        \tag{4}
```
Indeed for $`x=(1,0)^{\mathsf t}`$ the row $`r`$ contributes the delta function $`\alpha=0`$, and the two bottom coordinates contribute two independent one-dimensional power transforms. Rotating back and integrating proves the formula. The support is on matrices of rank at most one, including the zero matrix in its closure. There is no additional point mass at zero. Thus the zero of $`\gamma_k(1+t)`$ at $`t=0`$ in (3) cannot be applied separately to the dual kernel. Its pole is essential.

At a finite prime let $`\mathbf1_0`$ be the characteristic function of $`M_2(\mathbb Z_p)`$. Then
```math
\boxed{\displaystyle
    \langle\mathcal D_t,\mathbf1_0\rangle
         =\mu(\mathbb P^1)\,
              \frac{(1-p^{-1})^3(1-p^{-2+4s})}
                           {(1-p^{-1+2s})^2}.}                    \tag{5}
```
In particular this value is independent of $`t`$. Reduce as in §2 to the first coordinate direction. For fixed $`y=(c,d)`$ the integral of $`|ad-bc|^t`$ over the top row of the unit box equals $`\|y\|_p^t(1-p^{-1})Z_k(1+t)`$. The integral of $`|cd|^{-2s}`$ over **primitive** $`y`$ equals
```math
(1-p^{-2+4s})
                     \left(\frac{1-p^{-1}}{1-p^{-1+2s}}\right)^2 .
```
Summing the remaining radial power over $`y`$ supplies $`Z_k(2+t-4s)`$. This proves (5) in the region of absolute convergence and hence everywhere.

## 4. An adelic identity and a restriction on its use

Take a finite positive nonzero angular measure $`\mu_v`$ at each place, for instance the measures in §1 coming from one fixed rational quartic. At each finite prime divide (1) by (5), and at infinity keep (1). The resulting restricted tensor product $`\mathcal D_{\mathbb A,t}`$ exists for every $`t`$, since a Schwartz–Bruhat test is a finite sum of tensors with $`\mathbf1_0`$ at almost every prime. It is entire on each fixed test, and
```math
\widehat{\mathcal D_{\mathbb A,t}}
                                =\mathcal D_{\mathbb A,4s-2-t}    \tag{6}
```
exactly. No regularization by an infinite scalar Euler product is needed for (6). The local Fourier transform fixes $`\mathbf1_0`$. At $`t=0`$, (4) says that the dual distribution is supported on the adelic rank-at-most-one locus at every place.

The Dirac comb of rational matrices is itself a distribution. It is not among the test functions in (6). There are two separate issues with applying (6) to it. At the rank-one boundary it would require a prescription for restricting a singular distribution to a set meeting its support. On the invertible orbit, replacing the tensor by a finite prime product and summing its values over rational direction pairs before taking the prime limit is divergent for the torus specialization, by §5 in the pair-period note. Further, (5) fixes a unit-box normalization independently of $`t`$, whereas (1) in the pair-period note normalizes the rational-direction values. A successful comparison would have to account for this difference as well as the singular contribution (4).
