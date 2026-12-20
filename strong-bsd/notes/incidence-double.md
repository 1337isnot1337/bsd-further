# A rational double fiber of the incidence series

Fix a primitive integral first direction $`v`$ such that $`Q(w)=F(v,w)`$ is a nonzero quadratic of discriminant zero. Use the good-prime solution with normalization (17) of [`incidence-recursion.md`](incidence-recursion.md) and the finite expansion in §7 of [`incidence-symmetrizer.md`](incidence-symmetrizer.md). Let $`S`$ be the finite exceptional set, including $`2`$. Write $`Z(t)=\zeta^S(t)`$. Take an angular test $`f`$ at infinity and $`S`$, smooth at infinity and locally constant at the finite places. It may also depend holomorphically on the parameters, locally in the same test spaces. At fixed $`v`$ the series in question is
```math
\mathcal B_f(a,b,s)=
        \sum_{w\in\mathbb P^1(\mathbb Q)}
          f(w)\|w\|_\infty^{-2b}
                   \prod_{p\notin S} H(A,B,C;v,w),              \tag{1}
```
using primitive representatives, $`A=p^{1-2a},\ B=p^{1-2b},\ C=p^{1-s}`$. Factors depending only on the fixed height of $`v`$ can be restored separately. The sum includes the root.

**Theorem.** For every $`M>3`$ there is a $`K_M`$ such that (1) continues meromorphically to
```math
|\Re b|,|\Re s|<M,\qquad \Re a>K_M .
```
The poles are cleared by the polynomial
```math
(b-1)(s-2)(b+s-2)(2b+s-3).                           \tag{2}
```
Individual factors may disappear for special tests. In particular there is no additional pole divisor $`b=1/2`$. Its cancellation uses the rational root as well as the zero Fourier mode. This statement concerns angular tests. Any poles of separate radial Mellin factors should be accounted for separately.

## 1. The square-form seed

Choose $`T\in{\rm GL}_2(\mathbb Z)`$ with $`Q(Tw)=c w_1^2`$, $`w=(w_1,w_2)`$. Indeed the rational linear factor can be taken primitive integral and completed to a basis of linear forms. The integer $`c`$ is a unit at all good primes by finiteness of the projections modulo $`p`$. Use these coordinates throughout, keeping $`T`$ in the real norm and in the angular test. The root is $`e_2=(0,1)`$.

At a good prime put
```math
\lambda=p^{-1},\qquad z=BC,\qquad W=BC^2,\qquad
 S_l(t)=\sum_{j=0}^l t^j .
```
For the seed (9) of the symmetrizer note with quadratic $`p^m w_1^2`$ times a unit, $`m\ge0`$, write $`G_{m,n}`$ for its value at a primitive direction with $`v_p(w_1)=n`$. At finite $`n`$ the formula is
```math
\begin{split}
 G_{m,n}={}&\frac{S_m(z)}{1-C}
       \left(\frac{1}{(1-\lambda B)(1-W)}
            -\frac{C^{m+1+2n}}{(1-\lambda W)(1-B)}\right)\\
 &+\frac{z^{m+1} S_m(C)(1+z)W^n}
               {(1-\lambda z^2)(1-B)(1-W)} .                    \tag{3}
\end{split}
```
In particular
```math
G_{m,\infty}=\frac{S_m(z)}{(1-C)(1-W)(1-\lambda B)}.          \tag{4}
```
For a verification let $`L_t`$ be the inverse angular Fourier operator of that note. Its multipliers are $`(1-\lambda/t)/(1-\lambda t)`$ at zero depth and $`t^{-r}`$ at depth $`r>0`$. Write $`y=z^2`$. At finite $`n`$,
```math
L_t[y^n]=
    \frac{(1-1/t)(t-\lambda y)}{(1-\lambda t)(t-y)}
   +\frac{(t-\lambda y)(1-y)}{t(t-y)(1-\lambda y)}(y/t)^n .
```
Indeed the mean of $`y^n`$ is $`(1-\lambda^2 y)/((1+\lambda)(1-\lambda y))`$. At depths $`1\le r\le n`$ the conditional mean is $`y^r(1-\lambda)/(1-\lambda y)`$, and above $`n`$ the value is constant. Summing the weighted differences gives the displayed formula. In (9) of the symmetrizer note the inner power is $`z^m y^n`$, the outer valuation $`m+2n`$, and $`t=B,W`$. Substitution gives (3).

This evaluation applies also to the limiting seed at a double root. For a fixed finite output valuation the coefficient calculation in (9) uses just finitely many level indicators $`{\bf1}_{d=l}`$ and projections, which are unchanged for sufficiently close approximating forms. At the root itself each coefficient is locally constant by the depth bound there, so taking $`n\to\infty`$ coefficientwise in (3) gives (4).

The differences needed in the affine chart are
```math
J_{m,n}=G_{m,n}-\lambda B G_{m,n+1}.
```
They are polynomials in $`B,C`$. In fact (3) gives
```math
\begin{split}
 (1-B)(1-W)J_{m,0}
   &= S_m(z)\big(S_m(C)-B S_{m+2}(C)\big)
                              +z^{m+1}(1+z)S_m(C),\\
 J_{m,n}-WJ_{m,n-1}
   &= S_m(z)S_{m+2n}(C)\qquad(n\ge1).                            \tag{5}
\end{split}
```
The first numerator vanishes at $`B=1`$ and $`B=C^{-2}`$, proving divisibility by both relatively prime factors. Its quotient has $`B`$-degree at most $`m`$, so expanding the two inverse geometric factors through degree $`m`$ bounds its degree in $`C`$ by $`O(m+1)`$ and the sum of absolute coefficients by a polynomial in $`m+1`$. The recurrence then gives the same bounds in $`m+n+1`$ for $`J_{m,n}`$. In particular $`J_{0,0}=1`$.

For affine $`x\in\mathbb Q_p`$, put
```math
g_m(x)=\|(1,x)\|_p^{-2b}G_{m,\log_p\|(1,x)\|_p}.
```
With the standard additive character and measure of mass one on $`\mathbb Z_p`$, the expansion and its Fourier transform are
```math
\begin{split}
 g_m(x)&=\sum_{n\ge0}(\lambda B)^n J_{m,n}{\bf1}_{p^{-n}\mathbb Z_p}(x),\\
 \widehat g_m(\xi)&=\sum_{0\le n\le v_p(\xi)} B^n J_{m,n}
                                             \qquad (\xi\ne0),\\
 \widehat g_m(0)&=\frac{S_m(C)}{(1-B)(1-W)(1-z)}.                 \tag{6}
\end{split}
```
The first sum telescopes for small $`|B|,|C|`$. The Fourier transform of a ball gives the second, with an empty sum when $`v_p(\xi)<0`$. For the third use (3) in $`\sum_{n\ge0} B^n J_{m,n}`$. The first two terms contribute $`S_m(z)S_m(C)/((1-B)(1-W))`$ and the last contributes $`z^{m+1}S_m(C)/((1-z)(1-B)(1-W))`$. In particular nonzero frequencies at units have value one for the primitive unshifted seed.

## 2. All the lifted terms

For clarity we describe the precise use of the finite expansion of the symmetrizer note. For fixed $`i`$ the coefficient $`[A^i]H`$ is a sum with amplitudes $`d_\nu`$ of functions
```math
B^j C^k \|g^{-1}w\|_p^{-2b}
         G_{Q'}(B,C;[g^{-1}w]),\qquad
     Q'(y)=p^{-M_0} Q(Tg y),                                  \tag{7}
```
for primitive $`w`$, with $`0\le j\le i,\ 0\le R\le 2i,\ k=R+2j,\ M_0=2R+2j-2i`$. Here $`g`$ is integral of elementary divisors $`1,p^R`$ and $`Q'`$ is integral. Equations (14)–(16) of that note give one term per permissible starting ball and exponential bounds $`|d_\nu|\le D^{i+1}`$ with an absolute base. There are at most $`O((i+1)^2 p^{2i})`$ terms before scalar normalization. The scalar convolution in §11 of the recurrence note only shifts $`(i,j,k)`$ by $`(l,l,2l)`$, leaving $`R,M_0`$ unchanged. It preserves these bounds after increasing the exponential base and allowing a further polynomial factor. At $`i=0`$ there is just the unshifted primitive seed with amplitude one.

Right multiplication of $`g`$ by a unimodular matrix changes both the quadratic and the angular variable compatibly, leaving (7) unchanged by the invariance of the depth projections. We can therefore take
```math
g=\begin{pmatrix}d_1&0\\ d_0&d_2\end{pmatrix},
       \qquad v_p(d_1)=h,\qquad v_p(d_2)=R-h,\qquad 0\le h\le R.
```
Then $`Q'`$ is a unit times $`p^m y_1^2`$ with $`m=2h-M_0`$ and $`0\le m\le 2i`$. The homogeneous extension of (7) to $`w=(1,x)`$ is
```math
B^j C^k(\lambda B)^h
                           g_m((d_1x-d_0)/d_2).
```
Thus its affine Fourier transform is
```math
B^j C^k(\lambda B)^h p^{2h-R}
        \psi_p(-\xi d_0/d_1)\,\widehat g_m(\xi d_2/d_1),          \tag{8}
```
using the minus sign in the transform. Its angular value at the root is
```math
B^j C^k(\lambda B)^{R-h} G_{m,\infty}.              \tag{9}
```

In particular the zero Fourier mode and the root value of the full local factor are, respectively,
```math
\frac{U_p}{(1-B)(1-W)(1-z)},\qquad
       \frac{V_p}{(1-\lambda B)(1-W)(1-C)},                      \tag{10}
```
where $`U_p,V_p`$ are obtained by summing $`A^i d_\nu`$ times the respective expressions
```math
B^j C^k(\lambda B)^h p^{2h-R} S_m(C),\qquad
     B^j C^k(\lambda B)^{R-h} S_m(z).
```
Both have constant coefficient one in $`A`$. At $`b=1/2`$, $`B=1`$ and $`z=C`$, so
```math
U_p=V_p .                            \tag{11}
```
On $`|\Re b|,|\Re s|<M`$ the bounds on the expansion imply that the coefficients at $`i\ge1`$ in $`U_p,V_p`$ are at most $`p^{c_M i}`$ in absolute value, with a constant independent of $`p`$. Hence after increasing $`K_M`$ the products $`U=\prod_{p\notin S}U_p,\ V=\prod_{p\notin S}V_p`$ are normally convergent holomorphic functions throughout the claimed domain.

## 3. Poisson summation on the affine chart

By linearity suppose $`f=f_\infty\prod_{p\in S}f_p`$. A general angular test is a finite sum of such products by compactness and its finite local levels. Put
```math
\begin{split}
 f_{\infty,b}(x)&=\|T(1,x)\|_\infty^{-2b}
                                   f_\infty([T(1,x)]),\\
 f_{p,b}(x)&=\|(1,x)\|_p^{-2b} f_p([T(1,x)])\qquad(p\in S),\\
 R_f(b)&=\|Te_2\|_\infty^{-2b} f_\infty([Te_2])
                                     \prod_{p\in S} f_p([Te_2]).
\end{split}
```
The nonroot directions are uniquely $`[T(1,x)]`$ for $`x\in\mathbb Q`$. The factor $`\prod_p\|(1,x)\|_p^{-2b}`$ converts the real weight to the weight of the primitive representative by the product formula. Thus Poisson summation in $`x`$ gives, initially at real parts of $`b,s`$ above two and $`a`$ sufficiently far right,
```math
\begin{split}
 \mathcal B_f={}&
    R_f(b) V Z(2b) Z(2b+2s-3) Z(s-1)\\
  &+\widehat f_{\infty,b}(0)
       \prod_{p\in S}\widehat f_{p,b}(0)\,
         U Z(2b-1) Z(2b+2s-3) Z(2b+s-2)\\
  &+\mathcal N_f.                                              \tag{12}
\end{split}
```
Here the first line comes from the single root. The second is the zero Fourier mode of the affine sum. The last is the sum over $`\xi\in\mathbb Q^\times`$ of the products of the transformed tests and the good-prime transforms (8), including all their amplitudes. The additive characters are chosen compatibly with the rational lattice and the measure of $`\mathbb A/\mathbb Q`$ is one. The chart parametrizes directions directly, so no extra factor of two occurs.

We give convergence details for this formula and the nonzero modes. The real transforms at $`\xi\ne0`$ continue holomorphically in $`b`$, with bound $`O_{N,M}(|\xi|_\infty^{-N})`$ for every sufficiently large $`N`$, locally uniformly including the test dependence. Indeed take $`N`$ derivatives in the integral and divide by $`(2\pi i\xi)^N`$. In the tails the derivatives are $`O((1+|x|)^{-2\Re b-N})`$ on compact parameter sets, and integration by parts gives agreement on the initial half-plane. In the estimates here, seminorm constants may depend on a compact subset of the imaginary directions. At each $`p\in S`$ the affine function is constant on cosets of some $`p^{r_p}\mathbb Z_p`$ and, for large $`|x|_p`$, is $`f_p([Te_2])|x|_p^{-2b}`$. Thus each nonzero transform vanishes unless $`v_p(\xi)\ge-r_p`$. It is entire in $`b`$, since only finitely many shells contribute at a nonzero frequency by the ball transform. Its size is bounded by a constant times $`p^{c'_M\max(0,v_p(\xi))}`$.

Expand the good transforms in $`A^i`$ and index the choices of indices by $`l=\prod_{p\notin S}p^{i_p}`$. At a nonzero frequency the primitive term for $`i_p=0`$ vanishes unless $`v_p(\xi)\ge0`$ and equals one for $`v_p(\xi)=0`$. At $`i_p>0`$ equation (8) requires $`v_p(\xi)\ge-2i_p`$. Moreover the summed coefficient at each good prime, before the factor $`A^{i_p}`$, is bounded by
```math
p^{c''_M(i_p+\max(0,v_p(\xi)))} .
```
This follows from (5)–(8) since the maximum shell index is at most $`\max(0,v_p(\xi))+2i_p`$, the contents and shifts are $`O(i_p)`$, and the number and sizes of the amplitudes have the bounds in §2. The absolute bound also applies if one sums absolute values before adding shells or amplitudes. At $`i_p=v_p(\xi)=0`$ use $`J_{0,0}=1`$.

With $`D_S=\prod_{p\in S}p^{r_p}`$, all resulting frequencies are of the form $`\xi=t/(D_S l^2)`$ for integers $`t\ne0`$. The product of the finite estimates is
```math
\ll l^{1-2\Re a+c'''_M}|t|^{c'''_M}
```
because the numerator of the reduced fraction divides $`t`$. The real estimate costs $`O((D_S l^2/|t|)^N)`$. First choose $`N>c'''_M+2`$ large enough for integration by parts, then $`K_M`$ so large that $`1-2K_M+c'''_M+2N<-1`$. The double sum now converges normally. In particular $`\mathcal N_f`$ is holomorphic in the stated tube.

One can justify (12) initially using ordinary Poisson summation on translated rational lattices. Expand (6) before transformation as a sum of balls, and likewise expand each translated and rescaled copy and the tails of the exceptional tests. At good primes outside the chosen indices the coefficient of $`\mathbf1_{\mathbb Z_p}`$ is one. For $`\Re b,\Re s>2`$ the sum over the remaining primitive ball coefficients in absolute value, weighted by $`1+\text{volume}`$, is $`O(p^{1-2\Re b})`$ by (5). At the other good primes the analogous sum for index $`i_p>0`$ is bounded by $`p^{O_M(i_p)}`$ before $`A^{i_p}`$, since the shell sums decay geometrically there. The exceptional tests have an absolutely summable ball expansion with the same volume weight in this range. Each finite product of such balls cuts out a rational lattice coset of real step equal to the reciprocal of its finite volume, by the Chinese remainder theorem. The absolute real sum is bounded by a constant times one plus that volume, by decay of $`f_{\infty,b}`$. Thus the original expansion is absolutely summable. Its transformed zero modes are absolutely summable by volume, and for nonzero modes the preceding estimates apply to the individual balls. This proves (12) by summation and also proves agreement with (1) on the initial region.

## 4. Cancellation of apparent poles

At $`p\in S`$, set $`E_p(b)=(1-B)\widehat f_{p,b}(0)`$. The constant angular tail at infinity gives a geometric sum of ratio $`B`$, so $`E_p`$ is entire and
```math
E_p(1/2)=(1-\lambda)f_p([Te_2]).
```
In particular the zero-mode factor $`Z(2b-1)\prod_{p\in S}\widehat f_{p,b}(0)`$ in (12) equals $`\zeta(2b-1)\prod_{p\in S} E_p(b)`$, with no exceptional-prime denominators left.

At the real place, for large $`|x|`$ the integrand at frequency zero is
```math
|x|^{-2b}\,\|T(1/x,1)\|_\infty^{-2b}
                                  f_\infty([T(1/x,1)]) .
```
Taylor expansion of the smooth factor to arbitrary order at $`1/x=0`$ continues the integral. The two tails cancel the odd powers. Thus the only possible simple poles are $`b=1/2-j,\ j\ge0`$, and the residue at $`b=1/2`$ is $`\|Te_2\|_\infty^{-1}f_\infty([Te_2])`$. The poles with $`j\ge1`$ cancel against the trivial zeros of $`\zeta(2b-1)`$.

Finally let $`\kappa_S=\prod_{p\in S}(1-p^{-1})`$. Along $`b=1/2`$, the residue of the second line of (12) is
```math
-\tfrac12\,\kappa_S R_f(1/2)\, U\, Z(2s-2) Z(s-1)
```
by $`\zeta(0)=-1/2`$. The first line has exactly the opposite residue by (11) and $`\operatorname{Res}_{b=1/2}Z(2b)=\kappa_S/2`$. This cancellation holds meromorphically in the other parameters. After clearing (2) the numerator of the putative pole vanishes on the whole hyperplane by holomorphic uniqueness, also at the intersections with the other pole divisors. Inspection of (12) proves the assertion.

All four listed divisors can occur. To see the three coming from the second line, take nonnegative angular tests supported in a bounded part of the affine chart, with positive integrals. The root then makes no contribution. At generic real points of each listed zero-mode hyperplane away from the intersections, the other zeta factors are finite and nonzero and $`U`$ tends to one as $`\Re a`$ increases. To see the divisor $`s=2`$, take a test nonzero at the root and real $`b>1`$. Only the first line has a pole there, and $`V`$ tends to one in the same limit.
