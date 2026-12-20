# Uniqueness at fixed invariant parameter by an angular energy bound

Use the notation of [`incidence-energy.md`](incidence-energy.md) with
```math
A=z^2,\qquad B=w^2,\qquad C=t/(zw),\qquad q=t^2,\qquad
      0<|t|<1,\qquad\lambda=p^{-1}.
```
The prime is good and odd, the reduction is smooth and both projections are finite. Rational ramification in either projection is allowed.

**Theorem.** For every $`p\ge 25000`$ and every such $`t`$, the square-summable solutions of the three coefficient equations (2)–(3) of the energy note have dimension exactly one. Here both coordinate versions of (2) are included. This refers to the full identities before projection onto the nonnegative indices. The bound on $`p`$ is only a sufficient one.

The proof first gives pointwise proportionality in the two spectral variables by taking an alternating tensor product in the angular variables. The proportionality factor could a priori be a meromorphic elliptic function. Its denominator would shift the divisor exponent by a strictly negative integer, which a second application of the same bound forbids.

## 1. An angular inequality

On the angular $`L^2`$ space with the two probability measures, write
```math
d=v_p(F(v_1,v_2)),\qquad
 \langle R\rangle_f=\sum_{r,s\ge0}(r+s)\|\Delta_r^1\Delta_s^2 f\|^2 .
```
For every $`f`$ of finite energy,
```math
\int d\,|f|^2
       \le \frac9{10}\langle R\rangle_f+\epsilon_p\|f\|^2,\qquad
     \epsilon_p=\frac{1152p}{(p-1)^2}.                           \tag{1}
```
For the proof fix $`k\ge1`$, $`L=\lceil5k/4\rceil-1`$, and decompose $`f=f_{\rm low}+f_{\rm high}`$ by $`r+s\le L`$ and its complement. Group the low components in orthogonal rows $`f_r=\Delta_r^1 E_{L-r}^2 f`$ for $`0\le r\le L`$. By the two cell bounds (5) of the energy note,
```math
\|\mathbf1_{d\ge k} f_r\|^2\le4p^{-e_r}\|f_r\|^2,\qquad
 e_r=\max(k-\max(r,L-r),\ \lceil k/2\rceil-\min(r,L-r)).
```
In particular $`e_r\ge (k+\lceil k/2\rceil-L)/2>k/8`$. Each integer value of $`e_r`$ occurs at most four times, since on each half of the interval it is the maximum of two affine functions with slopes $`1,-1`$. The triangle and Cauchy–Schwarz inequalities give
```math
\|\mathbf1_{d\ge k}f_{\rm low}\|^2
      \le\frac{16 p^{-\lfloor k/8\rfloor-1}}{1-p^{-1}}\|f\|^2 .
```
For the high part simply bound by $`\|f_{\rm high}\|^2`$. Sum over $`k`$ using $`(a+b)^2\le (9/8)a^2+9b^2`$, with $`a`$ the high norm. Each depth pair contributes to the high part for at most $`4(r+s)/5`$ indices $`k`$. The other sum is bounded by $`\epsilon_p`$ as each value of $`\lfloor k/8\rfloor`$ occurs at most eight times. This proves (1). The estimate is unchanged for auxiliary Hilbert-space values, by applying it to an orthonormal expansion.

## 2. The two spectral moments

Allow $`N=1`$ or $`2`$ copies of the angular pair. In the tensor space let $`d_*=d_1+\cdots+d_N`$ and let $`\langle R_*\rangle`$ use the sum of all $`2N`$ angular depths. For a vector on the spectral torus put
```math
h(z,w)=\sum_{l,m}h_{lm}z^{-l}w^{-m}.
```
Suppose the coefficients decay exponentially in $`|l|+|m|`$ in angular norm. In this argument all integer pairs are permitted. Assume the first Fourier equation is the tensor power of the original one: on a tensor component with first depths $`r_1,\ldots,r_N`$, inversion $`z\mapsto1/z`$ has the pullback multiplier
```math
z^{-2\sum r_j}\,
   \left(\frac{1-\lambda z^{-2}}{1-\lambda z^2}\right)^{\#\{j:r_j=0\}} .
                                                                    \tag{2}
```
Use the corresponding second equation in $`w`$. The divisor equation we allow is
```math
h_{lm}=\varepsilon\,t^{l+m-d_*+k}
                      h_{d_*-k-m,\,d_*-k-l},\qquad
                         k\ge0,\quad \varepsilon\in\{1,-1\}.      \tag{3}
```
All exponents here are integers and the identity is on individual valuation shells. Norms and moments of $`h`$ below include integration with normalized Haar measure on both spectral circles.

We claim
```math
\frac1{10}\langle R_*\rangle_h+k\|h\|^2
       \le N\left(\epsilon_p+\frac4{p-1}\right)\|h\|^2 .          \tag{4}
```
Indeed $`i\partial_\theta`$, $`z=e^{i\theta}`$, acts by $`l`$ on $`z^{-l}`$. Differentiate the inversion using that (2) has modulus one and inversion reverses the angular derivative. The integral of the first moment on each tensor component is therefore the integral of the squared norm times half the logarithmic derivative $`i\partial_\theta\log`$ of the multiplier. The latter is
```math
\sum r_j-2\#\{j:r_j=0\}
                              \Re\frac{\lambda z^2}{1-\lambda z^2}.
```
This computation first applies to a single depth component. The sum of absolute spectral moments is finite by exponential decay, so summing also proves finiteness of the angular moment. Combining both variables gives
```math
\sum_{l,m}(l+m)\|h_{lm}\|^2
             \ge\langle R_*\rangle_h-\frac{4N}{p-1}\|h\|^2 .
```
By (1) in each pair the moment of $`d_*`$ is finite. At a fixed angular shell the involution in (3) negates $`g=l+m-d_*+k`$. For $`g>0`$ the norm on that side is $`|t|^g`$ times the norm on the opposite side. Pairing them proves
```math
\sum_{l,m}(l+m)\|h_{lm}\|^2
          \le \int d_*|h|^2-k\|h\|^2 .
```
Use (1) to conclude (4). The constants chosen give
```math
2\left(\epsilon_p+\frac4{p-1}\right)<\frac1{10}
                                             \quad(p\ge25000).
```
Thus no such nonzero vector exists with $`k\ge1`$. For $`N=2`$ none exists even with $`k=0`$ if the projection onto the joint angular constants vanishes.

## 3. Proportionality at each spectral argument

Every square-summable solution of the original three equations has exponential coefficient decay at this fixed $`t`$. In fact, for $`c=\Pi h`$ in the energy note the exact solution satisfies $`c=K(t)c`$. The truncation estimate there bounds the norm in $`l+m>L`$ by a constant times $`(p^{-5L/96}+|t|^{L/8})\|c\|`$. Small positive exponential weights on the two nonnegative indices are therefore allowed. The bounded weighted extension $`J`$ in §4 of that note gives exponential decay on all indices with a possibly smaller exponent. In particular the solution is holomorphic on a product annulus about $`|z|=|w|=1`$, with values in angular $`L^2`$.

For two solutions $`h_1,h_2`$ form the alternating tensor
```math
h_1(z,w)\otimes h_2(z,w)-h_2(z,w)\otimes h_1(z,w).
```
Its coefficients are exponentially decaying by convolution, and (2) holds on each angular depth component. For (3) restrict first to $`d_1,d_2`$ fixed and use the convolution of the two spectral coefficient identities, giving $`k=0,\varepsilon=1`$. The angular constant projection vanishes by antisymmetry. Hence (4) makes the tensor zero. It vanishes throughout the annulus by uniqueness of the Laurent coefficients.

Fix $`h_2\ne0`$. There is now a meromorphic scalar $`g`$ with $`h_1=g h_2`$ on the annulus. For example use a quotient of the evaluations by a fixed bounded linear functional nonzero on some value of $`h_2`$. Both inversion equations imply
```math
g(1/z,w)=g(z,1/w)=g(z,w)                          \tag{5}
```
there, since the pullbacks are invertible on the unit circles. All scalar identities involving meromorphic functions are understood off their poles first.

## 4. Continuing the scalar

For clarity the next step uses meromorphic continuation only of a quotient. Choose the linear functional defining $`g`$ supported on a fixed finite shell $`d=d_0`$, possible because the complement of their union has measure zero. On each such shell, including for the whole projected Hilbert vector, the divisor identity says
```math
h_j(z,w)=\big(t/(zw)\big)^{d_0} h_j(t/w,t/z).                  \tag{6}
```
Here it first asserts a Laurent coefficient identity. It implies convergence on the product annulus centered at $`(|t|,|t|)`$ by reflection from the unit annulus. Absolute norm convergence on the intervening logarithmic segment with a fixed open margin follows by Hölder interpolation of the Laurent series. Thus (6) is an analytic identity on this whole neighborhood. In the coordinates $`u=\log|z|/\log|t|,\ v=\log|w|/\log|t|`$ the quotient now continues to a neighborhood of $`u=v\in[0,1]`$, and there it satisfies
```math
g(t/w,t/z)=g(z,w).                         \tag{7}
```
Apply (5) to extend its definition also on neighborhoods of the other three reflected segments. The neighborhoods may be chosen convex in logarithmic coordinates and of common small thickness, so the pairwise overlaps are connected and meet the initial annulus. Their union is a connected tube on passing to logarithms.

The meromorphic tube theorem, namely extension of meromorphic functions on a tube to the tube over its convex hull, now gives $`g`$ on an open neighborhood of the full square $`[-1,1]^2`$. Equivalently one uses the meromorphic extension theorem to the envelope of holomorphy and Bochner's tube theorem. Periodicity in the imaginary logarithms persists by uniqueness, so the extension descends to the multiplicative variables. Equations (5) and (7) continue on the overlaps of a slightly enlarged square with its reflected images, by connectedness.

The transformations $`\iota_z,\iota_w`$ from (5) and $`D:(z,w)\mapsto(t/w,t/z)`$ give $`D\iota_wD\iota_z:(z,w)\mapsto(t^2z,w)`$. At $`u`$ near $`-1`$ and $`0<v<1`$, all intermediate points are in the enlarged square. This gives $`g(t^2z,w)=g(z,w)`$ on that region, hence on the whole connected overlap across the vertical boundary. Likewise across the horizontal boundary. Translating this square proves that $`g`$ is meromorphic on $`(\mathbb C^\times)^2`$, periodic under multiplication by $`q=t^2`$ in each variable, and invariant under (5) and (7).

## 5. Dividing by the pole divisor

Let $`\theta(z)=(z,q/z;q)_\infty`$ with the usual product notation. Define a pair of homogeneous coordinates
```math
U(z)=\big(\sqrt t\,\theta(z)\theta(1/z),
                                      \theta(tz)\theta(t/z)\big).
```
Choose one square root throughout. Its entries never vanish together. The ratio of the entries is an even elliptic coordinate on $`\mathbb C^\times/q^\mathbb Z`$, where even means invariant under inversion. Indeed $`\theta(q/z)=\theta(z)`$ and $`\theta(1/z)=-z^{-1}\theta(z)`$ give
```math
U(1/z)=U(z),\qquad U(t/z)=-z\,{\rm swap}(U(z))/\sqrt t .           \tag{8}
```
The coordinate has degree two, with a double zero at the class of one and a double pole at the class of $`t`$. It therefore realizes the quotient by inversion as the projective line.

By (5), $`g`$ descends to a meromorphic function on the product of these two projective lines, hence a rational function. Use a reduced quotient $`P/Q`$ of bihomogeneous polynomials of common bidegree with no common divisorial factor. If $`g`$ is constant we are done. Otherwise (7) preserves the pole divisor and exchanges the two rulings. Its bidegree must be $`(k,k)`$ with $`k>0`$. Under the projective involution which exchanges the factors and swaps the two coordinates in both, $`Q`$ is carried to $`\varepsilon Q`$ with $`\varepsilon=\pm1`$, since its zero divisor with multiplicities is preserved and the linear substitution squares to one. The holomorphic scalar
```math
\Theta(z,w)=Q(U(z),U(w))
```
is invariant under separate inversions. Equation (8) gives
```math
\Theta(t/w,t/z)=\varepsilon(zw/t)^k\Theta(z,w).        \tag{9}
```

The angular vector $`h_2/\Theta`$ is holomorphic on the initial annulus. Indeed
$`\Theta h_1=P(U(z),U(w))h_2`$ there, and the two scalar factors have no common divisor even after this substitution since the maps to the projective lines are locally finite. Away from their common zero set one can therefore use the quotient with nonvanishing denominator. The omitted set has codimension at least two and the quotient extends by Hartogs' theorem, also for Hilbert-valued holomorphic functions by the usual Cauchy integral proof. The same argument works on every fixed-$`d`$ projected diagonal tube of §4 by analytic continuation of the displayed identity.

This quotient has exponentially decaying coefficients in a smaller initial annulus. Its two angular Fourier equations are unchanged. On each fixed shell, (6) and (9) give the divisor equation with exponent $`d-k`$ and sign $`\varepsilon`$. Thus its coefficients satisfy (3) for $`N=1`$. This contradicts (4) since $`k>0`$, proving that $`g`$ is constant.

Finally the meromorphic family from [`incidence-energy.md`](incidence-energy.md) furnishes a nonzero vector at every $`t`$ by taking the leading Laurent coefficient if necessary. The two Fourier equations and the shellwise divisor identities pass to that coefficient. This proves existence and the asserted one-dimensionality. The argument does not prove that a chosen scalar normalization is regular at every parameter.

## 6. Uniform inversion away from the unit boundary

There is a complementary large-prime result on the scalar normalization. Fix $`0<\tau<1`$. For every sufficiently large good prime depending only on $`\tau`$, the solution $`H^0`$ with angular mean zero at the positive ties is holomorphic for $`|t|\le\tau`$ in the spectral Hilbert space of the energy note. The scalar $`c_p(q)`$ giving the pencil normalization $`H=c_p(q)H^0`$ of (17) in [`incidence-recursion.md`](incidence-recursion.md) is holomorphic and nonvanishing on $`|q|\le\tau^2`$ for all sufficiently large $`p`$. In fact, uniformly over the good models,
```math
c_p(q)\longrightarrow
                   \prod_{h\ge1}\frac{1-q^h}{1+q^h}
                  \qquad(p\to\infty)                            \tag{10}
```
locally uniformly in $`|q|<1`$. We prove this by analyzing the terms that survive in a weighted norm as $`p`$ grows.

Use the projected equation $`(1-K_*(t))c=e_{00}`$ of the energy note. Here $`c=\Pi h`$ denotes the vector of projected coefficients, distinct from the scalar $`c_p`$. Choose fixed numbers
```math
0<\delta<\beta,\qquad \tau e^{2\beta}<1,\qquad
       \alpha=\tfrac12\log p-\delta .
```
We take $`p`$ large enough that $`\alpha>0`$. On angular depths $`r,s`$ and indices $`l,m`$, use the weight
```math
\exp\{\alpha(|l-r|+|m-s|)+\beta(l_++m_+)\}.              \tag{11}
```
The extension $`J`$ from the projected space to both Fourier equations is bounded uniformly in $`p`$ with these weights. For a positive angular depth the reflection preserves the distance in (11) and decreases the positive index. On the zero-depth part the geometric inversion in §1 of the energy note costs a geometric ratio at most $`\lambda e^{2\alpha}=e^{-2\delta}`$, and the even extension preserves the distance to zero.

We recall the block estimate and spell out the equality cases. In a nonzero output row $`l,m\ge0`$ let $`L=l+m,\ R=r+s`$, where $`r\le l,\ s\le m`$ are output depths. In a term of the operator the input after $`J`$ has indices $`l-g,m-g`$ and angular depths $`i,j`$, with $`I=i+j`$. For $`1\le g\le L`$ restrict to the shell $`d=d_0=L-g`$ and include $`t^g`$. For $`g=0`$ use $`d\ge d_0=L`$. The logarithmic weight difference in the $`\alpha`$ part is
```math
D=L-R-|d_0-m-i|-|d_0-l-j|\le 2d_0-R-I .
```
Put
```math
\begin{split}
   b(d,r,s)&=\max(0,d-\max(r,s),\,3d/4-(r+s)/2),\\
   M_0&=b(d_0,r,s)+b(d_0,i,j).
\end{split}
```
In particular $`M_0\ge2d_0-R-I`$. Applying the cell estimates (5) of the energy note on each side of the shell and taking square roots bounds the block, from the weighted input after $`J`$ to the weighted output, by
```math
4(\tau e^{2\beta})^g e^{-\delta M_0}
                                   e^{-\alpha(M_0-D)} .          \tag{12}
```
For the bound $`3d/4-(r+s)/2`$ take the larger of $`d-\max(r,s)`$ and $`d/2-\min(r,s)`$. For $`g\le L/8`$ the output bound alone has $`b(d_0,r,s)\ge5L/32`$. For $`g>L/8`$ the first factor in (12) decays exponentially in $`L`$. For $`I>4L`$ use also $`M_0-D\ge I-2L`$. The number of blocks at fixed $`I,L`$ is bounded by an absolute polynomial. Thus large output $`L`$ or large input depth $`I`$ can be truncated with a norm error tending uniformly to zero, independently of the angular dimensions and of all sufficiently large primes. Each block at a fixed prime is finite rank, so the operator is compact.

At fixed bounded indices the terms with $`M_0>D`$ tend to zero in this norm. For a surviving term one necessarily has
```math
\begin{gathered}
 M_0=D=2d_0-R-I,\qquad i\ge l-g,\quad j\ge m-g,\\
 \min(i,j)=0,\quad I\le d_0/2,\qquad
 \min(r,s)=0,\quad R\le d_0/2.                                 \tag{13}
 \end{gathered}
```
The index inequalities are exactly the equality cases in the two absolute values. Equality $`b(d_0,i,j)=d_0-I`$ requires $`d_0-\max(i,j)\le d_0-I`$ and $`3d_0/4-I/2\le d_0-I`$, proving the input depth assertions. The output assertions are identical.

Consider which projected inputs can supply these terms of $`J`$. At a positive first depth $`i`$ the supplying first index is $`2i-l+g`$ by (13). At depth zero we have $`l-g=-a\le0`$ and the extension formula is
```math
h_{-a}=\sum_{u\ge0}\lambda^u
                   \big(c_{|a-2u|}-\lambda c_{|a-2u|+2}\big)
```
in that coordinate. In the weighted norm the contribution of indices strictly above $`a`$ tends to zero for fixed $`a`$: the input then has no smaller weight and each coefficient contains a positive power of $`\lambda`$, with a summable geometric tail. The coefficient from index $`a`$ itself is $`1+o(1)`$. For $`a=0`$ it is exactly one by telescoping. This proves that, up to an operator tending to zero on each fixed output truncation, the supplying first index is at most $`2i-l+g`$ in both cases. Apply the same reasoning to the second index. Their total is at most
```math
2I-L+2g=L+2(I-d_0)\le L-d_0 .                         \tag{14}
```
In particular when $`d_0>0`$ only strictly lower rows can contribute at leading order. When $`d_0=0`$, (13) forces all four angular depths to be zero. The only surviving contribution at equal total index then takes the input $`(m,l)`$ to output $`(l,m)`$, with scalar $`t^L\Pr(d=0)(1+o(1))`$. This acts on the joint angular constants and has norm at most $`\tau^L+o(1)`$ on the row of total index $`L`$. The row $`L=0`$ was removed in $`K_*`$.

For completeness suppose a uniform lower bound for $`1-K_*`$ failed along a sequence $`p\to\infty,\ |t|\le\tau`$. Take projected unit vectors $`c`$ in the respective weighted norms with $`(1-K_*)c\to0`$. At $`L=0`$ the components tend to zero. Induct on $`L`$ using (12)–(14). Each earlier row tends to zero and has bounded operator coefficient. The equal-row norm is at most $`\tau^L+o(1)<1`$ for $`L>0`$, and all remaining terms have norm tending to zero, by first truncating $`I`$ and then using (13). Hence every fixed row tends to zero. The uniform output tail estimate following (12) gives a contradiction to the unit norms. By the Fredholm alternative, the inverse exists and is uniformly bounded for all sufficiently large $`p`$ in the stated region. The operator is holomorphic by the same truncation estimates on slightly larger compact disks. Thus the germ with the specified mean normalization continues holomorphically, with bounded norm (11).

## 7. Recovering the scalar uniformly

We use the notation of (18)–(19) of the recurrence note. The incidence measure $`d\omega`$ there has mass $`n_p/p`$, bounded above and away from zero for large $`p`$ by the genus-one point count. Restriction to the curve on a component of depths $`r,s`$ has norm
```math
\|f|_{F=0}\|_{L^2(d\omega)}
                      \le C p^{3(r+s)/8}\|f\|_{L^2}.             \tag{15}
```
Indeed for any $`n\ge\max(1,r,s)`$ the squared restricted norm equals $`p^n\int{\bf1}_{d\ge n}|f|^2\,d\ell_1d\ell_2`$ by smooth lifting. For $`r+s>0`$ take $`n=\max(r,s)`$ and the last bound in (5) of the energy note. This gives exponent at most $`\max(r,s)/2+\min(r,s)\le3(r+s)/4`$ before taking square roots. At $`r=s=0`$ use the total mass.

Set $`z=w=\sqrt{pt}`$, so $`A=B=t/\lambda,\ C=\lambda`$. The common sign of the square roots has no effect because $`l,m`$ have equal parity. For $`|t|=\tau`$ one can restrict the Fourier series at this argument to the curve with a uniform bound in $`L^2(d\omega)`$. Indeed in each coordinate the ratio of the factor in (15) times the modulus of the spectral power to its weight in (11) is
```math
p^{3r/8}(p\tau)^{-l/2}
                      e^{-\alpha|l-r|-\beta l_+}.
```
For $`l<0`$ this is $`p^{-r/8}e^{\delta r}(\sqrt\tau e^\delta)^{|l|}`$. For $`l\ge0`$ use $`|l-r|+l\ge r`$ and $`\alpha=\frac12\log p-\delta`$ to bound it by
```math
p^{-r/8} e^{\delta r}
                    e^{-\alpha(|l-r|+l-r)}
                    (\tau^{-1/2}e^{-\beta+\delta})^l .
```
In this last expression the factor in parentheses can exceed one. For $`l\le2r`$ absorb it by $`p^{-r/8}`$, and for $`l>2r`$ use $`|l-r|+l-r\ge l`$. This gives a uniformly square-summable bound for large $`p`$. Applying Cauchy–Schwarz in all four indices proves the restriction claim.

The same restriction is holomorphic for $`0<|t|\le\tau`$. In applying the estimate locally at smaller $`|t|`$, take $`\beta`$ just below $`-\log|t|/2`$, keeping the difference bounded by a fixed small constant and retaining $`\beta>\delta`$. The weighted meromorphic solution in each such space agrees by inclusion with the holomorphic unweighted solution, so all its possible poles there are removable. This use of the meromorphic statement of §6 of the energy note needs no uniform inverse bound as $`\beta`$ approaches the limiting value. The bound just proved on the outer circle does use the uniform inverse at the fixed $`\beta`$. At zero the restriction agrees with the original convergent series for sufficiently small $`|t|`$ at each fixed large prime, since $`\lambda<1/32`$ and $`|A|=|B|=p|t|`$. In particular it continues through zero.

Define $`V_p^0(t)`$ to be the probability mean on the curve of this restriction of $`H^0`$ multiplied by $`1-\lambda`$. Let $`V_p(t)`$ be the right-hand scalar of (18) of the recurrence note with both arguments $`t`$ and $`q=t^2`$. By the initial identity (19) there,
```math
\frac{V_p^0(t)}{V_p(t)}=\frac1{c_p(t^2)}         \tag{16}
```
as a germ. The explicit products for $`V_p`$ and its reciprocal are uniformly bounded on every compact subdisk of $`|t|<1`$. The left side of (16) is holomorphic and even. By the uniform outer-circle bound and the maximum principle it gives a uniformly bounded holomorphic continuation of the reciprocal scalar on the disk $`|q|\le\tau^2`$.

By (30) of the recurrence note and $`|a_p|\le2\sqrt p`$, these reciprocals tend near zero to
```math
\prod_{h\ge1}\frac{1+q^h}{1-q^h} .
```
Local boundedness and the uniqueness principle for normal families extend the convergence to every compact subdisk of $`|q|<1`$. More precisely, apply the boundedness just proved on a slightly larger subdisk and then take convergent subsequences, along any sequence of primes tending to infinity and arbitrary admissible models. The limiting product has no zeros in this disk. Thus the reciprocals are eventually nonzero on the chosen compact subdisk, and inversion proves (10). This leaves open possible exceptional primes for a given $`q`$, and makes no assertion at the boundary $`|q|=1`$.
