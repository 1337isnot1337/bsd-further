# Two coefficients of the height series for a pencil of quadrics

Calculation over $`\mathbb Q`$. We evaluate two iterated limits of the same series. We continue the coefficients obtained in the first limits. No joint continuation of the original series is assumed or proved.

## 1. The series and the two constants

Fix an elliptic curve in a global minimal Weierstrass equation. Use $`H=2\widehat h`$, the canonical logarithmic $`x`$-height, and let $`r>0`$, $`R_E`$, $`d`$ be its algebraic rank, regulator in this metric and rational torsion order. Write $`\Omega_E=\int_{E(\mathbb R)}|\omega|`$ for its minimal differential, $`c_p=[E(\mathbb Q_p):E_0(\mathbb Q_p)]`$ and $`n_p`$ for the smooth special fiber count. Thus $`n_p=p+1-a_p`$ at good primes and $`p-a_p`$ at bad primes.

In coordinates $`(u,x,y,w)`$ on $`\mathbb A^4`$ use the degree-four embedding by $`(1,x,y,x^2)`$ with equations
```math
Q_1=x^2-uw,\qquad
      Q_2=y^2+a_1xy+a_3uy-xw-a_2x^2-a_4ux-a_6u^2 .
```
Here the $`a_i`$ in the equations are the Weierstrass coefficients. These quadrics cut out the projective curve, with the one point $`(0,0,0,1)`$ outside the usual affine chart. The gradients are independent there, also on reduction. For an integral vector $`v`$ put $`g(v)=\gcd(Q_1(v),Q_2(v))\ge0`$. Use Euclidean norms and set
```math
Z(z,s)=
  \sum_{\substack{v\in\mathbb Z^4_{\rm prim}/\{\pm1\}\\g(v)>0}}
               \|v\|^{-z}\left(\frac{g(v)}{\|v\|^2}\right)^s .
```
Define
```math
\begin{aligned}
  A(s)&=\lim_{b\downarrow4}(b-4)\,Z(b-2s,s)
                                    &&(\Re s<0),\\
  B(s)&=\lim_{z\downarrow2}(z-2)^2\, Z(z,s)
                                    &&(\Re s\text{ sufficiently large}).
 \end{aligned}                                                     \tag{1}
```
The first coefficient continues meromorphically to a neighborhood of $`s=2`$ from its defining half-plane. The second continues holomorphically to $`\Re s>-1`$. With $`r_{\rm an}=\operatorname{ord}_{s=1}L(E,s)`$ and $`C_E=\lim_{u\to0}u^{-r_{\rm an}}L(E,1+u)`$, the results are
```math
\boxed{\displaystyle
  \lim_{u\downarrow0}u^{r_{\rm an}-1} A(2-u)
       =-\frac{\pi^2}{\zeta(2)}\frac{\prod_p c_p}{C_E},\qquad
  \lim_{u\downarrow0}u^{1+r/2} B(-1+u)
       =\frac{\pi^{r/2}}{\zeta(2)^2}\frac{d\,\Omega_E}{\sqrt{R_E}}.}  \tag{2}
```
The second limit concerns the full series. Smooth split quadrics give its leading term. Singular members contribute to $`B`$ but disappear after the displayed normalization because $`r>0`$.

## 2. The ambient coefficient

For $`\Re s<0`$ the weight $`g(v)^s`$ is bounded on $`g(v)>0`$. Give the omitted vectors weight zero. The mean of this weight including primitivity is the product of the local integrals
```math
E_p(s)=\int_{\mathbb Z_p^4\setminus p\mathbb Z_p^4}
                p^{s\min_i v_p Q_i(v)}\,dv
```
with the unit cube of volume one. To justify the mean, first keep finitely many primes, where the integral follows from ordinary residue counting by truncating the valuations. The uniform error from truncation at any one such prime tends to zero since $`\Re s<0`$. For the discarded primes one only needs the density of vectors with $`p\mid Q_1,Q_2`$ for some large $`p`$. In a ball of radius $`Y`$, primes $`P<p\le Y`$ cost $`O(Y^4\sum_{p>P}p^{-2})`$ by the $`O(p^2)`$ cone count. For $`p>Y`$, fix $`u,y,w`$ and take the resultant of the two quadrics in $`x`$. It is a fixed nonzero polynomial by coprimality, of size $`O(Y^{O(1)})`$ in the ball. Its zero set costs $`O(Y^3)`$ vectors including $`x`$. Otherwise only $`O(1)`$ primes $`>Y`$ divide the resultant, and $`Q_1`$ is monic in $`x`$, giving $`O(1)`$ choices per prime. This also bounds the failure of primitivity. Sending $`P`$ to infinity proves the mean. Partial summation and the area $`2\pi^2`$ of the unit three-sphere give
```math
A(s)=\pi^2\prod_p E_p(s).
```

For $`j\ge1`$, the density of primitive local vectors with both valuations at least $`j`$ is
```math
(1-p^{-1})p^{-2j}\,
             \frac{\#\{Q_1=Q_2=0\text{ in }\mathbb P^3(\mathbb Z/p^j)\}}{p^j}.
```
The last quotient is $`n_p/p`$ at good primes. At a fixed bad prime it is eventually $`c_p n_p/p`$. Here are details for the latter assertion. Use the projective chart of the first unit coordinate, normalized to one, partitioning the integral projective points into compact open domains. The quotient is $`p^{2j}`$ times the sum of chart volumes where both equations lie in $`p^j\mathbb Z_p`$. Near every actual zero the implicit function theorem gives coordinates consisting of the two equations and one free parameter. The Jacobian absolute value is locally constant and nonzero on sufficiently small such boxes. Compactness gives a finite disjoint subdivision near the zeros, with images products of balls, and a compact remainder away from the common zero set. For large $`j`$ this gives exactly the integral of the absolute value of the residue differential. It agrees up to sign between charts by homogeneity of the two quadrics of total degree four. In $`u=1`$, eliminate $`w`$ by $`Q_1`$ to obtain the minimal differential $`dx/(2y+a_1x+a_3)`$. Each smooth disk has measure $`1/p`$ and translation by component representatives proves the asserted value.

Consequently at good primes
```math
E_p(s)=1-p^{-4}
          +(1-p^{-1})\frac{n_p}{p}p^{-2}
                             \frac{p^s-1}{1-p^{s-2}} .
```
At bad primes the same formula with $`c_p n_p`$ in place of $`n_p`$ holds up to a polynomial in $`p^s`$ by the eventual density. Put $`u=2-s`$,
```math
D_p(u)=(1-p^{-u})E_p(2-u),\qquad
   K_p(u)=\frac{D_p(u)L_p(E,1+u)}{1-p^{-1-2u}} .
```
For good primes the exact expression is
```math
D_p(u)=1-p^{-2}+(1-p^{-1})a_p/p^3
       +p^{-u}\big(-p^{-2}+p^{-4}-(1-p^{-1})a_p/p\big).
```
Using $`L_p(E,1+u)^{-1}=1-a_p/p^{1+u}+p^{-1-2u}`$, the terms of size $`p^{-1/2-u}`$ and $`p^{-1-2u}`$ cancel in $`K_p(u)-1`$. More explicitly the numerator of
```math
K_p(u)-1=
   \frac{D_p(u)-(1-p^{-1-2u})(1-a_p/p^{1+u}+p^{-1-2u})}
        {(1-p^{-1-2u})(1-a_p/p^{1+u}+p^{-1-2u})}
```
is $`O(p^{-3/2+3/10}+p^{-2+4/10})`$ on $`\Re u\ge-1/10`$, by Hasse's bound. Thus the product converges normally near and to the right of zero. At all primes
```math
D_p(0)=(1-p^{-1})(1-p^{-2})c_p n_p/p,\qquad
           K_p(0)=c_p(1-p^{-2}),
```
using $`L_p(E,1)^{-1}=n_p/p`$. Therefore
```math
A(2-u)=\pi^2\,\frac{\zeta(u)\prod_p K_p(u)}
                            {\zeta(1+2u)L(E,1+u)} .                \tag{3}
```
This gives continuation by the classical continuations of the zeta function and the modular elliptic $`L`$-function. Since $`\zeta(0)=-1/2`$, (3) gives the first result in (2).

## 3. The pencil and its local densities

Each vector of the series determines a unique primitive direction $`(a,b)`$ up to sign with $`[Q_1:Q_2]=[a:b]`$. Write
```math
T=(a^2+b^2)^{1/2},\qquad F=aQ_2-bQ_1,\qquad
       W_s(v)=\|(Q_1(v),Q_2(v))\|^s\quad(v\in S^3).
```
On this member the angular weight in $`Z`$ is $`T^{-s} W_s`$. Initially take $`\Re s>0`$ and give $`W_s`$ the value zero at common zeros.

For $`a\ne0`$ put $`\lambda=b/a`$. In $`Q_2-\lambda Q_1`$ the coefficient of $`w`$ is $`-(x-\lambda u)`$. Subtracting multiples of $`x-\lambda u`$ by a linear change of $`w`$ leaves the binary form
```math
y^2+(a_1\lambda+a_3)uy
                     -(\lambda^3+a_2\lambda^2+a_4\lambda+a_6)u^2 . \tag{4}
```
Thus a smooth member is split precisely for $`\lambda=x(P)`$ with $`P\in E(\mathbb Q)\setminus E[2]`$. These points occur in pairs $`P,-P`$. A repeated root gives a rank-three cone. The member $`a=0`$ is another such cone. These are all the singular members, even geometrically. In particular there are at most four rational singular directions.

Every split or singular member has the same primitive local Leray density
```math
\sigma_p(F)=(1-p^{-1})(1+p^{-1})^2               \tag{5}
```
at **all** primes. We take Leray measure on $`F=0`$ with standard local Haar measures, using the smooth part for a cone. To prove (5), when $`\lambda\in\mathbb Z_p`$, $`a`$ is a unit and the roots of (4) are integral by monicity. If $`\mu=1/\lambda\in p\mathbb Z_p`$, use $`Q_1-\mu Q_2`$ and eliminate $`u-\mu x`$ instead. The remaining binary quadratic is monic up to a unit in $`x`$, with leading coefficient $`1+\mu a_2+\mu^2a_4+\mu^3a_6`$. Its roots are again integral, including a repeated root when the member is singular. This also works for $`\mu=0`$. Unit changes and translations now give over $`\mathbb Z_p`$
```math
XW=Y(Y-p^n U),\qquad n\ge0,
```
or $`XW=Y^2`$ for a cone. No division by 2 occurs.

For $`n=0`$, count the $`(p-1)(p+1)^2`$ nonzero rank-one matrices modulo $`p`$, all smooth. For $`n\ge1`$ or the cone, the ternary equation $`XW=Y^2\bmod p`$ has $`p^2-1`$ nonzero solutions, all smooth, giving density $`1-p^{-2}`$ with $`U`$ free. For the remainder $`U`$ is a unit and $`X,W,Y`$ are multiples of $`p`$. Dividing all three by $`p`$ and the equation by $`p^2`$ gives the additional density $`p^{-1}(1-p^{-1})\rho_{n-1}`$, where $`\rho_j`$ is the unrestricted ternary density for $`U=1`$. A unit $`U`$ gives the same value by scaling. For $`j=0`$ direct counting gives $`p^2+p`$ smooth solutions, hence $`\rho_0=1+p^{-1}`$. For $`j\ge1`$ the same subdivision gives $`\rho_j=1-p^{-2}+p^{-1}\rho_{j-1}=1+p^{-1}`$. On the cone the subdivision continues indefinitely and the geometric series gives the same value, with the singular axis omitted. Adding the two contributions proves (5).

## 4. Why nonsplit quadrics contribute no double pole

For each nonsplit smooth member, the count up to $`Y`$ is $`O(T^{O(1)}Y^2)`$. The implied powers depend only on the original curve. In fact the rational changes giving (4), with denominators cleared, send integral vectors injectively into integral solutions of
```math
XW=f(Y_1,U)
```
of size at most $`V=T^{O(1)}O(Y)`$. The binary form $`f`$ has integral coefficients of height $`T^{O(1)}O(1)`$ and nonsquare discriminant $`D`$. One can clear its coefficient denominators by scaling $`W`$. When $`X=0`$ the binary form vanishes only at the origin, so these solutions cost $`O(V)`$.

Put $`R(n)=\#\{(y,u)\bmod n:f(y,u)=0\bmod n\}`$. We first show
```math
\sum_{n\le V}R(n)/n\ll T^{O(1)}V .          \tag{6}
```
At primes $`p\nmid2D`$, with $`\chi`$ the primitive quadratic character of the discriminant square class, direct counting gives
```math
\sum_{j\ge0}\frac{R(p^j)}{p^j}X_0^j
                     =\frac{1-\chi(p)X_0/p}
                            {(1-X_0)(1-\chi(p)X_0)} .
```
Indeed the primitive residue solutions contribute $`(1+\chi(p))(1-p^{-1})`$ after dividing by $`p^j`$. The remaining solutions contribute $`p^{-1}`$ for $`j=1`$ and $`R(p^{j-2})/p^{j-2}`$ for $`j\ge2`$. The coefficients of the denominator inverse are those of $`1*\chi`$. They are nonnegative, and their sum up to $`V`$ is $`O((1+\log\operatorname{cond}\chi)V)`$ by the formula $`\sum_{d\le V}\chi(d)\lfloor V/d\rfloor`$, periodic cancellation and partial summation. The numerator factors give an absolutely summable convolution when weighted by $`1/n`$.

For completeness the bad-prime modifications cost at most a polynomial in $`T`$. Write $`A\ne0`$ for a leading coefficient of $`f`$. Completing the square after multiplying by $`4A`$ bounds the number of possible first coordinates for fixed second coordinate modulo $`p^j`$ by $`4p^{v_p(2A)}p^{j/2}`$. This uses the elementary bound for square roots modulo prime powers, separating the valuation and the at most four unit roots. Hence the product over $`p\mid2D`$ of $`1+\sum_{j\ge1}R(p^j)/p^{2j}`$ is $`O(T^{O(1)})`$, by the height bounds on $`A,D`$. The missing denominator factors at these primes cost at most $`\prod_{p\mid2D}(1+1/p)^2`$ in absolute convolution norm. Multiplicativity proves (6).

For $`n=|X|\le V`$, cover $`|Y_1|,|U|\le V,\ |f(Y_1,U)|\le n V`$ by integer boxes of side $`n`$. Every box meeting this set is in a constant enlargement with $`|f|\ll T^{O(1)}nV`$ by the derivative bound. The enlarged set has area $`O(T^{O(1)}nV(1+\log(V/n)))`$. Indeed over $`\mathbb R`$ a nonsingular binary quadratic is equivalent up to sign to a sum of squares or a product of two coordinates, by a change with norm and inverse norm polynomial in its height since $`|D|\ge1`$. In the product case integrate the reciprocal of one coordinate outside the central strip. Thus there are $`O(T^{O(1)}(V/n)(1+\log(V/n)))`$ boxes. Each contains at most $`R(n)`$ admissible pairs, with $`W`$ then determined. Summing by (6), or in dyadic blocks, proves the count. Partial summation now excludes a double pole on any such member.

## 5. Double-pole constants on the other members

For a bounded continuous even weight $`W`$ on the unit sphere define the angular integral
```math
I_F(W)=\int_{\substack{v\in S^3,\ F(v)=0\\\nabla F(v)\ne0}}
                  W(v)\frac{d\mathcal H^2(v)}{\|\nabla F(v)\|}.
```
Here $`\mathcal H^2`$ is surface area. Homogeneity makes the gradient tangent to the sphere on the zero set. The real Leray measure on the cone is $`r_0\,dr_0`$ times this angular measure. On a smooth split member we claim
```math
\lim_{z\downarrow2}(z-2)^2
       \sum_{\substack{v\in\mathbb Z^4_{\rm prim}/\{\pm1\}\\F(v)=0}}
            \frac{W(v/\|v\|)}{\|v\|^z}
           =\frac12 I_F(W)\prod_p(1-p^{-1})\sigma_p(F).            \tag{7}
```
On a singular member the factor $`1/2`$ is replaced by $`1/4`$. We prove both normalizations.

Choose an invertible integral matrix $`D_0`$ over $`\mathbb Q`$ with $`F(D_0 t)=c F_0(t)`$, $`c\ne0`$, where $`F_0`$ is the two-by-two determinant or $`XW-Y^2`$. Such matrices of polynomial height in $`T`$ follow from (4), whose rational roots have polynomial height by the rational root theorem. For $`t`$ primitive write $`b(t)=\gcd(D_0t)`$, dividing $`|\det D_0|`$. It is determined by $`t\bmod|\det D_0|`$. The primitive projective image has norm $`\|D_0t\|/b(t)`$.

For the determinant use $`t=\Phi(a',b')=a'\otimes b'`$ with both integer two-vectors primitive. Each projective point occurs four times through the two signs. For the cone, outside its vertex use
```math
t=\Phi((a',b'),(h,u'))=(h a'^2,h b'^2,h a'b',u')
```
in coordinates $`(X,W,Y,U)`$, where $`(a',b')`$ and $`(h,u')`$ are primitive and $`h>0`$. Indeed the primitive ternary direction of $`XW=Y^2`$ is the square parametrization up to sign, by coprimality. There are two choices of the sign of $`(a',b')`$. The vertex contributes at most one projective point.

In either case let
```math
\beta_p=\int_{\substack{\alpha',\beta'\in\mathbb Z_p^2\\
                              \text{both primitive}}}
                  \|D_0\Phi(\alpha',\beta')\|_p^{-2}\,
                                  d\alpha'\,d\beta',
```
where the $`p`$-adic norm is the maximum and the formulas for $`\Phi`$ are the same over local rings. Put $`J(t)=\|D_0 t\|^{-2}W(D_0 t/\|D_0 t\|)`$, and define
```math
\begin{aligned}
   I_0&=\int_{S^1\times S^1}J(a'\otimes b')\,da'\,db'
                                            &&\text{for the determinant},\\
   I_0&=\int_{S^1}\int_{\mathbb R}
                 J(a'^2,b'^2,a'b',u')\,du'\,d(a',b')
                                            &&\text{for the cone}.
  \end{aligned}
```
Circles have ordinary arc length. In both cases the left side of (7) equals
```math
\frac14 I_0\prod_p\beta_p .             \tag{8}
```

For the determinant, polar summation over nonzero integer two-vectors in a fixed residue class modulo $`D_1`$ gives
```math
(z-2)\sum_{a'\text{ in class}}\|a'\|^{-z}\varphi(a'/\|a'\|)
                  \longrightarrow D_1^{-2}\int_{S^1}\varphi
```
for continuous $`\varphi`$, by lattice counting and partial summation. Use this twice and divide by four for signs. For finitely many local conditions include those at primes dividing $`\det D_0`$, which determine $`b(t)^z`$. In summing before full primitivity one uses just this bounded residue weight, defined by the indicated primes. On these admitted residues it tends uniformly to the finite product of the displayed local integrands. Primitivity elsewhere follows by increasing the finite list. The cost of a prime $`p`$ dividing both entries of one vector is bounded after normalization by $`O_{D_0,W}(p^{-z})`$ by scaling. This proves (8) by the Chinese remainder theorem.

For the cone let $`r_0=\|(a',b')\|`$ and scale $`u'`$ by $`h r_0^2`$. The $`u'`$-sum in any fixed residue class becomes the real integral with spacing equal to that modulus divided by $`h r_0^2`$. The Riemann approximation is uniform as $`h r_0^2\to\infty`$ over directions and $`2\le z\le5/2`$, by continuity on compact sets and a bound $`O_{D_0,W}((1+|u'|/(h r_0^2))^{-2})`$ on the rescaled integrand. The remaining powers are $`h^{1-z}r_0^{2-2z}`$. Thus the radial residues in the positive $`h`$ sum and the two-vector sum give respectively $`1`$ and $`1/2`$, apart from the ordinary residue-class densities. Division by two for signs gives the factor $`1/4`$. Bounded $`h r_0^2`$ has no effect after normalization. Truncating primitivity of $`(a',b')`$ costs $`O_{D_0,W}(p^{2-2z})`$ per discarded prime by scaling. For $`p\mid h,u'`$, the $`u'`$-sum costs at most $`O_{D_0,W}(h r_0^2/p)`$ in the rescaled weight since $`h r_0^2\ge p`$, and summing over the multiples $`h`$ gives the same $`O_{D_0,W}(p^{-z})`$ bound as before. This proves (8) for the cone.

Here is the change from (8) to (7). For the determinant the real rank-one parametrization $`r_0 a'\otimes b'`$, $`a',b'\in S^1`$, has two sheets, orthogonal derivative lengths $`1,r_0,r_0`$ and gradient norm $`r_0`$. For the cone, on $`X>0`$ set $`X=a'^2,W=b'^2,Y=a'b'`$. The quotient $`dX\,dY/|X|`$ pulls back to $`2\,da'\,db'`$, and the two sheets cancel the factor of two. Include $`X<0`$ by symmetry, pass to radial variable $`a'^2+b'^2`$ and scale $`U`$ by this variable. The factor $`1/2`$ from this radial change cancels the two signs of $`X`$. The sets left out of these charts have measure zero. Changing variables by $`D_0`$ consequently gives
```math
I_F(W)=\frac{|\det D_0|}{|c|}
                 \begin{cases}I_0/2&\text{determinant},\\
                                I_0&\text{cone}.\end{cases}
```
The power $`\|D_0t\|^{-2}`$ in $`J`$ is from the radial change in $`r_0\,dr_0`$.

At a finite prime, the parametrization of primitive $`F_0=0`$ pulls back Leray integration to integration over two primitive pairs divided by $`1-p^{-1}`$. For the determinant take a unit entry in the first pair, say $`a'_1`$. Then the top row $`a'_1 b'`$ and the ratio $`a'_2/a'_1`$ give Leray coordinates when the top row is primitive, by solving with a unit pivot. The free $`a'_1`$ has unit volume $`1-p^{-1}`$. Use the second row if the first is not primitive. For the cone take $`a'`$ a unit, so the coordinates $`X=h a'^2,Y=h a'b',U=u'`$ have Leray form $`dX\,dY\,dU/|X|_p`$. In the variables $`h,b',u'`$ its Jacobian factor is $`|h a'^3|_p/|h a'^2|_p=1`$. Again the free unit has volume $`1-p^{-1}`$. This chart is the part $`|X|_p\ge |W|_p`$ away from the axis, and the remaining part uses $`b'`$ a unit. These arguments work also at 2.

For a primitive input $`t`$ with $`\|D_0t\|_p=p^{-j}`$, the map to primitive output is $`t\mapsto p^{-j}D_0t`$. The partition by $`j`$ gives a bijection onto the primitive output, with inverse by the same normalization using $`D_0^{-1}`$. Scaling Leray measure has degree two. Thus
```math
(1-p^{-1})\sigma_p(F)=|\det D_0/c|_p\,\beta_p.
```
The product formula and the real factors now prove (7) and its cone variant. By (5) the finite product there is always $`\zeta(2)^{-2}`$.

## 6. Summing the fibers and continuing the coefficient

The estimates above justify the double-pole limit of the entire series for $`\Re s`$ sufficiently large. To see uniform domination, §4 gives $`O(T^{O(1)}Y^2)`$ points on a nonsplit member. On a split member the primitive parametrization gives $`O(T^{O(1)}Y^2\log(2Y))`$, since both $`b(t)`$ and $`\|D_0^{-1}\|`$ have polynomial bounds and the product of the two lengths is $`\ll T^{O(1)}Y`$. Sum over the first length by dyadic shells. The finitely many cones satisfy the same order by §5, or directly by summing $`h(a'^2+b'^2)\ll Y,\ |u'|\ll Y`$. The number of directions $`T\le V`$ is $`O(V^2)`$. Partial summation and the weight $`T^{-\Re s}`$ give a summable majorant after multiplication by $`(z-2)^2`$, uniformly for $`2<z\le5/2`$ and $`s`$ in compact subsets of a sufficiently far right half-plane.

Write $`\theta=(-b,a)/T`$, $`Q=(Q_1,Q_2)`$, and $`I(\theta,s)=I_{\theta\cdot Q}(W_s)`$. Since $`F=T\theta\cdot Q`$, we have proved
```math
B(s)=\frac{1}{2\zeta(2)^2}
     \left(\sum_{\rm smooth\ split}T^{-1-s}I(\theta,s)
              +\frac12\sum_{\rm singular}T^{-1-s}I(\theta,s)\right). \tag{9}
```

The angular integrals are holomorphic on $`\Re s>-1`$, uniformly bounded on compact subsets for all unit $`\theta`$. More precisely
```math
I(\theta,-1+u)=4\Omega_E/u+O_E(1)
                           \qquad(0<u\le1),                        \tag{10}
```
uniformly in the direction. Near the common zero set the map $`Q:S^3\to\mathbb R^2`$ is a submersion by smoothness and homogeneity. Its pushforward of surface measure has smooth density $`J_*(v)`$ in a small disk around zero. At the origin $`J_*(0)=2\Omega_E`$. Indeed integrate the joint Leray measure in an annulus in $`\mathbb R^4`$. Radial integration gives $`dr_0/r_0`$ times $`J_*(0)`$. In the chart with first coordinate nonzero, scale $`(1,x,y,w)`$ by a nonzero real scalar. Lebesgue measure contributes the absolute cube of the scalar, and the two equations contribute its inverse fourth power. Each sign gives the same logarithmic annulus factor times the integral of the minimal differential by elimination of $`w`$. The missing projective point has measure zero. Now integrate $`J_*`$ along the diameter perpendicular to $`\theta`$ with weight $`|v|^{-1+u}`$. Both sides of the diameter contribute, giving (10) from the value at zero and a bounded error from the smooth remainder.

Away from the common zero set the unweighted angular masses are uniformly bounded. Indeed all unit pencil forms have at least three eigenvalues bounded away from zero in absolute value by compactness and rank at least three. Diagonalize orthogonally in a fixed-radius ball containing the annulus $`1\le\|v\|\le2`$. For each of these three eigenvalues $`\lambda`$, the pushforward under $`x\mapsto\lambda x^2`$ on a bounded interval has uniformly bounded $`L^{3/2}`$ norm. Their triple convolution is bounded by Young's inequality, and the fourth coordinate costs a bounded factor. Hence the volume of $`|\theta\cdot Q|<\eta`$ in the annulus is $`O(\eta)`$. Applying coarea on compact smooth portions of the zero set and then exhausting the smooth locus bounds its Leray mass, even for a singular direction. This proves the claimed uniformity and also justifies holomorphy by local domination.

Finally, the smooth split directions correspond to $`P\in E(\mathbb Q)\setminus E[2]`$ up to sign, with $`\log T=H(P)+O_E(1)`$. The ordinary Gaussian sum for a lattice of covolume $`\sqrt{R_E}`$, with torsion multiplicity $`d`$, gives
```math
\sum_{\rm smooth\ split} T^{-u}
                      \sim \frac{d}{2\sqrt{R_E}}(\pi/u)^{r/2}
                         \qquad(u\downarrow0).
```
It also gives normal convergence of (9) for $`\Re s>-1`$. Equations (9)–(10) prove the second result in (2).

## 7. What comparison is still needed

Normalize the two limits of (2) by multiplying the first by $`-\zeta(2)/\pi^2`$ and the second by $`\zeta(2)^2/\pi^{r/2}`$, and call the results $`A_*,B_*`$. Under rank equality and finiteness of $`\mathrm{Ш}(E)`$, the missing equality is
```math
B_*^2=\Omega_E^3\,\#\mathrm{Ш}(E)\,A_* .
```
This is equivalent to the strong leading-coefficient formula in the stated height convention. The ambient mean uses local divisibility densities. The double pole uses the actual rational directions of the split quadrics. In the original $`(z,s)`$ variables their continued coefficient limits are taken at $`(0,2)`$ and $`(2,-1)`$, respectively. Neither exchanging the first limits in (1) nor comparing Laurent coefficients at a single point identifies them. The calculations supply no independent equality between the two normalized constants.
