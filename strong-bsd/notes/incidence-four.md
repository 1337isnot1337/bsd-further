# Four scalar functions for the incidence weight at every good odd prime

Use a smooth bidegree $`(2,2)`$ model $`F(v,w)`$ with finite projections modulo the odd prime $`p`$. Write
```math
\lambda=p^{-1},\quad \gamma=(1+\lambda)^{-1},\quad
 n_p=\#\{F=0\}(\mathbb F_p),\quad
 \omega=\frac{\lambda n_p}{(1+\lambda)^2},\quad
 \kappa=\omega-2\gamma,\quad d=v_p(F(v,w)).
```
The representatives of both projective directions are primitive. Put $`q=ABC^2`$.

**Result.** The pencil-normalized weight of [`incidence-recursion.md`](incidence-recursion.md) is a linear combination of four explicit angular functions. Its scalar coefficients depend on the model only through $`p,n_p`$. They satisfy four-dimensional reflection equations even at primes where either projection has rational ramification. The angular functions themselves depend on the model.

After the pencil normalization there are no polar divisors depending on $`q`$ alone for $`0<|q|<1`$. On the spectral torus of [`incidence-energy.md`](incidence-energy.md) the normalized weight is holomorphic throughout $`|t|<1,\ q=t^2`$, with values in angular and spectral $`L^2`$. In particular the scalar $`c_p(q)`$ relating this weight to the zero-mean tie normalization is holomorphic in $`|q|<1`$. Its possible zeros and the behavior at $`|q|=1`$ are separate questions.

The argument uses the regular formal solution, the quadratic seed and the normalized residues (17)–(19) of the recurrence note. The analytic continuation uses the affine symmetrizer and the method of removing scalar poles from [`incidence-symmetrizer.md`](incidence-symmetrizer.md) and [`incidence-toric.md`](incidence-toric.md). The finite angular arrays of those notes used the absence of rational ramification. Here one coordinate of the new vector records infinitely many unequal depth pairs at once.

## 1. Angular functions

Put $`K_n={\bf1}_{d\ge n}`$, $`K_0=1`$. Set
```math
L_C=\sum_{n\ge0}C^nK_n,\qquad
 W_C=\frac{1-\lambda C}{\lambda C}(L_C-1).
```
On $`d<\infty`$ these sums terminate. Use $`G_Q`$ from (7)–(8) of the recurrence note for the primitive binary quadratic $`Q=F(v,\cdot)`$ in $`w`$, and put
```math
\begin{split}
 U_v(B,C)=\frac{\gamma}{\lambda BC}\big[
 &(1-\lambda B)(1-\lambda BC)(1-\lambda BC^2)G_Q(B,C;w)\\
 &-(1-\lambda B)L_C-\lambda B(1+C)\big].                          \tag{1}
 \end{split}
```
Define $`U_w(A,C)`$ by swapping the two variables and using the other quadratic. These are regular formal series. The bracket vanishes at $`B=0`$ by the root indicator formula, and at $`C=0`$ since $`G_Q(B,0)=1/(1-\lambda B)`$.

On $`d<\infty`$, let the third reflection act by
```math
Df=C^d f(AC^2,BC^2,1/C).
```
One has
```math
D1=1+\frac{\lambda(C-1)}{1-\lambda C}W_C,\qquad
 DW_C=\frac{C-\lambda}{1-\lambda C}W_C,\qquad
 DU_v=U_v,\qquad DU_w=U_w.                                        \tag{2}
```
For (1), the first term uses the quadratic seed reversal and the interchange of $`B,BC^2`$. The last two terms together are fixed since $`DL_C=L_C`$ and $`(C-1)L_C=C^{d+1}-1`$.

Let $`P_{rs}=\Delta_r^v\Delta_s^w`$ be the exact angular projections of the recurrence, with probability in each coordinate. Write
```math
J_{rs}=p^n P_{rs} K_n,\qquad n\ge\max(1,r,s).
```
This is independent of $`n`$. Refine the two cells to the same depth $`\max(1,r,s)`$ and use smooth lifting there. In particular $`J_{00}=\omega`$, and $`J_{10}=\gamma R_1(v)-\omega`$, where $`R_n(v)`$ counts projective roots of $`F(v,\cdot)`$ modulo $`p^n`$. More generally
```math
J_{r0}=\gamma(R_r(v)-R_{r-1}(v))\qquad (r\ge2).
```
If $`n<\max(r,s)`$, $`P_{rs}K_n=0`$ by local constancy.

Define $`m_0(B)=(1-\lambda/B)/(1-\lambda B)`$ and $`m_s(B)=B^{-s}`$ for $`s\ge1`$. For $`r>s`$ put
```math
\begin{split}
 d_{rs}(B)&=\frac{1-B^r m_s(B)}{1-Bm_0(B)}\\
 &=\begin{cases}
 \gamma\big(1+(1-\lambda)\sum_{j=1}^{r-2}B^j+B^{r-1}\big)
                                    &s=0,\ r\ge2,\\
 1                                  &s=0,\ r=1,\\
 \gamma(1-\lambda B)\sum_{j=0}^{r-s-1}B^j &s>0.
 \end{cases}                                                       \tag{3}
 \end{split}
```
The projections are
```math
\begin{array}{c|cc}
    &P_{00}&P_{rs},\ \max(r,s)>0\\ \hline
 W_C&\omega&(\lambda C)^{\max(r,s)-1}J_{rs}\\
 U_v&\kappa&{\bf1}_{r>s}(\lambda C)^{r-1}d_{rs}(B)J_{rs}\\
 U_w&\kappa&{\bf1}_{s>r}(\lambda C)^{s-1}d_{sr}(A)J_{rs}.
 \end{array}                                                       \tag{4}
```
The last two entries are understood as zero outside the indicated range.

To verify (4), put $`x=\lambda C,\ m=\max(r,s)`$. The geometric sum gives the row of $`W_C`$ at once. For $`s>0`$, (8) of the recurrence gives
```math
P_{rs}\big[(1-\lambda BC^2)G_Q\big]
       =J_{rs}\sum_{n\ge m}x^n(1+B+\cdots+B^{n-s}).
```
Multiply the sum by $`1-Bx`$ and subtract $`\sum_{n\ge m}x^n`$. The result is $`x^m(B+\cdots+B^{m-s})`$, zero when $`m=s`$. Substituting in (1) yields the indicated positive depths.

For $`s=0,\ r\ge1`$, the corresponding projection of
$`(1-\lambda B)(1-\lambda BC^2)G_Q`$ is
```math
J_{r0}\sum_{n\ge r}x^n D_n(B),\qquad
   D_n(B)=1+(1-\lambda)\sum_{j=1}^{n-1}B^j+B^n .
```
Now $`D_n-BD_{n-1}=1-\lambda B`$ for $`n\ge2`$. Only the first term survives in the bracket, giving $`\gamma(D_r-1+\lambda B)/B=d_{r0}(B)`$. For $`r=s=0`$ the seed expression instead starts with $`1+\omega\sum_{n\ge1}x^n D_n`$. In the bracket of (1) the constant vanishes and the remaining value is $`Bx((1+\lambda)\omega-2)`$. This gives $`\kappa`$. These calculations require no assumption on the depth at which a quadratic fiber first splits.

## 2. The four-dimensional equations

For $`y=(f,a,b,c)^{\mathsf T}`$ write
```math
\mathcal H(y)= f + c(W_C-\omega)
             +(a-c)(U_v-\kappa)+(b-c)(U_w-\kappa).                 \tag{5}
```
In particular $`P_{00}\mathcal H=f`$. At depths $`r>s`$ the coefficient of $`J_{rs}`$ is
```math
(\lambda C)^{r-1}\big(c+(a-c)d_{rs}(B)\big).          \tag{6}
```
At $`s>r`$ interchange $`A,B`$ and $`a,b`$. On the positive diagonal the coefficient is $`(\lambda C)^{r-1}c`$.

Use the parameter substitutions
```math
X:(1/A,B,AC),\qquad Y:(A,1/B,BC),\qquad
 D:(AC^2,BC^2,1/C).
```
A sufficient system for $`\mathcal H(y)`$ to obey all three angular equations is $`y(Z)=M_i(Z_i)y(iZ)`$, where $`Z=(A,B,C)`$, $`Z_X=A,\ Z_Y=B,\ Z_D=C`$, and
```math
\begin{aligned}
 M_X(A)&=\operatorname{diag}(m_0(A),A^{-1},m_0(A),A^{-1}),\\
 M_Y(B)&=\operatorname{diag}(m_0(B),m_0(B),B^{-1},B^{-1}),\\
 M_D(C)&=I+\frac{C-1}{1-\lambda C}\,u v^{\mathsf T},\\
 u&=(\omega,1,1,1)^{\mathsf T},\\
 v&=(\lambda,-\lambda\kappa,-\lambda\kappa,
                       1+\lambda+\lambda(2\kappa-\omega))^{\mathsf T}.
                                                                    \tag{7}
 \end{aligned}
```
For $`D`$, insert (2) into (5). Both $`a-c,b-c`$ and the constant
$`f-\omega c-\kappa(a+b-2c)`$ in the uncentered basis are preserved. The change in $`c`$ is the last coordinate of the rank-one term in (7).

For $`r>s`$ the $`X`$ rule follows directly from (6). The $`Y`$ rule follows from
```math
\begin{aligned}
 m_0(B)d_{rs}(B)&=m_s(B) B^{r-1}d_{rs}(1/B),\\
 B^{-1}(1-d_{rs}(B))&=m_s(B)B^{r-1}(1-d_{rs}(1/B)),
 \end{aligned}
```
which are immediate substitutions in (3). The other ordering is symmetric. Together with the two diagonal cases, this proves that the required angular multipliers are $`m_r(A),m_s(B)`$ in pullback form. The calculation verifies the identities without requiring any $`J_{rs}`$ to be nonzero.

## 3. Existence and the analytic denominator

Let $`P=u v^{\mathsf T}/(1+\lambda)`$, $`E_X=\operatorname{diag}(1,0,1,0)`$, $`E_Y=\operatorname{diag}(1,1,0,0)`$. Then $`P^2=P`$ and for $`E=E_X,E_Y`$
```math
PEP=\frac{2\lambda}{(1+\lambda)^2}P=\nu P.
```
With $`\rho(x)=(1+\lambda)(x-1)/(1-\lambda x)`$, the matrices in (7) are $`A^{-1}(I+\rho(A)E_X)`$, $`B^{-1}(I+\rho(B)E_Y)`$, $`I+\rho(C)P`$. The corresponding pullbacks are involutions and the two ends commute. For the four-letter braid set
```math
(i,j,k,l)=(\rho(A),\rho(AC),\rho(AC^2),\rho(C)).
```
After removing the common scalar, subtract the reversed product from
$`(I+iE_X)(I+jP)(I+kE_X)(I+lP)`$. The coefficient of $`E_XP-PE_X`$ is
```math
ij+il+kl-jk+ijl+ikl+\nu ijkl=0
```
by substitution, and all other terms cancel. The other braid is identical.

Consequently the sharp symmetrizer of §§2–3 of the symmetrizer note applies to (7). Here are the details needed for this application. For a simple reflection put
```math
T_i y(Z)=-Z_i M_i(Z_i)y(iZ),\qquad e=(1,0,0,0)^{\mathsf T}.
```
For the affine group $`W`$ of the three reflections take the weighted product $`T_g`$ along any reduced word for $`g`$. With $`m_\beta`$ the positive root monomials, set
```math
y^{\rm reg}(Z)=
       \frac{\sum_{g\in W}T_g e}
            {(1+\lambda)^2\prod_{\beta>0}(1-m_\beta)}.              \tag{8}
```
In a reduced word each successive argument of a matrix is a distinct positive root. They are the following eight strings, with $`x^2=B,\ y_0=Cx,\ A=q/y_0^2`$,
```math
q^n m,\qquad n\ge0,\quad m\in
  \left\{x^2,y_0^2,\frac q{x^2},\frac q{y_0^2},
       \frac{y_0}{x},xy_0,\frac{qx}{y_0},\frac q{xy_0}\right\}.
                                                                    \tag{9}
```
These are $`q^n`$ times $`B,BC^2,AC^2,A,C,BC,ABC,AC`$. For example the three reflections on these coordinates send $`y_0`$ to $`q/y_0`$, $`x`$ to $`1/x`$, and exchange $`x,y_0`$. The wall orbits and shortest-gallery description in the symmetrizer and toric notes give (9).

All three weighted matrices are regular at zero, and the one for $`D`$ vanishes there. At least $`(l-2)/3`$ of the letters of a reduced word of length $`l`$ are $`D`$, since the two end reflections commute. Their distinct monomials in (9) alone give convergence faster than geometric in $`l`$ on compact subsets of $`|q|<1`$, after clearing the finitely many possible matrix poles there. On compact subsets one may use $`|q|\le r<1`$ with $`r>0`$ and bound each monomial by $`K r^n`$. This also works at coordinate zero. At the origin only $`1,X,Y,XY`$ contribute, giving $`(1+\lambda)^2 e`$. Reindexing and the change of the root product under simple reflection prove the three equations.

The factors $`1-m_\beta`$ are removable by antisymmetry. At a simple wall the matrix is the identity, and the weighted numerator changes sign. Transport to every real wall uses invertible matrices at its generic points. The distinct wall factors can be removed in holomorphic germs after clearing the individual matrix poles. As in §3 of the symmetrizer note, each root is a primitive integral transform of a coordinate. Thus
```math
\mathcal D\, y^{\rm reg}\text{ is holomorphic on }|q|<1,
      \qquad \mathcal D=\prod_{\beta>0}(1-\lambda m_\beta).         \tag{10}
```
Here (10) is in the $`A,B,C`$ variables. In particular the construction is regular near their origin.

The weight (5) obtained from (8) is a regular formal solution. To check the end identities at fixed $`C`$-degree, the only root monomials without $`C`$ are $`A,B`$. The simple poles at $`A=p`$ are projected onto the $`E_X`$ rows by (7), and those at $`B=p`$ onto the $`E_Y`$ rows. On angular projection the possible poles only affect the corresponding depth-zero parts by the intertwining calculation in §2. Clearing their radial factors and using the end inversions gives the polynomial reversals in the recurrence note. For $`D`$, fix a direction pair with $`d<\infty`$. The two seeds in (1) have polynomial $`C`$-coefficients at each fixed radial degree by quadratic reversal. At fixed $`A,B`$ degrees the only possible remaining finite pole in $`C`$ is $`C=p`$, from (10). It cancels by (2) and (7), since the reflected value at $`C=1/p`$ is regular near $`A=B=0`$. Comparing Laurent coefficients gives the required reversal of degree $`2i+2j+d`$ in the coefficient of $`A^i B^j`$. This checks the formal identities, including those with out-of-range indices. The constant coefficient of the weight is one.

By the uniqueness of the regular formal solution up to a scalar in $`q`$ from the recurrence note, (5) therefore represents the pencil-normalized weight after a common scalar change to the four entries. Write the resulting vector as $`y^*`$. This assertion first concerns germs. The scalar converges near zero, for instance by taking the double mean of both solutions at $`A=B=C=s`$ and dividing two convergent series with constant term one. Their quotient is a series in $`s^4`$.

## 4. Fixing the scalar and removing possible extra poles

At $`B=\lambda`$, (3) gives $`d_{r0}(\lambda)=1`$. In this paragraph use $`x_0=\sqrt\lambda C,\ z=\lambda C,\ q=A x_0^2`$ and
```math
\ell=(1-\lambda^2)(1-z)(1-z^2)L(x_0,q),\qquad
 C_0(x_0)=\frac{1-\lambda x_0^2}{1-x_0^2},
 \qquad \mu=\frac{n_p}{p+1},
```
with $`L`$ from (12) of the recurrence note. Using $`J_{r0}`$ in §1 gives for the second angular mean
```math
f+a\sum_{r\ge1}z^{r-1}J_{r0}
      = f+\frac{\gamma a}{z}(\Phi_z-\mathbb E\Phi_z),\qquad
     \Phi_z=(1-z)\sum_{r\ge0}R_r(v)z^r,\quad R_0=1 .
```
Indeed $`\mathbb E\Phi_z=1+(\mu-1)z`$ by smooth lifting. For $`y^*`$, the prescribed marginal (17) now gives both end entries
```math
\begin{split}
 f(A,\lambda,C)
   &=\frac{[1+(\mu-1)z]h^*(x_0)
          +C_0(x_0)(h^*(1/x_0)-h^*(x_0))}{\ell},\\
 a(A,\lambda,C)&=\frac{z h^*(x_0)}{\gamma\ell}.                  \tag{11}
 \end{split}
```
Here $`h^*(x)=D(\sqrt p)g(x)/D(x)`$ in the notation of [`q-hahn.md`](q-hahn.md). The nonconstant part identifies $`a`$ because the $`J_{r0}`$ cannot all vanish. Otherwise $`R_1`$ would be a constant integer strictly between zero and two by the Hasse bound. This would give a double root in every residue direction. At any such direction one can lift the discriminant to valuation one by its simple zero, so $`R_2`$ would differ from $`R_1`$. This argument includes $`p=3`$. The opposite face gives $`f,b`$.

The first entry in (11) and the corresponding entry of (8) give a meromorphic quotient on $`0<|q|<1,\ C\ne0`$, with $`A=q/(\lambda C^2)`$. Near the initial interior domain it is independent of $`C`$, by the scalar formal identity continued to $`B=\lambda`$. This continuation is justified by (10) and the radial geometric tail of each coefficient for the original germ. By uniqueness the quotient depends only on $`q`$ everywhere. Thus $`y^*`$ is meromorphic, with the only possible new poles on divisors $`q=q_0`$. The explicit series for $`g`$ and products in (11) introduce no such poles.

The simple-wall residues are completely specified.

* At $`B=p`$, $`(1-\lambda B)y^*`$ is $`1-\lambda^2`$ times the $`E_Y`$ projection of (11) evaluated at the reflected arguments. At $`A=p`$ use its transpose.
* At $`C=p`$, the residue lies along $`u`$ by (7). Using $`P_{00}\mathcal H=f`$ and the weak incidence residue (18) of the recurrence note gives
```math
\left.(1-\lambda C)y^*\right|_{C=p}
       =u\,W(A/\lambda,B/\lambda),                               \tag{12}
```
where $`W(\alpha,\beta)`$ is the scalar multiplying $`d\omega`$ in that formula. In fact the angular probability gives the first entry $`\omega W`$. Here $`\omega>0`$. The comparison holds first for small $`A,B`$ after clearing the simple factor, and then by meromorphic continuation. The product for $`W`$ has no pole divisor in $`q`$ alone.

To finish the pole argument, suppose $`q=q_0`$ is a pole with $`0<|q_0|<1`$. Take the leading Laurent coefficient at generic $`x,y_0`$ in (9), denoting the resulting vector by $`b_0(x,y_0)`$. At fixed $`q_0`$ it has at most the poles in (10). It satisfies all three homogeneous equations, and the simple-wall residues just computed vanish for it. Every other candidate pole is transported from a simple wall along a shortest gallery. The preceding roots are distinct and have no common polar component with the given one on this fixed slice. In the two parallel cases a coincidence would require $`q_0^j=1`$ for $`j\ne0`$, or $`q_0^j=p^2`$ for $`j>0`$. Different directions meet only in isolated points. This proves vanishing of all the transported residues, including both signs of each square wall. Local divisibility removes the intersections as well.

Thus $`b_0`$ is holomorphic on the two punctured planes. For fixed $`x`$, the four successive reflections $`D,Y,D,X`$ give
```math
b_0(x,y_0)=
 M_D(y_0/x)M_Y(y_0^2)M_D(xy_0)M_X(q_0 y_0^2)
                               b_0(x,q_0 y_0).                   \tag{13}
```
As $`|y_0|\to\infty`$ the end matrices each cost $`O(|y_0|^{-2})`$ and the other two remain bounded. Iteration to a compact annulus proves decay faster than every power. The $`X`$ equation at $`q_0/y_0^2`$ gives the same at zero. The holomorphic vector must vanish by removability and Liouville's theorem, a contradiction. This proves
```math
\mathcal D y^*\ \text{holomorphic on }
             x,y_0\ne0,\quad 0<|q|<1.                           \tag{14}
```
At intersections with a putative scalar pole, this last assertion follows by divisibility of the cleared holomorphic numerator by the appropriate power of $`q-q_0`$.

## 5. Analytic consequences and scope

Every fixed-depth projection of the weight has at most the poles in (10), by (4)–(5). For a full angular $`L^2`$ statement note that
```math
\|J_{rs}\|_2\le\sqrt{\omega}\,p^{m/2},\qquad
                       m=\max(1,r,s),
```
by the mass of $`K_m`$. The polynomials in (3) have size
$`O((1+r)\max(1,|B|^r))`$, and the transpose uses $`A`$. Thus after multiplication by $`\mathcal D`$ the angular expansion converges normally in $`L^2`$ wherever
```math
|C|,\ |AC|,\ |BC|<\sqrt p,\qquad 0<|q|<1.
```
On $`A=z^2,\ B=w^2,\ C=t/(zw),\ |z|=|w|=1`$, all monomials in (9) have absolute value at most one. Here the denominator is nonzero and the convergence is uniform on compact subdisks in $`t`$ away from zero. Near zero the continued solution agrees with the original spectral germ, by the radial geometric tails and the identity theorem. This proves the asserted holomorphy. The normalized vector is nonzero as an angular and spectral $`L^2`$ vector at each such $`t`$. If its double angular mean were identically zero on that torus, the first scalar entry would vanish as a meromorphic function at fixed $`q`$, contradicting (12) at generic arguments.

In particular
```math
c_p(t^2)=
        \int_{|z|=|w|=1} f(z^2,w^2,t/(zw))\,
                  \frac{dz}{2\pi iz}\frac{dw}{2\pi iw}             \tag{15}
```
for the first entry of $`y^*`$. Near zero the integral selects the tie coefficients, and the zero-mean tie normalization has integral one. Evenness and the identity on the whole disk follow by continuation. The integral can vanish even if the integrand is nonzero as a function, so this argument alone does not prove a zero-free assertion for (15).

For computation, the residue expansion (8) of the toric note now applies to the four entries of $`y^*`$ at all these primes. At generic $`x,q`$ the simple residues come from (11) and (12) by transport. On circles avoiding the finitely many classes of pole radii modulo powers of $`|q|`$, (13) gives the Gaussian decay used to close the contours. The $`X`$ equation handles the inner circles. This procedure reconstructs the normalized weight without computing a scalar quotient at a possible common zero of two series.

The result concerns the local angular weight. It does not continue an infinite adelic sum to $`q=1`$ or equate a global residue to a torsor count.

The companion calculation is in [`incidence-four-check.py`](../checks/incidence-four-check.py).
