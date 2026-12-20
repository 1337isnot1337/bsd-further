# A triangular recurrence for the local incidence weight

> The [local check](incidence-audit.md) covers only its first three sections. It gives no global comparison of residues.

Take an odd good prime $`p`$ and an integral bidegree $`(2,2)`$ model
$`F(v,w)`$ smooth modulo $`p`$ with finite projections there. Use
primitive projective representatives. Put
```math
\lambda=1/p,\qquad A=p^{1-2a},\quad B=p^{1-2b},\quad C=p^{1-s},
 \qquad q=ABC^2,\qquad d=v_p(F(v,w)).
```
The three equations of [`incidence-braid.md`](incidence-braid.md) take the form
```math
\begin{split}
 H(A^{-1},B,AC)&=T_a^v H(A,B,C),\\
 H(A,B^{-1},BC)&=T_b^w H(A,B,C),\\
 H(AC^2,BC^2,C^{-1})&=C^{-d} H(A,B,C).                  \tag{1}
\end{split}
```
There is a regular formal solution with constant term one, unique up to an invertible scalar in $`q`$ with constant term one. The proof reduces to consistency in one coordinate at a time and uses an explicit count of lattices in a quadratic algebra. It includes ramified disks and fibers with a double root.

## 1. Regular formal equations

Use coefficients $`H_{ijk}(v,w)`$ in $`A^iB^jC^k`$ for nonnegative indices and zero coefficients otherwise. In either variable let $`E_r`$ denote averaging on the projective residue class modulo $`p^r`$, $`E_0`$ averaging over the whole line and $`E_r=0`$ for $`r<0`$. Put $`\Delta_r=E_r-E_{r-1}`$. The Fourier multipliers at depths zero and $`r>0`$ are $`(1-\lambda A)/(1-\lambda/A)`$ and $`A^r`$ in the first variable, with $`B`$ in the second.

We use the following meaning of regularity. Impose the coefficient equations for all integral indices, clearing the constant Fourier denominator before comparison. Thus
```math
\begin{split}
 \Delta_r^v H_{ijk}&=\Delta_r^v H_{k-r-i,j,k}\quad (r>0),\\
 E_0^v(H_{ijk}-\lambda H_{i-1,j,k})
    &=E_0^v(H_{k-i,j,k}-\lambda H_{k-i-1,j,k}).             \tag{2}
\end{split}
```
There are the transposed equations in $`j,w`$. Finally impose
```math
H_{ijk}=H_{ij,2i+2j+d-k}\quad (d<\infty).      \tag{3}
```
These are identities for locally constant coefficients. For example (2) is obtained by comparing at fixed $`j,k`$ the depth-$`r`$ series with its reverse times $`A^{k-r}`$. At depth zero reverse the series multiplied by $`1-\lambda A`$ and use $`A^k`$. The definition avoids a substitution of negative powers into an unbounded formal expansion.

By (2) the positive depths in $`v`$ stop at $`k-i`$. For $`i>k`$ only the constant remains and $`H_{ijk}=\lambda H_{i-1,j,k}`$. Similarly for $`w`$. Thus at level $`k`$ we need only $`0\le i,j\le k`$ on a grid of $`N_k^2`$ pairs, where $`N_0=1,\ N_k=(p+1)p^{k-1}`$ for $`k>0`$. All tails are prescribed. In particular $`H_{ij0}=\lambda^{i+j} H_{000}`$ with $`H_{000}`$ constant.

## 2. The recursion

Visit $`k=0,1,\ldots`$ and then $`(i,j)`$ in increasing lexicographic order in its square. Put $`R=k-2i,\ S=k-2j`$, and set
```math
X=\sum_{\substack{r\ge1\\ R<r\le k-i}}\Delta_r^v H_{k-r-i,j,k}
 +{\bf1}_{R<0}E_0^v
   \big(\lambda H_{i-1,j,k}+H_{k-i,j,k}-\lambda H_{k-i-1,j,k}\big).
```
Let $`Y`$ be the corresponding expression interchanging $`(i,v,R)`$ and $`(j,w,S)`$. All inputs have already been visited. Equations (2) prescribe
```math
(1-E_R^v)H_{ijk}=X,\qquad (1-E_S^w)H_{ijk}=Y.      \tag{4}
```
The tie $`r=R`$ gives an identity. The other half of (2) is supplied at a later step, or by a zero or geometric tail.

The overlap $`(1-E_S^w)X=(1-E_R^v)Y`$ is automatic if previous steps obey (4). Indeed the two formulas are sums of operators on smaller indices in separate coordinates. Substitute (4) in the opposite coordinate for each input and commute the two sums. Hence a particular solution is
```math
H^*=X+E_R^v Y .
```
If either $`R`$ or $`S`$ is negative this is the only solution of (4). Otherwise the free remainder is constant on each product of depth $`R,S`$ cells.

To enforce the equations reaching back to earlier levels put
```math
U=\{d<R+S\},\qquad
       Z(v,w)=H_{ij,k+d-R-S}(v,w)-H^*(v,w)\qquad ((v,w)\in U).
                                                               \tag{5}
```
For a negative $`R`$ or $`S`$ require $`Z=0`$. In the other cases require $`Z`$ to be constant on the part of each cell in $`U`$ and add that constant to $`H^*`$ on the whole cell. These are finite tests. If $`d<k`$ it is read off from the grid. A grid pair with $`d\ge k>0`$ has lifts of every finite valuation $`d\ge k`$ by smoothness. Test each such $`d<R+S`$ using the same grid pair. In reaching an earlier level always use its geometric tails when needed. The tests suffice as every nontrivial equality (3) is imposed at its larger $`k`$, including when its smaller index is negative. If $`i>k`$ or $`j>k`$ then $`R+S<0`$, so no current test of (3) is lost by truncating the square.

## 3. Cells, tangencies and normalization

If $`R,S\ge0`$ and $`R+S>0`$, every cell has a nonempty part in $`U`$. Moreover any two points of that part can be connected there by moves in one coordinate at a time, each staying in its prescribed ball. For $`R=0<S`$, membership in $`U`$ is independent of the lift of $`w\bmod p^S`$. There are at most two excluded $`v`$-directions modulo $`p`$ already for $`d\ge1`$, by finiteness of the projection. This proves the claim in that case and likewise for $`S=0<R`$.

For $`R,S>0`$ we need only consider cells reducing to the curve. Suppose the $`v`$-derivative is a unit there, in projective affine charts. At fixed $`w`$, the portion excluded in the $`v`$-ball is empty or a single residue class modulo $`p^{R+S}`$, by simple root lifting. Its relative mass is at most $`p^{-S}`$. For any two $`w`$'s choose a common allowed $`v`$ since $`2p^{-S}<1`$. This gives a path of at most three moves. When the derivative in $`v`$ vanishes modulo $`p`$, the derivative in $`w`$ is a unit, and the transposed argument applies. In particular (5) for nonnegative $`R,S`$ reduces to checking constancy on the allowed part of each coordinate slice, even at a double root of one fiber.

Only $`R=S=0`$ leaves a scalar free. This occurs precisely at $`(i,j,k)=(m,m,2m)`$. Products by arbitrary scalar power series in $`q`$ preserve the equations since the monomial shift preserves (2) and (3). Consequently two regular solutions with $`H_{000}=1`$, if they exist, differ by multiplication by a unique series in $`1+q\mathbb C[[q]]`$. In fact at each tie choose the next scalar to cancel the constant difference, using the common leading coefficient one. Equivalently one may set the angular means of $`H_{mm,2m}`$ to zero for $`m>0`$.

## 4. Initial coefficients and checks

Put $`K_k={\bf1}_{d\ge k}`$. With $`H_{000}=1`$,
```math
H_{00k}=K_k,\qquad
 H_{101}=\lambda R_v(w),\qquad H_{011}=\lambda R_w(v),\qquad
 H_{111}=\lambda^2 \#\{F=0\}(\mathbb F_p),
```
where $`R_v(w)`$ counts the roots in the first projective line modulo $`p`$. For the first equality (3) gives zero when $`d<k`$, and the earlier $`K_{d-k}=1`$ when $`k\le d<2k`$. Smooth lifting and depth $`k`$ extend this to $`d\ge2k`$. The next three formulas follow by (2). Also
```math
H_{102}=\lambda+E_1^v K_2,\qquad H_{112}=\lambda K_1+c.
```
For the first formula (4) fixes the depth-one part. At $`d=0`$ the required value is $`\lambda`$. At $`d=1`$ a simple root gives $`E_1^v K_2=\lambda`$ and two roots modulo $`p`$, while a double root gives zero average and one root. This verifies (5). For the second formula (4) gives $`E_1^v E_1^w K_2`$ up to a constant. Smoothness gives the displayed value. The transposed formulas hold as well.

The coefficient of $`A^0B^0`$ has an exact weak residue at $`C=p`$. Write $`d\omega`$ for the local measure on the curve obtained from $`d\ell_vd\ell_w`$ by dividing by $`|dF|`$ in smooth unit charts. For a locally constant test $`\phi`$ and all sufficiently large $`k`$,
```math
\int \phi K_k\,d\ell_vd\ell_w=p^{-k}\int_{F=0}\phi\,d\omega .
```
Indeed on every residue disk meeting the curve, the coordinate with unit derivative can be replaced by $`F`$ with unit Jacobian. Thus multiplying $`\sum_{k\ge0} K_k C^k`$ by $`1-\lambda C`$ and taking $`C=p`$ against tests gives exactly the incidence measure.

As a finite check I evaluated (4)–(5) on the full grids modulo the auxiliary prime $`1000003`$ for
```math
F=(v_0w_0)^2+(v_0w_1)^2+(v_1w_0)^2+2(v_1w_1)^2 .
```
The two diagonal coefficient forms in each variable have simple disjoint zero sets for odd $`p`$. The model is smooth and includes rational ramification disks, for example at $`p=5`$. I used $`H^*+37k`$ at positive ties. All tests passed through the indicated last row. The last column counts comparisons in (5) there, counting each possible valuation lift separately.

| $`p`$ | last $`k`$ | $`N_k`$ | comparisons at $`k`$ |
|---:|---:|---:|---:|
| 3 | 5 | 324 | 1,529,604 |
| 5 | 4 | 750 | 5,527,000 |
| 7 | 3 | 392 | 914,536 |

The following argument proves the all-degree consistency independently of these checks.

## 5. A rank-two solution by counting lattices

Let $`Q`$ be any nonzero integral binary quadratic form. Write $`d_Q(v)=v_p(Q(v))`$ at a primitive representative. We construct a regular series $`G_Q(A,C)`$, with angular argument $`v`$, satisfying
```math
G_Q(A^{-1},AC)=T_a G_Q(A,C),\qquad
 G_Q(AC^2,C^{-1})=C^{-d_Q}G_Q(A,C),\qquad
 G_Q(0,0)=1.                                             \tag{6}
```
Use the same coefficient interpretation as (2)–(3), with $`j=0`$ and $`d_Q`$ finite for the second equation.

First suppose $`Q`$ primitive. Choose an integral endomorphism $`T`$ of
$`\Lambda=\mathbb Z_p^2`$ with $`[x,Tx]=Q(x)`$. For $`Q=a_0x_0^2+a_1x_0x_1+a_2x_1^2`$ one may take rows $`(0,-a_2),(a_0,a_1)`$. Define
```math
[A^i C^k]G_Q
 =\lambda^i\#\{L\subset\Lambda:[\Lambda:L]=p^k,\ T L\subset L,\
                                                   p^i v\in L\}.   \tag{7}
```
This includes the unique lattice at $`k=0`$.

For the second equation, choose $`e`$ with $`Q(e)`$ a unit. Such an $`e`$ exists by primitivity, evaluating at the two coordinate vectors and their sum. Then $`e,Te`$ give a basis and identify $`\Lambda`$ with the ring $`\mathcal R=\mathbb Z_p[T]`$ as a free module of rank one. The smallest stable lattice in (7) is $`h\mathcal R`$ with $`h=p^i v`$ in this notation. Its index is $`p^{2i+d_Q}`$ by the determinant of $`p^i v,p^i Tv`$. Thus for $`Q(v)\ne0`$ multiplication by $`h`$ is invertible over $`\mathbb Q_p`$. Write $`l`$ for the coefficient of $`T`$ in $`1,T`$ coordinates. The pairing $`l(xy)`$ on $`\mathcal R`$ has matrix with first row $`(0,1)`$ and determinant $`-1`$. Consequently
```math
(x,y)\longmapsto l(h^{-1}xy)\bmod\mathbb Z_p
```
is a perfect pairing on $`\mathcal R/h\mathcal R`$. The orthogonal complement of a submodule is again a submodule by associativity. Taking complements exchanges indices $`p^k`$ and $`p^{2i+d_Q-k}`$, proving the second equation. This argument includes repeated-root forms, since it only uses the invertibility of $`h`$ over $`\mathbb Q_p`$ at the direction being evaluated.

For the Fourier equation write $`L=p^{i-r} L_0`$ with $`L_0`$ primitive, meaning $`L_0\not\subset p\Lambda`$. Here $`0\le r\le i`$ since $`p^i v\in L`$. If $`[\Lambda:L_0]=p^t`$ with $`t>0`$, then
```math
L_0=\mathbb Z_p x+p^t\Lambda
```
for a unique projective direction $`x\bmod p^t`$. Stability is precisely $`Q(x)\equiv0\bmod p^t`$, by the determinant test. Containing $`p^r v`$ means that $`x\equiv v\bmod p^{t-r}`$ projectively when $`r<t`$. For $`r\ge t`$ this last condition is empty. Let $`N_{t,r}`$ count these roots, with $`N_{0,r}=1`$. Then
```math
(1-\lambda AC^2)G_Q
        =\sum_{t,r\ge0} C^t(\lambda A)^r N_{t,r}.             \tag{8}
```
The factor on the left is invariant under $`X`$. For $`t>0`$ put $`K_t^Q={\bf1}_{d_Q\ge t}`$. Counting the lifts of an allowed class gives
```math
\lambda^r N_{t,r}=
 \begin{cases}
 E_{t-r} K_t^Q,&0\le r<t,\\
 (1+\lambda)\lambda^{r-t} E_0 K_t^Q,&r\ge t.
 \end{cases}
```
Thus the depth-$`n>0`$ part of the coefficient of $`C^t`$ on the right of (8) is
$`\Delta_n K_t^Q\sum_{r=0}^{t-n} A^r`$, zero for $`n>t`$. The mean, multiplied by $`1-\lambda A`$, is
```math
\left(1+(1-\lambda)\sum_{r=1}^{t-1}A^r+A^t\right)E_0 K_t^Q .
```
At $`t=0`$ the multiplied mean is one. These are precisely the palindromic equations (2), proving (6).

For $`Q=p^m Q_0`$ with $`Q_0`$ primitive take
```math
G_Q=(1+C)^m(1+AC)^m G_{Q_0}.                     \tag{9}
```
The extra scalar is invariant under $`X`$ and its ratio under $`D`$ is $`C^{-m}`$, as required. Only the constant coefficient $`G_Q(0,0)=1`$ is prescribed at this stage. In particular the coefficients of $`A^0`$ in (9) need not be indicators for a nonprimitive form. The indicator formula in §4 uses smooth lifting in the full two-coordinate problem.

## 6. Prescribing a leading ball at any index

Fix a direction $`w`$, set $`Q(v)=F(v,w)`$, and fix $`j\ge0`$. For the coefficient of $`B^j`$ the two relevant equations in $`A,C`$ are the Fourier equation in (6) and
```math
G(AC^2,C^{-1})=C^{-2j-d_Q}G(A,C).                \tag{10}
```
Visit $`(k,i)`$ in lexicographic order with $`0\le i\le k`$, filling the tails at each finished $`k`$. At a step $`(k,i)`$, if earlier data vanish, (2) permits an arbitrary function of depth at most $`R=k-2i`$ for $`R\ge0`$, and only zero otherwise. By (10) this function must vanish on $`d_Q<M=2k-2i-2j`$. Hence the permissible functions are spanned by indicators of depth-$`R`$ balls entirely contained in $`d_Q\ge M`$. We show that each such indicator extends to a regular solution of the two equations starting at this index.

Choose integral unimodular coordinates so that the ball is centered at the first coordinate vector. Put $`g=\operatorname{diag}(1,p^R)`$ in those coordinates and $`Q'(x)=p^{-M}Q(gx)`$. For $`R=0`$ use $`g=1`$. This form is integral, since $`Q(1,p^R t)`$ is divisible by $`p^M`$ for every $`t\in\mathbb Z_p`$, and evaluation at $`0,1,-1`$ recovers its three coefficients for odd $`p`$. Negative $`M`$ is harmless. Set $`\delta=\log_p\|g^{-1}v\|`$ on primitive representatives, so $`0\le\delta\le R`$, and use the angular argument $`[g^{-1}v]`$. The required series is
```math
A^i C^k \|g^{-1}v\|^{-2a} G_{Q'}(A,C;[g^{-1}v]).          \tag{11}
```
Indeed the norm factor is $`(\lambda A)^\delta`$, and $`\delta=0`$ precisely on the chosen ball. All powers start at least at $`(i,k)`$, and the leading coefficient is the prescribed indicator.

For (10) observe that $`d_Q(v)=M+d_{Q'}([g^{-1}v])-2\delta`$. The ratio of transformed to original powers in (11), including (6), is $`C^{2i-2k+2\delta-d_{Q'}}=C^{-2j-d_Q}`$. For the Fourier equation, the determinant pairing obeys $`[v,gx]=\det(g)[g^{-1}v,x]`$. Changing variables in the homogeneous Fourier transform gives
```math
T_a\!\left(\|g^{-1}\cdot\|^{-2a}f([g^{-1}\cdot])\right)(v)
  =|\det g|^{2a-1}\|g^{-1}v\|^{-2(1-a)}(T_a f)([g^{-1}v]).
```
Here $`|\det g|^{2a-1}=A^R`$, and $`i+R=k-i`$, giving exactly $`X`$ in (11). This calculation is valid at each $`C`$-degree separately. By §5 the angular coefficients there are locally constant rational functions of $`A`$ with at most the denominator $`1-\lambda A`$. The Fourier identity therefore gives the cleared coefficient relations with no unbounded substitution.

It follows that every finite initial segment satisfying the backward equations extends to a full solution of the two equations. Start with zero and, at the first unmatched step, subtract the already constructed values from the prescribed data. All earlier differences vanish, so the difference at this step is a linear combination of the permissible indicators just described. Add the same linear combination of (11). Repeat through the segment. At completed $`k`$'s the geometric tails agree automatically. This proves the extension statement, including segments ending partway through a row.

## 7. Simultaneous consistency

Suppose all earlier steps in §2 are complete. For each fixed $`w,j`$ the earlier data in the order of §6 are available and satisfy all backward equations there. If $`j`$ lies in a geometric tail of an earlier level, the Fourier equation in $`v`$ persists by linearity and $`2k-2i-2j<0`$ leaves no backward divisor equation at that level. Apply §6 and call the resulting current coefficient $`h`$ on the $`v`$-line. On the set $`U`$ from (5) it must equal the old value $`H_{ij,k+d-R-S}`$. By (4) it satisfies $`(1-E_R^v)(h-H^*)=0`$. Consequently $`Z`$ on $`U`$ is constant on each allowed part of a $`v`$-ball of depth $`R`$ if $`R\ge0`$, and zero there if $`R<0`$. The same argument with $`v,i`$ fixed gives the corresponding assertions for $`S`$ in the second coordinate.

These two statements imply exactly the tests (5), by the paths of §3. At $`R=S=0`$ there is no test. Induction proves existence, with the scalar freedom already identified. Every step uses rational operations, so rational choices at the ties give rational coefficients. The convergence bound near the origin for the zero-mean choice is in [`incidence-symmetrizer.md`](incidence-symmetrizer.md).

## 8. Marginal in one pencil

We now fix the scalar normalization and compute the incidence residue. These statements are coefficientwise. Specializations outside the initial region of convergence will be justified by finite polynomial identities at each fixed index.

At $`B=\lambda`$ put
```math
x=\sqrt\lambda C,\qquad z=\sqrt\lambda x,\qquad
 z'=\sqrt\lambda/x,\qquad q=Ax^2.
```
Let $`P_w`$ be the probability mean in $`w`$, and write
```math
\begin{split}
 L(x,q)&=\prod_{n\ge1}(1-q^n z)(1-q^n z')
                             (1-q^{2n}z^2)(1-q^{2n}(z')^2),\\
 Z&=(1-\lambda^2)(1-z)(1-z^2)P_w H(A,\lambda,C),\\
 J&= L(x,q) Z.                                                 \tag{12}
\end{split}
```
The value at $`B=\lambda`$ is well defined at fixed $`i,k`$ by the geometric tails. The product $`(1-z)(1-z^2)L`$ is invariant under $`X`$, since $`x\mapsto q/x`$ interchanges the strings starting at $`z`$ and $`qz'`$, and likewise their squares. It follows that $`J`$ satisfies (2) in $`v,A,C`$. More explicitly the scalar multiplier at each $`C`$-degree $`k`$ is a polynomial in $`A`$ with reversal degree $`k`$, so multiplication preserves the cleared identities.

Fix $`v`$ for which $`Q(w)=F(v,w)`$ is nonsingular, and write $`h=\lfloor v_p(\Delta(Q))/2\rfloor`$ for its order index exponent. Let $`\chi=1,-1,0`$ denote the split, unramified field and ramified field cases. Then
```math
\frac{[A^i]J}{1+\chi z}
     \quad\text{is a polynomial in \(x\) satisfying}\quad
             f(x)=x^{4i+2h}f(1/x).                             \tag{13}
```
We give the details, including the finiteness in this assertion.

Apply §6 in the $`w`$-coordinate at fixed $`i,v`$. Each permissible starting ball for (11) now has parameters
```math
j,k,\qquad R=k-2j,\qquad M=2k-2j-2i .
```
Primitivity of $`Q`$ gives $`M\le2R`$, as the three coefficients after applying $`g`$ acquire factors $`1,p^R,p^{2R}`$ in unimodular coordinates. Hence $`j\le i`$. Write $`p^m`$ for the content of $`p^{-M}Q(g\cdot)`$, and $`Q_0`$ for its primitive part. Its index exponent is
```math
h'=h+R-M-m=h-k+2i-m\ge0 .
```
Consequently $`k\le h+2i`$. The inductive construction in §6 therefore expresses the entire coefficient $`[A^i]H`$ as a **finite** linear combination of the transposed series (11) for this $`v`$. Once the last possible ball is passed all subsequent differences must vanish.

For a primitive nonsingular form the calculation of the mean in (8) gives
```math
(1-\lambda^2)(1-z)(1-z^2)P_w G_{Q_0}(\lambda,C)
       =(1-z)\sum_{t\ge0} R_t z^t=\Phi_x(Q_0),                \tag{14}
```
where $`R_t`$ is the total number of projective roots modulo $`p^t`$, $`R_0=1`$. Indeed the polynomial for the multiplied mean in §5 has value $`1+\lambda`$ at $`A=\lambda`$ for $`t>0`$. The root-count formula is
```math
\Phi_x(Q_0)=(1+\chi z)
       \left(\sum_{l=0}^{h'}x^{2l}
              -\chi z\sum_{l=0}^{h'-1}x^{2l}\right).             \tag{15}
```
For a direct check, complete the square after choosing a direction on which the form is a unit. This reduces to counting square roots of its discriminant up to a unit square. For $`t\le2h'`$ there are $`p^{\lfloor t/2\rfloor}`$ roots. At $`t=2h'+1`$ there are $`(1+\chi)p^{h'}`$, and for larger $`t`$ there are $`2p^{h'}`$ in the split case and zero otherwise. This proves (15).

At $`b=1`$ the norm factor of (11) times angular measure transforms under $`w=g w_0`$ to $`|\det g|\,d\ell(w_0)=\lambda^R d\ell(w_0)`$, by the projective Jacobian. Hence the contribution of a unit coefficient of this lifted seed to $`[A^i] Z`$ is
```math
\lambda^{j+R} C^k(1+C)^m(1+\lambda C)^m\Phi_x(Q_0).     \tag{16}
```
After removing $`1+\chi z`$, this polynomial has reversal degree $`2k+2m+2h'=4i+2h`$. Here $`(1+C)(1+\lambda C)`$ is reciprocal of degree two in $`x`$. The factor $`L`$ is invariant under $`x\mapsto1/x`$ at fixed $`q`$, with its coefficient at $`A^r`$ a polynomial of reversal degree $`4r`$. This proves (13).

## 9. Uniqueness on the pencil and identification

Assume the discriminant quartic of the projection has smooth reduction, as holds here. In fact a fiber with a double root can be put in a chart with its quadratic coefficient a unit. After completing the square, smoothness of the incidence curve at the double root says that the derivative of the discriminant in the other coordinate is a unit.

The formal conditions (2) and (13) determine $`J`$ up to a scalar in $`q`$. To prove this compare two solutions first differing at $`A^i`$, after canceling previous rows by scalar multiples. For the difference at $`A^i C^k`$, (2) forces zero for $`k<2i`$, and depth at most $`k-2i`$ otherwise. At $`k=2i`$ cancel the constant by the corresponding multiple of $`q^i`$ times a solution of leading coefficient one. If the earliest remaining difference is at $`k=2i+t`$ with $`t>0`$, then at any nonsingular $`v`$ where it is nonzero the reciprocal polynomial in (13) vanishes to order $`2i+t`$ at zero. Its reversal degree is $`4i+2h`$, so $`h\ge t`$. Such a coefficient would have depth at most $`t`$ and be supported on $`v_p(\Delta)\ge2t`$. This is impossible. On every depth-$`t`$ ball meeting that locus one can vary the coordinate at depth $`t`$ to give valuation exactly $`t`$ by the unit derivative. A locally constant function cannot be supported on just the finitely many singular directions either. This proves uniqueness. The argument only uses one fixed formal row at a time.

The normalized joint solution $`G_x^*`$ of [`global-reflections.md`](global-reflections.md) satisfies both conditions. Here are details that permit the formal comparison. With $`C_0(x)=(1-\lambda x^2)/(1-x^2)`$ it is
```math
G_x^*=h^*(x)\Phi_x+C_0(x)(h^*(1/x)-h^*(x)),
```
where the series (1)–(3) of [`q-hahn.md`](q-hahn.md) give $`h^*(x)=D(\sqrt p)g(x)/D(x)`$ in the notation of that note. The coefficient of $`q^i`$ in $`h^*`$ is a Laurent polynomial supported on exponents between $`-2i`$ and $`2i`$. Indeed $`t_n`$ there is divisible by $`q^n`$ by its recursion, its Newton polynomial has Laurent degree $`n`$, and each reciprocal product factor expends at least one power of $`q`$ per two powers of $`x^{\pm1}`$. Thus after $`q=Ax^2`$, every $`A`$-coefficient of $`G_x^*`$ is polynomial in $`x`$ at fixed nonsingular $`v`$. The apparent poles at $`x=\pm1`$ cancel in the difference. When $`\chi\ne0`$, $`1+\chi z`$ divides both $`\Phi_x`$ and the numerator of $`C_0(x)`$, with its root away from $`x=\pm1`$. The order symmetry of the joint solution and (15) give (13).

Each coefficient of $`A^i C^k`$ is locally constant in the direction, by (14). To see (2) one may compare the joint Fourier identity for fixed nonzero generic $`A`$ and sufficiently small $`|C|`$. In the Newton series for $`h^*(x)`$ both $`x`$ and $`q/x=Ax`$ are small. At $`1/x`$ the only potentially unbounded numerator factor is $`1-\sqrt\lambda/x`$ in the terms $`n\ge1`$, all of which contain $`q^n`$. The denominator factor $`1-\lambda q/x^2=1-\lambda A`$ is the only radial one there. These bounds, the convergent product formulas and the uniform estimate $`R_t\le 2p^{t/2}`$ justify the comparison on each angular projection, also at $`A^{-1},AC`$. The $`C^k`$ coefficients are rational in $`A`$ with at most that radial denominator, since after its removal only finitely many terms contribute at bounded $`k`$. Clearing the denominator at depth zero therefore gives the formal (2). The joint solution has leading coefficient one, as does (12).

We may consequently choose the scalar of §3 uniquely so that
```math
\boxed{\displaystyle
     (1-\lambda^2)(1-z)(1-z^2)L(x,q)\,P_w H(A,\lambda,C)
                                     =G_x^*.}                    \tag{17}
```
The two pencil choices have the same scalar. Indeed at $`A=B=\lambda`$ their double means agree by Fubini, coefficient by coefficient in $`C`$. Both right hand sides have the same angular mean, since the discriminant double covers give the same smooth projective curve and thus the same $`a_p`$ in the joint formula. That mean has nonzero constant term at this specialization. Substitution $`q=\lambda^2 C^2`$ is injective on scalar series. This proves the simultaneous normalization.

## 10. Weak incidence residue

Use the choice (17). In this section put $`A=\lambda\alpha,\ B=\lambda\beta`$, and take the residue at $`C=p`$, so the specialization of $`q`$ is $`\alpha\beta`$. Write $`D_0(t)=(1-t)(1-\lambda t)`$. Then for the measures of §4 the exact answer is
```math
\boxed{\displaystyle
\left.(1-\lambda C)\,H(\lambda\alpha,\lambda\beta,C)
        \,d\ell_v d\ell_w\right|_{C=p}
=\frac{d\omega}{
 \displaystyle\prod_{n\ge1}(1+q^n)(1+\lambda q^n)
 \prod_{n\ge0}D_0(q^n\alpha)D_0(q^n\beta)} .}                   \tag{18}
```
This is an identity of formal series in $`\alpha,\beta`$ after testing against locally constant functions. At each fixed pair of indices the test integral in $`C`$ continues as a rational function with at most a simple pole at $`p`$.

**Reduction to a density on the curve.** Put $`m_0=2i+2j`$. For $`k>m_0`$, (3) gives zero if $`d<k-m_0`$. At $`d=k-m_0+t`$ with $`0\le t<m_0`$, it gives $`H_{ij,t}(P)`$, where $`P`$ is any point of the curve agreeing with the argument modulo $`p^d`$. Indeed such points exist by smoothness and $`d\ge t`$. If $`d\ge k`$, change the argument within its depth-$`k`$ cell to get valuation exactly $`k`$. The same identity now gives $`H_{ij,m_0}(P)`$. In particular $`H_{ij,k}(P)`$ stabilizes for $`k\ge m_0`$ on the curve.

Let $`\phi`$ be a test of fixed finite depth. For all sufficiently large $`k`$, integrate on the indicated shells using the coordinates of §4. The shells of exact valuation $`k-m_0+t`$ have transverse mass $`(1-\lambda)\lambda^{k-m_0+t}`$, and the last tube has mass $`\lambda^k`$. Thus
```math
\lambda^{-k}\int\phi H_{ijk}\,d\ell_v d\ell_w
 = (1-\lambda)\lambda^{-m_0}
     \int_{F=0}\phi(P)\sum_{t\ge0}\lambda^t H_{ij,t}(P)\,d\omega .
```
The right hand side is independent of $`k`$. Summing the resulting geometric tail proves rationality and shows that the left side of (18) is $`W(\alpha,\beta;P)d\omega`$, where
```math
W(\alpha,\beta;P)=(1-\lambda)
                     H(\alpha/\lambda,\beta/\lambda,\lambda;P).   \tag{19}
```
Here $`C=\lambda`$ is evaluated separately for each pair of indices by the stabilization just proved.

**Evaluation of a lifted seed at a root.** For a primitive split quadratic of index exponent $`h`$, and either root $`P_0`$, the spherical seed satisfies
```math
(1-\lambda)G_Q(\alpha/\lambda,\lambda;P_0)
                                  =1/D_0(\alpha).                 \tag{20}
```
In (8), $`h`$ is the valuation of the bracket of the two primitive roots. For $`t\le2h`$ the roots modulo $`p^t`$ are one ball of depth $`\lceil t/2\rceil`$. For $`t>2h`$ they are two separate balls of depth $`t-h`$. Intersecting with the condition in (8) gives
```math
N_{t,r}(P_0)=p^{\min(r,h,\lfloor t/2\rfloor)}
                 +p^h{\bf1}_{2h<t\le r+h}.
```
The first term summed with weight $`\lambda^t`$ gives
$`(1+\lambda-\lambda^{1+\min(r,h)})/(1-\lambda)`$. The second changes this to $`(1+\lambda-\lambda^{r+1})/(1-\lambda)`$. Insert in (8) and sum the two geometric series in $`r`$. The numerator $`1-\lambda^2\alpha`$ cancels the factor $`1-\lambda AC^2`$ at $`A=\alpha/\lambda,\ C=\lambda`$, giving (20).

Let $`\sigma_v`$ change the $`v`$-root while fixing $`w`$, and $`\sigma_w`$ change the other root. For fixed $`j,w`$ and distinct roots $`P,P'=\sigma_v P`$, use the finite decomposition of §8 with coordinates exchanged. For each seed (11), denote its two norm exponents by $`\delta_P,\delta_{P'}`$. Factoring the primitive form into brackets times a unit, the content of $`Q(g\cdot)`$ has valuation $`2R-\delta_P-\delta_{P'}`$. Indeed $`[g x,P]=\det(g)[x,g^{-1}P]`$ and the product of two primitive linear forms is primitive. Thus in (9)
```math
m=2j-2i-\delta_P-\delta_{P'}.
```
By (19)–(20), one copy of this seed contributes to $`D_0(\alpha)[\beta^j]W`$ the polynomial
```math
\lambda^{k-i-j}(1+\lambda)^m
                 \alpha^{i+\delta_P}(1+\alpha)^m .                \tag{21}
```
It has degree at most $`2j`$, and reversing in degree $`2j`$ gives the polynomial at $`P'`$. The coefficients in the decomposition are the same for both roots because the entire $`v`$-line was matched at fixed $`w`$. This proves
```math
D_0(\alpha)W(\alpha,\beta;P)
    = D_0(1/\alpha)W(1/\alpha,\alpha^2\beta;\sigma_v P)          \tag{22}
```
in the sense of these polynomial reversals. The transposed identity holds as well. They extend to branch points by local constancy of each coefficient and continuity of the involutions. The exceptional points form a finite set and are limits of ordinary points on the smooth local curve.

**Removing the two scalar factors.** Set
```math
V=W\prod_{n\ge0}D_0(q^n\alpha)D_0(q^n\beta),
                        \qquad q=\alpha\beta .
```
The product remaining after omission of $`D_0(\alpha)`$ is invariant under $`(\alpha,\beta)\mapsto(1/\alpha,\alpha^2\beta)`$, since the two remaining strings interchange. At fixed $`\beta^j`$ it has degree at most $`2j`$ in $`\alpha`$, as follows directly from the exponents of each factor. Thus (22) gives a polynomial reversal on $`V`$ without a multiplier. Similarly in $`\beta`$. Consequently an index $`(i,j)`$ in its support brings along $`(2j-i,j)`$ and $`(i,2i-j)`$, possibly at different points. Negative indices are impossible, and for $`i\ne j`$ alternating the two operations in the order that decreases the larger index eventually gives a negative one. Therefore $`V=V(q;P)`$.

**Fixing the last scalar.** At a point $`P`$ over a fixed $`v`$ with two distinct $`w`$-roots, compare the transposed (21) at $`\beta=1`$ with (16) at $`C=p,\ A=\lambda\alpha`$. The values exist coefficientwise in $`\alpha`$ by polynomiality. If the order exponent of this fiber is $`h`$, the exact relation is
```math
Z(\lambda\alpha,p;v)
         = 2p^h\,\left.D_0(\beta)W(\alpha,\beta;P)\right|_{\beta=1}.
                                                                    \tag{23}
```
In fact a seed contributes on the left at $`\alpha^i`$ the value
```math
\lambda^{i+j+R-k}(1+p)^m2^m\cdot 2p^{h'}
        =2p^h \lambda^{k-i-j}(1+\lambda)^m 2^m,
```
using $`R=k-2j,\ h'=h-k+2i-m`$ and (15). This is exactly $`2p^h`$ times the transposed (21) at one. The seed-by-seed comparison avoids interchanging two singular limits.

By (17), the left side of (23) multiplied by $`L(\sqrt p,\alpha)`$ is $`G_{\sqrt p}^*=2p^h`$, since $`h^*(\sqrt p)=1`$ and $`C_0(\sqrt p)=0`$. In the product defining $`V`$, the factors after removing $`D_0(\beta)`$ at $`\beta=1`$ are $`\prod_{n\ge1}D_0(q^n)^2`$. Thus at all ordinary points, and by local constancy also at the exceptional points,
```math
V(q;P)=\frac{\prod_{n\ge1}D_0(q^n)^2}{L(\sqrt p,q)}
             =\prod_{n\ge1}\frac1{(1+q^n)(1+\lambda q^n)} .
```
This proves (18), including its independence of the point. It uses no density hypothesis on the subgroup generated by the two involutions. Both (17) and (18) retain constant coefficient one in the scalar normalization. They do not by themselves provide analytic continuation of an adelic sum.

## 11. A bound uniform in the prime

First take the solution $`H^0`$ with zero mean at the positive ties of §3. Define $`d=\infty`$ on the curve and omit the term involving $`-d`$ there. Then
```math
|H^0_{ijk}(v,w)|\le 32^{i+j+k}
                  \lambda^{\max(0,\,i+j-k,\,k-i-j-d)}.            \tag{24}
```
We prove this by induction on $`n=i+j+k`$, with $`D=32`$. A geometric tail in either variable follows immediately from the preceding coefficient and multiplication by $`\lambda`$, since the exponent on the right can grow by at most one at each such step.

Suppose first $`m=i+j-k\le0`$. To prove the bound $`D^n`$ ignoring the final exponent, use §2. Each positive-depth summand of $`X`$ decreases the total index by at least one, with at most one summand at each decrease. The constant part contributes at most three terms. Thus $`\|X\|,\|Y\|\le D^n(2/(D-1)+3/D)`$ in supremum norm. For $`H^*`$ double this bound. The correction in a cell uses an earlier coefficient of norm at most $`D^{n-1}`$ and the value of $`H^*`$ there. At a positive tie subtracting the mean costs at most $`\|H^*\|`$. Hence the total factor is at most
```math
4(2/(D-1)+3/D)+1/D<1 .
```
The initial constant is one. If $`k-i-j-d>0`$, apply (3) at the smaller third index $`\ell=2i+2j+d-k<k`$. For $`\ell\ge0`$, $`i+j-\ell=k-i-j-d`$ gives the required extra power by induction. A negative $`\ell`$ gives zero.

For $`m>0`$, use the coefficients $`K_{ijk}`$ of
```math
K=(1-\lambda A E_0^v)(1-\lambda B E_0^w)H^0.
```
Then (2) gives for all $`r,s\ge0`$
```math
\Delta_r^v\Delta_s^w K_{ijk}
        =\Delta_r^v\Delta_s^w K_{i'j'k},\qquad
              i'=k-r-i,\quad j'=k-s-j .
```
On the right expand $`K`$ into at most four terms. A term with $`h`$ downward shifts, $`0\le h\le2`$, has scalar of modulus $`\lambda^h`$, and its total index is $`n-2m-r-s-h`$. Shifts with an $`E_0`$ projection survive only at depth zero in that coordinate, where the projection is already present. For nonnegative indices the inductive bound before projection, besides $`D^{n-2m-r-s-h}`$, contains
```math
\lambda^{\max(0,L-d)},\qquad L=m+r+s+h.
```

For any conditional average on a product of two balls of depths $`r'\le r,\ s'\le s`$, write $`b=\max(r,s)`$. The conditional probability of $`d\ge l`$ is at most $`2\lambda^{l-b}`$ for $`l\ge0`$. Indeed refine to depth $`b`$ in both coordinates. For $`b>0,\ l>b`$ a surviving cell has relative mass $`p^{b-l}`$ at valuation at least $`l`$ by smoothness. For $`b=0`$ the initial incidence fraction is at most $`2/(p+1)`$, by the fiber bound. For $`l\le b`$ the estimate is trivial. Splitting into $`d=0,\ldots,L-1`$ and $`d\ge L`$ now gives
```math
E_{r'}^v E_{s'}^w\lambda^{\max(0,L-d)}
              \le 2(L+1)\lambda^{L-b}
              \le 2(L+1)\lambda^m .
```
The double difference involves at most four such averages. Summing at most four shifted terms and then all depths bounds $`\|K_{ijk}\|/(D^n\lambda^m)`$ by
```math
32 \sum_{r,s\ge0}(m+r+s+3)D^{-2m-r-s}
   =32D^{-2m}\left(\frac{m+3}{(1-1/D)^2}
                        +\frac{2/D}{(1-1/D)^3}\right).
```
The other three terms needed to recover $`H^0_{ijk}`$ from $`K_{ijk}`$ cost at most $`2/D+1/D^2`$ in the same units, by induction and their factors $`\lambda^h`$. The sum of the bounds is less than one at $`m=1`$, and decreases thereafter. This completes the proof of (24).

The scalar series giving the normalization (17) has an absolute radius of convergence bounded below independently of the good prime and the model. To see this let $`W^0`$ be (19) before normalization. For $`l=i+j>0`$ its $`\alpha^i\beta^j`$ coefficient has norm at most
```math
(1-\lambda)\sum_{t=0}^{2l-1}\lambda^{t-l}D^{l+t}
                     \lambda^{\max(0,l-t)}+\lambda^l D^{3l}
       \le (2l+1)D^{3l}.
```
Here the last term uses stabilization at $`2l`$. The constant term is one. Multiply $`W^0`$ by the denominator of (18). The product factors are uniformly bounded on every fixed sufficiently small polydisk by ordinary geometric series, so the result has a uniformly bounded majorant and constant term one. By (18) this product is the inverse normalizing scalar in $`q=\alpha\beta`$, since scalar multiplication carries through (19) as multiplication by the same series evaluated at $`\alpha\beta`$. Evaluate on $`\alpha=\beta`$ sufficiently close to zero and invert by a geometric series to obtain the stated uniform radius and an absolute exponential bound on the scalar coefficients.

Consequently (24) holds also for the solution normalized by (17), with $`32`$ replaced by some absolute $`D_1`$. Indeed multiplying by $`q^r`$ shifts $`i,j,k`$ by $`r,r,2r`$, preserving the exponent of $`\lambda`$ in (24), and the scalar coefficients have just been bounded exponentially. In particular at any fixed finite $`d`$, (3) forces $`k\le 2i+2j+d`$ on nonzero terms. Writing $`a_0=D_1\max(|A|,|B|)`$ and $`c_0=D_1|C|>0`$, absolute convergence at that pair follows whenever
```math
a_0\max(\lambda,c_0,\lambda c_0^2)<1 .
```
For $`l=i+j`$ the factor $`\lambda^{\max(0,l-k,k-l-d)}c_0^k`$ on the permitted interval is bounded by $`\max(1,c_0^d)\max(\lambda,c_0,\lambda c_0^2)^l`$, by checking the four endpoints $`0,l,l+d,2l+d`$. The number of terms at each $`l`$ grows only quadratically for fixed $`d`$.

## 12. The leading coefficients away from the incidence divisor

We obtain a more precise estimate at $`d=0`$. Keep $`H^0`$ as in §11 and write $`n_p=\#\{F=0\}(\mathbb F_p)=p+1-a_p,\ \theta=\lambda n_p`$. Define a function of three auxiliary variables by
```math
\mathcal F(t;\xi,\eta)=
    \prod_{h\ge1}\frac{1+(\theta-1)t(\xi\eta)^h}{1-t(\xi\eta)^h}
    \prod_{h\ge0}\frac1{(1-\xi t(\xi\eta)^h)(1-\eta t(\xi\eta)^h)}
       =\sum U_{ijm}\xi^i\eta^j t^m .                            \tag{25}
```
The coefficients vanish for $`m>i+j`$ and have a uniform bound $`D_2^{i+j+1}`$, by taking $`|t|\le1`$ and $`|\xi|,|\eta|`$ sufficiently small. The products are symmetric in $`\xi,\eta`$. Write $`U_{ijm}=0`$ when any index is negative. Comparing the product at $`t`$ and $`t\xi\eta`$ gives
```math
\begin{split}
 U_{ijm}-U_{i-1,j,m-1}-U_{i,j-1,m-1}+U_{i-1,j-1,m-2}
     &=U_{j-m,i-m,m}\\
     &\quad+\theta\sum_{l=1}^m U_{j-m,i-m,m-l}.                 \tag{26}
\end{split}
```
The starting row is $`U_{ij0}={\bf1}_{i=j=0}`$.

Call a pair ordinary when both fiber discriminants are units. There is an absolute constant $`K`$ such that, with $`m=i+j-k\ge0`$,
```math
\lambda^{-m} H^0_{ijk}(v,w)=U_{ijm}+O(K^{i+j+k+1}\lambda).
                                                                  \tag{27}
```
For $`m=0`$ we assert this on ordinary pairs and on all pairs with $`d=0`$. For $`m>0`$ it holds on the full product of the two projective lines.

**Proof at $`m=0`$.** If $`i>j`$, then $`R=j-i<0`$, and $`X`$ in §2 determines the whole coefficient. Each term in the constant part either carries $`\lambda`$, or averages $`H^0_{j,j,k}`$, which by (24) has a factor $`\lambda`$ on $`d=0`$. On any full coordinate line the fraction $`d\ge1`$ is at most $`2\lambda`$. Hence the entire constant part costs $`O(D_3^{i+j+k+1}\lambda)`$ for an absolute $`D_3`$. In a positive-depth term the input $`H^0_{j-r,j,k}`$ has the factor $`\lambda^{\max(0,i-j+r-d)}`$. On an ordinary pair, varying $`v`$ at fixed $`w`$, every root modulo $`p`$ is simple. Conditional on a depth-$`r`$ or depth-$`(r-1)`$ ball, the probability of $`d\ge l`$ is at most $`2\lambda^{l-r}`$. The shell estimate in §11 now gains at least $`\lambda^{i-j}`$. On any $`d=0`$ pair positive-depth averages stay off the divisor, except the full average in $`\Delta_1`$, which is covered by the full-line estimate. Polynomial factors from these sums are absorbed by enlarging $`D_3`$. The case $`j>i`$ follows by transposition.

At $`i=j>0`$ the tie has value $`X+E_0^vY`$, whose total mean is already zero. For the inputs $`H^0_{i-r,i,k}`$ of $`X`$ the factor in (24) is now $`\lambda^{\max(0,r-d)}`$. On a depth-$`r`$ ball about an ordinary pair the part with $`d<r`$ gains $`\lambda`$, and the part with $`d>r`$ has fraction at most $`\lambda`$. At $`d=r`$, (3) gives $`H^0_{i-r,i,k-r}`$, covered by the unequal-index case on ordinary pairs since the ball preserves reduction. The depth-$`(r-1)`$ average gains $`\lambda`$ already by the shell bound, using $`2\lambda^{l-r+1}`$. On $`d=0`$ use again the full-line estimate and constancy of $`d=0`$ in positive-depth balls. These arguments give the required bound for $`X`$, and symmetrically $`Y`$, on the stated sets. In $`E_0^vY`$ at an ordinary pair at most four residue directions in $`v`$ are exceptional. At a $`d=0`$ pair use instead that at most two directions have $`d\ge1`$. Their contributions are bounded by (24) and their relative sizes. This completes the starting row.

**Proof for $`m>0`$.** Apply the double reversal for $`K_{ijk}`$ in §11. To avoid confusion with the absolute constant in (27), here $`K_{ijk}`$ still denotes the coefficient of the series with the two constant projections cleared. Divide the reversal by $`\lambda^m`$. Every contribution except the unshifted source at $`r=s=0`$ is $`O(D_4^{i+j+k+1}\lambda)`$ on the source side for some absolute $`D_4`$. Indeed a shift $`h>0`$ gains $`\lambda^h`$, and $`r,s>0`$ gain $`\lambda^{\min(r,s)}`$ by retaining the full exponent $`L-b`$ in §11. For exactly one positive depth, say $`r`$, the conditional probability of $`d\ge l`$ on a depth-$`r`$ ball times the whole other line is at most $`2\lambda^{1+l-r}`$ for $`l\ge1`$. For $`l\le r`$ use that at most two directions in the other coordinate survive modulo $`p`$. For $`l>r`$ refine the second coordinate to depth $`r`$ and use smooth lifting in both coordinates. The same bound holds for depth $`r-1`$, including the full product at $`r=1`$. The shell $`d=0`$ itself gains $`\lambda^{L-m}`$ with $`L-m\ge1`$, so the estimate follows. There are only polynomially many terms in the total index.

In the surviving source the first two indices are $`j-m,i-m`$. Negative indices give zero. For $`d=l\le m`$, reversal (3) takes the third index to $`k-2m+l`$, with new excess $`m-l`$. A negative third index again gives zero, in agreement with $`U_{j-m,i-m,m-l}=0`$ when $`m-l>(j-m)+(i-m)`$. Under the product probability measure the probabilities of the shells are
```math
\Pr(d=0)=1+O(\lambda),\qquad
 \Pr(d=l)=\lambda^l\theta\frac{1-\lambda}{(1+\lambda)^2}
                    \quad(l\ge1).
```
The part $`d>m`$ has probability $`O(\lambda^{m+1})`$, hence costs $`O(D_4^{i+j+k+1}\lambda)`$ after division. At $`l=m`$ the potentially exceptional nonordinary pairs have probability $`O(\lambda^{m+1})`$ as well. In fact each discriminant has at most four zero directions modulo $`p`$, each contributing at most two incidence pairs, and lift probabilities on these disks are the same as elsewhere. Using the earlier estimates at the smaller indices, the two surviving shell contributions at $`l=0`$ and $`1\le l\le m`$ give the right hand side of (26), up to the stated errors.

On the target side the three shifts in $`K_{ijk}`$ give the last three terms on the left of (26). For a shift by $`h`$ use the earlier approximation with excess $`m-h`$ and its scalar $`\lambda^h`$. At zero excess the full-line averages again have exceptional fraction at most $`2\lambda`$ using $`d\ge1`$, and at negative excess the shift already gains $`\lambda`$.

For clarity, the propagation of errors in this induction is exponential with an absolute base. Let $`e_n`$ be the maximum error in (27) divided by $`\lambda`$ at total index $`n`$ over the stated sets for a fixed prime and model, with $`e_n=0`$ for $`n<0`$. The three target shifts cost $`2e_{n-1}+e_{n-2}`$. The source at shell $`l\le m`$ has total index $`n-4m+l`$ and amplification at most $`3`$, by the exact probabilities. These are distinct indices at most $`n-3`$. All other errors use only (24), the bound on $`U`$, and polynomial factors. Thus
```math
e_n\le D_5^{n+1}+2e_{n-1}+e_{n-2}
                             +3\sum_{r=0}^{n-3}e_r
```
for an absolute $`D_5`$. A geometric majorant gives (27).

## 13. Euler factors at $`d=0`$

Now put
```math
\xi=AC,\qquad \eta=BC,\qquad q=\xi\eta,\qquad
 t_-=\lambda/C,\qquad t_+=\lambda C,\qquad
 \rho=\max(|\xi|,|\eta|,|\xi t_\pm|,|\eta t_\pm|).
```
For $`C\ne0`$ and $`\rho`$ sufficiently small by an absolute bound, (27) and reversal about $`k=i+j`$ on $`d=0`$ give
```math
H^0=\mathcal F(t_-;\xi,\eta)+\mathcal F(t_+;\xi,\eta)-1+O(\lambda\rho)
     =\mathcal F(t_-;\xi,\eta)\mathcal F(t_+;\xi,\eta)+O(\lambda\rho).
                                                                  \tag{28}
```
Indeed the terms at excess $`m\ge0`$ use $`\xi^i\eta^j t_-^m`$, and their reversed terms use $`t_+^m`$. Each has modulus at most $`\rho^{i+j}`$ since $`m\le i+j`$. The middle row is counted once. In the second equality at least one of $`|t_\pm|`$ is at most $`\lambda`$ since $`t_+t_-=\lambda^2`$, and the nonconstant terms in that factor have $`m\ge1`$.

To recover the scalar from (18), take a point on the curve with both projections ordinary. Such a point exists for all sufficiently large $`p`$, since at most eight points on the reduced smooth curve are ramified and $`n_p\ge p+1-2\sqrt p`$. Lift by smoothness. With $`\alpha,\beta`$ as in (19),
```math
W^0(\alpha,\beta;P)
   =\mathcal F(1;\alpha,\beta)+O\bigl(\lambda\max(|\alpha|,|\beta|)\bigr).
                                                                  \tag{29}
```
For excess $`m\ge0`$ this is (27) after the factor $`\lambda^{-m}`$ in (19). Negative excess costs at least $`\lambda`$ by (24) and stabilization, as in §11. The constant term on the left is exactly one. The factor $`1-\lambda`$ in (19) changes the positive-degree terms by the same order of error. All error majorants here have coefficients bounded by $`\lambda`$ times an absolute exponential in the total degree.

Write $`H=c(q)H^0`$ for the normalization of (17), and set
```math
\mathcal L_p(y)=(1-\lambda a_p y+\lambda y^2)^{-1}.
```
Comparing (29) with (18) yields
```math
c(q)=\prod_{h\ge1}
           \frac{1-q^h}{1+q^h}\,\mathcal L_p(q^h)+O(\lambda |q|).
                                                                  \tag{30}
```
Indeed the factors $`1-\alpha q^h,\ 1-\beta q^h`$ cancel in this quotient. The extra factors containing $`\lambda`$ in (18) differ from one by coefficient errors of the above size. Replace $`(1+(\theta-1)y)^{-1}`$ by $`\mathcal L_p(y)`$ with the same precision, since $`\theta-1=\lambda-\lambda a_p`$. For the error $`O(\lambda |q|)`$, compare the diagonal coefficients in the quotient: analytically one can bound the error by $`O(\lambda)`$ on a fixed small bidisk, use Cauchy's bound there, and note that the constant difference is zero. This proves (30) after decreasing the absolute radius. All denominators are bounded away from zero there, uniformly in $`p`$. The finitely many smaller primes can be included by increasing the absolute constant using §11.

Thus in (28) for the normalized solution one may multiply by the product in (30), and in each $`\mathcal F`$ replace $`1+(\theta-1)tq^h`$ by $`\mathcal L_p(tq^h)^{-1}`$, with a total error $`O(\lambda\rho)`$. The main product is bounded away from zero on a smaller fixed domain, so the same estimate holds for the relative error.

For example let $`u=a+b+s-2`$, so $`q=p^{-2u}`$. For a fixed rational pair off the incidence curve the condition $`d=0`$ holds at all but finitely many primes. The product of relative error factors over sufficiently large primes converges normally on compact subsets of
```math
\Re a,\Re b>0,\qquad \Re(a+s),\Re(b+s)>1,\qquad
                   \Re(2a+s),\Re(2b+s)>2 .                     \tag{31}
```
Indeed these inequalities say exactly that the six arguments defining $`\rho`$ decay by a positive power of $`p`$. With a finite set $`S`$ of removed primes, write $`\zeta^S,L^S(E,\cdot)`$ for the incomplete functions. The main Euler factors just extracted assemble, initially where the products converge absolutely, into
```math
\begin{split}
 &\prod_{h\ge1}
      \frac{\zeta^S(4hu)}{\zeta^S(2hu)^2} L^S(E,1+2hu)\\
 {}\times{}&
 \prod_{\tau\in\{s,\,2-s\}}\prod_{h\ge1}
     \frac{\zeta^S(2hu+\tau)}{L^S(E,1+2hu+\tau)}
 \prod_{\nu\in\{2a,2b,2a+2s-2,2b+2s-2\}}
                    \prod_{h\ge0}\zeta^S(2hu+\nu).
\end{split}
```
The lists of arguments have multiplicities even when values coincide. The tails converge normally on compact subsets of (31) since $`\Re u>0`$ there.

For primes dividing a nonzero incidence value there is also a uniform bound. In (24) for the normalized solution one may replace $`D_1^{i+j+k}`$ by $`D_1^{3(i+j)}`$, keeping the same power of $`\lambda`$. Indeed when $`k>2(i+j)`$, the reduction to a smaller third index in §10 applies. For $`d<k`$ the two possible positive exponents in the maximum exchange under (3). For $`d\ge k`$ neither is positive. Therefore at any finite $`d`$, splitting the permitted range of $`k`$ as at the end of §11 yields
```math
|H(A,B,C;v,w)|\ll(d+1)\max(1,|C|^d)
```
when $`\rho`$ is sufficiently small by an absolute bound. Each term with $`i+j=l`$ costs at most $`(D_1^3\rho)^l\max(1,|C|^d)`$, and there are at most $`(l+1)(2l+d+1)`$ such terms.

Take primitive integral representatives with $`M=F(v,w)\ne0`$. For a compact subset of (31), enlarge $`S`$ to ensure the estimates for $`\rho`$ at all remaining primes. Divide the product over $`p\notin S`$ by the main factors just displayed. The result is
```math
O_\epsilon\!\left(
                     |M|^{\max(0,1-\Re s)+\epsilon}\right)
```
uniformly on the compact subset. This follows from the summable error factors off $`M`$, the bound at the other primes, and $`\prod_{p^d\parallel M}K(d+1)\ll_{\epsilon,K}|M|^\epsilon`$ for any fixed $`K`$. The last estimate follows by absorbing $`K(d+1)`$ into $`p^{\epsilon d}`$ at large primes and using a bounded extra constant at each smaller prime.

In particular with bounded angular tests, removing the main factors gives a normally convergent off-curve sum weighted by $`\|v\|^{-2a}\|w\|^{-2b}`$ on
```math
\Re a,\Re b>1,\qquad \Re(a+s),\Re(b+s)>2 .
```
Here $`|M|\ll\|v\|^2\|w\|^2`$, and one chooses $`\epsilon`$ smaller than the margins of these inequalities. This last statement concerns the good-prime tail with the finitely many removed places represented by bounded tests. It gives no passage to $`u=0`$.
