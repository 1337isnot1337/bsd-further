# A group of torsors and its character table in the divisor series

Calculation accompanying

[`dual-series.md`](dual-series.md)

There are two group-theoretic tests on a collection of everywhere locally soluble torsors. Absence of repeated classes means that the only component with a rational point is the identity component. Exhaustion of the classes means that the full disconnected group has the Hasse principle for its own torsors. The second statement requires that the original Tate–Shafarevich group be finite if the collection is finite.

We also construct a bilinear series using a finite reduction of that group. Its double residue contains **one** copy of the local volume and the regular coefficients recover the **square** of the rational point sum. The construction gives a comparison within one series. It does not evaluate the quotient of these two terms independently.

## 1. Descent of the addition map

Write $`A=\mathrm{Ш}(E/\mathbb Q)`$, and take a finite abelian group $`C`$ together with a homomorphism $`\theta:C\to A`$. One case of interest is the inclusion of $`C=A[m]`$ for $`m\ge3`$. Let $`n=\exp C`$. For cyclic generators $`a_i`$ of a direct-sum decomposition, of respective orders $`n_i`$, take cocycles $`\alpha_i\in Z^1(\mathbb Q,E[n_i])`$ lifting $`\theta(a_i)`$ by Kummer exactness. The local solubility condition makes these lifts Selmer classes. Extend by addition to a homomorphism of groups
```math
C\longrightarrow Z^1(\mathbb Q,E[n]),
                     \qquad a\longmapsto\alpha_a .
```
This is well defined on cocycles since $`n_i\alpha_i=0`$ there. On $`E_{\overline{\mathbb Q}}\times C`$ use the descent action
```math
\sigma(P,a)=(\sigma P+\alpha_a(\sigma),a).
```
The cocycle identity gives an action, and additivity in $`a`$ makes every descent map a group map. The datum is defined over a finite Galois extension and is effective by projective descent, for example by tensoring the translates of an ample line bundle to obtain an invariant linearized ample bundle. The resulting smooth proper commutative algebraic group $`\mathcal G`$ fits into
```math
0\longrightarrow E\longrightarrow\mathcal G
                       \longrightarrow C\longrightarrow0 .          \tag{1}
```
Here $`C`$ denotes the constant group scheme. The component $`X_a`$ above $`a`$ is an $`E`$-torsor of class $`\theta(a)`$, using the boundary sign $`\sigma x-x`$. The maps $`X_a\times X_b\to X_{a+b}`$ identify their contracted sums with $`X_{a+b}`$ and satisfy the associative law. Multiplication by $`n`$ to the identity component is a finite étale map $`\mathcal G\to E`$ of degree $`n^2|C|`$. None of these statements claims independence of the extension from all Selmer lift choices. For already chosen representatives of the torsors one can transport the group law along $`E`$-equivariant isomorphisms. The line bundles and projective bases in the series need not be preserved by that law.

## 2. Rational points and the Hasse principle

For a commutative algebraic group $`G`$ write $`\mathrm{Ш}^1(G)`$ for the kernel of localization on $`H^1(\mathbb Q,G)`$. Then
```math
\boxed{\displaystyle
       \mathcal G(\mathbb Q)/E(\mathbb Q)=\ker\theta,\qquad
       \mathrm{Ш}^1(\mathcal G)\simeq A/\theta(C).}                        \tag{2}
```
The first identity is the rational point sequence of (1). For the second, at every place the local boundary from $`C`$ to $`H^1(\mathbb Q_v,E)`$ is zero since all the components have points. Thus $`H^1(\mathbb Q_v,E)\to H^1(\mathbb Q_v,\mathcal G)`$ is injective. Also $`\mathrm{Ш}^1(C)=0`$, since a continuous homomorphism from the absolute Galois group to $`C`$ trivial at every Frobenius is zero by Chebotarev. Any class in $`\mathrm{Ш}^1(\mathcal G)`$ therefore lifts globally to $`H^1(\mathbb Q,E)`$, and this lift belongs to $`A`$ by local injectivity. Its ambiguity is exactly $`\theta(C)`$.

In particular, when $`C=A`$ and $`\theta`$ is the identity, every everywhere locally soluble torsor under $`\mathcal G`$ has a rational point. Conversely, the two conditions $`\mathcal G(\mathbb Q)=E(\mathbb Q)`$ and $`\mathrm{Ш}^1(\mathcal G)=0`$ force $`\theta`$ to be bijective. In any group extension of this kind, two different components representing the same class have difference in $`\ker\theta`$. Repeating a nonsoluble class therefore forces additional soluble components if one insists on the group law. This addresses the duplication test in §5 of the dual-series note. It gives no archimedean normalization.

At a good prime $`p`$, choose a local origin on each component with the identity origin on $`E`$. In these coordinates addition is ordinary addition on $`E`$ followed by a translation depending on the two components. Every such translation extends over the good model, by properness and the group law. The group equations continue to hold by separatedness. A change of origins gives the corresponding isomorphism of integral models. This argument works also when $`p\mid n`$. It makes no assertion of étaleness of multiplication by $`n`$ at such primes.

For the rest of the note take $`C=A[m]`$, $`\theta`$ the inclusion and $`M=\prod_{p\nmid N_E,\ p\le e^t}p>1`$. Put $`h=|C|`$. Take the finite group $`G_t`$ of tuples in $`\prod_{p\mid M}\mathcal G(\mathbb F_p)`$ with **one common component** $`a\in C`$. Then
```math
0\longrightarrow B_t=\prod_{p\mid M}E(\mathbb F_p)
                 \longrightarrow G_t\longrightarrow C\longrightarrow0,
      \qquad L_t:=|G_t|=h\prod_{p\mid M}n_p .                       \tag{3}
```
No splitting of (3) is needed. Local points on $`X_a`$ over $`\mathbb Q_p`$ give origins on the residue curves. These are the same reductions as in the dual-series note.

## 3. The two actions on the component index

For this paragraph assume $`A`$ finite and $`m`$ annihilates it. Fix the Cassels–Tate convention of

[`lattice-dual.md`](lattice-dual.md)

The pairing is perfect and alternating for $`E`$. Put $`e(u)=\exp(2\pi i u)`$. On functions of $`a\in A`$ use
```math
(T_x f)(a)=f(a+x),\qquad
       (Z_b f)(a)=e(\operatorname{CT}(a,b))f(a).
```
The multipliers can be computed by (2) of the lattice-dual note as a product of local phases using any local points of $`X_a`$. They are independent of those points because $`b\in A`$. We have
```math
T_x Z_b=e(\operatorname{CT}(x,b)) Z_b T_x .
```
The action generated by the two families is irreducible. Indeed the span of the $`Z_b`$ contains all coordinate projections by character orthogonality, and translations permute the coordinates transitively. If $`P_T,P_Z`$ are the two averages over $`A`$, they are the orthogonal projections onto the constant functions and the functions supported at zero respectively. Hence
```math
P_T P_Z P_T=h^{-1}P_T,\qquad P_Z P_T P_Z=h^{-1}P_Z .
```
The unitary matrix $`h^{-1/2}e(\operatorname{CT}(a,b))`$ is an involution interchanging these two lines. For $`m`$ not killing $`A`$, one should use the character group of $`A[m]`$ for the dual index. The restriction of the pairing to $`A[m]\times A[m]`$ need not be perfect.

In the vector of component series, the residue lies on the first line, and the approximation by rational points in (4) of the dual-series note lies on the second. The componentwise functional equation (10) commutes with taking any linear combination of components, in particular this finite Fourier transform. A nontrivial character of $`C`$ removes the pole altogether. The resulting Dirichlet sum, grouped by increasing Euclidean radius, converges for $`\Re z>m-1`$ by the cancellation of the main term in (5) there and partial summation. Its derivatives at $`m`$ can be computed by the same grouped sum with logarithmic weights. Its extrapolation at $`u_t`$ still gives (9) of that note for a character of value one at the identity, since the rational term is supported at zero. The actions here are on the component indices. Translation is not asserted to preserve the Euclidean norm or the projective embeddings.

## 4. Splitting the series by residue points

Let $`d_{\gamma,t}(z)`$, for $`\gamma\in G_t`$, count the primitive integer vectors in (2) of the dual-series note with the particular component and tuple of projective residue points $`\gamma`$. Use the same factor $`1/2`$ and Euclidean weight $`\|y\|^{-z}`$. Define
```math
\lambda_t=\frac{m v_m}{2\zeta(m)}
                            \prod_{p\mid M}\frac{p-1}{p^m-1},
       \qquad d_{\gamma,t}^{\rm reg}(z)
                      = d_{\gamma,t}(z)-\frac{\lambda_t}{z-m}.
```
Each index has the same residue $`\lambda_t`$, since it has exactly $`\prod_{p\mid M}(p-1)`$ admissible vector classes. Let $`d_{\gamma,t}^{\rm rat}(z)`$ be the contribution of the rational points of the given component with these reductions. It is zero unless $`\gamma\in B_t`$.

There are constants $`c,\delta>0`$ such that
```math
\sup_{|z-m|\le\delta}
         \sum_{\gamma\in G_t}
             |d_{\gamma,t}^{\rm reg}(z)-d_{\gamma,t}^{\rm rat}(z)|
                  \ll M^{-c}.                                      \tag{4}
```
Indeed, the small-radius count agrees with its rational part separately at every index, up to $`M^\beta`$ with $`\beta>0`$ sufficiently small. In the intermediate range the sum of absolute errors is bounded by adding the three nonnegative counts of actual points, rational points and main terms. At large radius the error in (5) of the dual-series note is obtained by adding the absolute errors over the individual admissible residue vectors. This gives the same bound after taking the absolute value at each index. The estimates in the partial summation formula (8) there therefore apply to the sum of absolute values as well. In particular no additional factor $`L_t`$ is incurred. We can reduce $`\beta`$ and $`c`$ so that $`2\beta<1/4`$.

Use $`u_t=2\pi/(m e^\gamma t)`$ with Euler's constant in the exponent, $`J_t=\lfloor t^2\rfloor`$, and denote the Taylor evaluation through $`J_t`$ at $`m`$, evaluated at $`u_t`$, by $`\mathcal E_t`$. Write
```math
w_{\gamma,t}=\mathcal E_t d_{\gamma,t}^{\rm reg},\qquad
     v_{\gamma,t}=\frac12
       \sum_{\substack{\text{primitive rational representatives }y\\
                   \text{of index }\gamma,\ \|y\|\le M^\beta}}
                         \|y\|^{-u_t}.
```
Then for some $`c'>0`$
```math
\|w_t-v_t\|_1\ll e^{-c't}(1+t)^{r/2},\qquad
      \|v_t\|_1=\frac{d(e^\gamma t)^{r/2}}{\sqrt{R_E}}(1+O(t^{-1})).
                                                                    \tag{5}
```
For the first estimate apply the Cauchy integral formula with the sum of absolute values inside the circular integral in (4). This costs $`O(M^{-c}(J_t+1)(m/\delta)^{J_t})`$. The Taylor tail from the rational points is nonnegative at the evaluation parameter and sums to the exponentially small bound of §3 of the dual-series note. The remaining rational tail past $`M^\beta`$ is bounded by $`M^{-\beta u_t/2}D_{\rm rat}(u_t/2)`$. The second estimate follows by the fixed height comparison and Mordell–Weil Poisson summation. In (5), $`r,d,R_E`$ denote the rank, rational torsion order and regulator.

## 5. A relabeled character table

Here is a way of putting the local and global counts in a single bilinear series. We specify the relabeling because an arbitrary identification of $`G_t`$ with its character group need not have the property used at small height.

Partition the primes of $`M`$ into two blocks of products $`M_1,M_2`$, each greater than $`M^{1/4}`$ for all large $`t`$. For example, stop the first block when its product first reaches $`M^{1/2}`$. The largest prime is at most $`e^t=M^{o(1)}`$. Write $`B_t=B_1\oplus B_2`$ accordingly. For $`i=1,2`$, a vector $`x\in B_i`$ gives a tuple of projective points using the fixed embedding of $`E`$. Among primitive integer vectors reducing to this tuple choose a shortest vector in Euclidean norm, with a fixed rule for ties up to sign. Such a lift exists by the Chinese remainder theorem and division by the content, which is prime to $`M_i`$.

For each prime of the opposite block $`j`$, use the projective reduction of this shortest vector if it lies on $`Y_0`$, and the identity point otherwise. This defines a function $`r_i:B_i\to B_j`$. Set $`r_i(0)=0`$. For a rational point with representative $`y`$ of length $`\le M^\beta`$, either block determines $`y`$ up to sign. Indeed the two-by-two minors with the chosen shortest vector are divisible by $`M_i`$, while their absolute values are at most $`2M^{2\beta}<M_i`$ for large $`t`$. Hence the vectors are proportional and primitiveness determines the sign ambiguity. The rule at zero agrees with this property since the identity point itself has a fixed representative of bounded length. In particular $`r_i`$ gives the actual opposite residues on all such tuples.

The maps
```math
S_1(x,y)=(x,y-r_1(x)),\qquad
          S_2(x,y)=(x-r_2(y),y)
```
are permutations of $`B_t`$ fixing zero. Each sends all the short rational reduction tuples into its own block. Choose a set-theoretic section $`\tau:C\to G_t`$ of (3) with $`\tau(0)=0`$. Use a product isomorphism $`\iota:B_1\oplus B_2\to B_1^\vee\oplus B_2^\vee`$, available by finite abelian group duality. Choose a set-theoretic extension map $`j:B_t^\vee\to G_t^\vee`$ with $`j(0)=0`$, possible by surjectivity of restriction. Let $`\kappa:C\to C^\vee`$ be any isomorphism, using $`b\mapsto\operatorname{CT}(-,b)`$ when $`C=A`$ is finite. Put $`\pi:G_t\to C`$. Define
```math
\begin{aligned}
       R(\tau(a)+x)&=\tau(a)+S_1(x),\\
       L(\tau(b)+y)&=j(\iota S_2(y))+\pi^*\kappa(b),\\
       K_{\gamma,\gamma'}&=e\big(L(\gamma')(R(\gamma))\big).
   \end{aligned}
```
Here $`R`$ permutes the group elements and $`L`$ bijects the indices with the characters, both fixing zero. The second assertion follows by first restricting to $`B_t`$, then using the kernel $`\pi^*C^\vee`$. The two maps need not be homomorphisms. Consequently
```math
KK^*=L_t I,\qquad
     \sum_{\gamma}K_{\gamma,\gamma'}=L_t\mathbf1_{\gamma'=0},
     \qquad \sum_{\gamma'}K_{\gamma,\gamma'}=L_t\mathbf1_{\gamma=0}.
                                                                    \tag{6}
```
Moreover $`K_{\gamma,\gamma'}=1`$ whenever both indices belong to the support of $`v_t`$. Both lie in $`B_t`$, where their transformed coordinates are supported on disjoint blocks. This last assertion uses the relabeling. Character orthogonality alone gives only (6).

## 6. Double residue and double regular part

Consider the two-variable series
```math
\mathscr D_t(z,w)
                  =\sum_{\gamma,\gamma'\in G_t}
                    K_{\gamma,\gamma'}\,d_{\gamma,t}(z)d_{\gamma',t}(w).
```
The Laurent expansion at $`z=w=m`$ gives
```math
\begin{aligned}
 \operatorname{Res}_{z=m}\operatorname{Res}_{w=m}\mathscr D_t
      &=L_t\lambda_t^2,\\
 \operatorname{Res}_{z=m}\mathscr D_t(z,w)
      &=L_t\lambda_t\,d_{0,t}(w),\\
 Q_t:=\mathcal E_t^{(z)}\mathcal E_t^{(w)}
           \big(\mathscr D_t^{\rm reg,reg}\big)
      &=\frac{d^2(e^\gamma t)^r}{R_E}\big(1+O(t^{-1})\big).
 \end{aligned}                                                       \tag{7}
```
Here the double regular part means the terms of nonnegative degree in each variable separately. The pole formulas follow from (6). For the regular term expand $`Q_t=w_t^T K w_t`$ and use
```math
|Q_t-\|v_t\|_1^2|
             \le\|w_t-v_t\|_1(\|w_t\|_1+\|v_t\|_1)
```
by the property on the support and the entrywise bound one. This proves (7) even for rank zero. One may replace $`K`$ by its real part in the series, retaining both row and column sums and the support property. Then $`Q_t`$ is real and eventually positive.

Write $`b_0=\Omega_E\prod_{p\mid N_E}c_p(E)(1-a_p/p)`$. For the real-part version the ratio
```math
\frac{b_0\,\operatorname{Res}_{z=m}\operatorname{Res}_{w=m}\mathscr D_t}
      {\sqrt2\, M\lambda_t^2 Q_t}
   =\frac{h b_0\prod_{p\mid M}(n_p/p)}
           {\sqrt2\,d^2(e^\gamma t)^r/R_E}\big(1+O(t^{-1})\big)
```
has the same smoothed logarithmic limit as (12) of the dual-series note under its analytic inputs. No extra $`h`$ or second power of the local volume occurs in the residue. There is still no independent reason supplied for this limit to vanish. In particular the two permutations in §5 encode the short-vector property using only separate residue blocks. They can also be made with a different height cutoff on which recovery is unique. They give no equality of the normalization on short vectors with the normalization on all rows and columns.

## Checks

I tested the row and column permutations on the nonsplit extensions $`G=(\mathbb Z/k^2)^2`$, $`B=kG`$, $`C=G/B`$, for $`k=2,3,4`$. With the two cyclic factors of $`B`$ as blocks and their diagonal as the short subset, both permutations were bijective and the phase was zero on every pair of short indices. For every nonidentity row the exponents occupied its nontrivial image with equal multiplicities. These checks concern the finite character table only. The arithmetic comparison remains open.
