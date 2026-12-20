# A common rational motivic class for the centered symbols

Use the notation of [`symbol-regulator.md`](symbol-regulator.md). In particular $`r>0`$, $`N`$ is the conductor, $`q\nmid 6N`$ is prime, $`w=24q`$, $`M=Nq`$, $`\varphi:X_0(N)\to E`$ is over $`\mathbb Q`$, and $`\varphi^*\omega_E=2\pi i c_\varphi f(z)\,dz`$. We orient the Manin edge with bottom row $`(u,v)`$ as $`\gamma\{0\to\infty\}`$. Write $`\phi`$ for Euler's totient, $`d_L=\phi(L)/2`$, and
```math
\mathcal K(X)=H^2_{\mathcal M}(X,\mathbb Q(2)),
 \qquad
 \lambda(x)=\Omega_E^{-1}\Re\left(2\pi i\int_x f(z)\,dz\right).
```
For a smooth projective curve, $`\mathcal K(X)`$ identifies with the unramified rational Milnor $`K_2`$ in its function field. On absolute cycles $`\lambda`$ is rational and nonzero as a functional, by the modular parametrization and the period lattice. It vanishes on the minus part under complex conjugation.

**Claim.** With the inputs specified below, there is one class $`\mathfrak z_E\in\mathcal K(E)`$ at level $`N`$, defined in (2), such that the classes normalized by $`-2\Psi(M)/(c_\varphi w^2 Nq)`$ in the companion calculation satisfy
```math
\boxed{\displaystyle
 B_q(a)=-\frac{\phi(N)}{N c_\varphi}\,S(a/q)\,\mathfrak z_E
 \quad\text{in }\mathcal K(E).}                                    \tag{1}
```
The argument uses the Hecke-equivariant zeta map on absolute homology, the Siegel-unit Manin relation, and two explicit distributions at $`q`$. It uses neither injectivity of a regulator nor a dimension conjecture for $`\mathcal K(E)`$. The proof below is a mathematical derivation subject to review. It does not identify the leading coefficient at 1 with the Néron–Tate regulator.

## 1. The precise motivic input

The sources used here are Sharifi and Venkatesh, *Eisenstein cocycles in motivic cohomology*, https://arxiv.org/pdf/2011.07241v2, §§4.3 and 7.2–7.4, and Brunault, *On the $`K_4`$ group of modular curves*, https://arxiv.org/pdf/2009.07614v3, Theorem 3.1 and Remark 3.4. The latter references use the numbering in version 3.

For $`L\ge5`$, let $`p_L:X_1(L)\to X_0(L)`$ be the projection, with diamond group $`D_L=(\mathbb Z/L)^\times/\{\pm1\}`$. Write $`g_{u,L}=g_{(0,u/L)}`$ in the rationalized group of modular units, so that roots of unity are immaterial. At a marked point $`P`$ this unit is denoted $`g(uP)`$. For primitive pairs with $`u,v\ne0\bmod L`$, define the averaged symbol $`Z_L[u:v]`$ by
```math
p_L^*Z_L[u:v]=
      \frac1{d_L}\sum_{j\in D_L}\{g_{ju,L},g_{jv,L}\}.             \tag{A}
```
Equivalently apply $`d_L^{-1}(p_L)_*`$ to one symbol. This defines a class on the open curve. Pullback is injective over $`\mathbb Q`$ by transfer. We use the rational Siegel units on the marked curve, as in §7.3.2 of Sharifi–Venkatesh. Their simultaneous inversion would make no change to a pair.

The Manin presentation in §4.3 with both entries nonzero uses homology relative to the cusps outside the fiber of the infinity cusp of $`X_0(L)`$. The two-term relation follows by antisymmetry and invariance under sign. The three-term relation follows from Brunault. Taking the diamond quotient over $`\mathbb Q`$ gives the relative homology of $`X_0(L)`$ with these cusps. Thus (A) gives a map on this relative group. A path whose endpoints are excluded need never be assigned a symbol. The map on absolute cycles takes values in $`\mathcal K(X_0(L))`$, factors through the plus quotient and is Hecke equivariant away from $`L`$ after the elliptic projections below.

Here is the point about the last assertion. Theorem 7.4.1 of Sharifi–Venkatesh gives equivariance for their cocycle $`\Theta_L`$. The discussion after that theorem identifies the explicit Manin map on absolute cycles with the explicit cocycle of Proposition 7.3.1. Proposition 7.3.2 compares the two cocycles modulo
```math
V=\bigcap_{s\nmid L,\ s\ {\rm prime}}
       \ker(s^4-s^2T'_s+s[s]').
```
The proof of Proposition 7.3.2 places this ambiguity in the compact motivic group and shows the explicit classes of absolute cycles are unramified. Thus it is important to account for $`V`$ before using equivariance.

For clarity, a correspondence between smooth projective curves that is zero on the Jacobians acts by zero on $`\mathcal K`$ over $`\mathbb Q`$. Indeed after a finite extension one can choose basepoints. The divisor class on the product then differs from zero by pullbacks from its factors, by the identification of divisor correspondences modulo these pullbacks with homomorphisms of Jacobians. The two pullbacks act through $`H^2_{\mathcal M}(F,\mathbb Q(2))`$ and $`H^0_{\mathcal M}(F,\mathbb Q(1))`$ for the number field $`F`$, both zero. The former vanishes by $`K_2(F)\otimes\mathbb Q=0`$. Transfer descends the assertion. In particular equality of maps of Jacobians can be checked on holomorphic differentials in characteristic zero.

After push to $`X_0(L)`$ the adjoint Hecke operator away from $`L`$ is the ordinary self-adjoint correspondence, and the diamond operator is 1. After an elliptic projection at $`L=N`$ or either degeneracy at $`L=M`$ the above operator acts by $`s^4-s^2a_s(f)+s`$, nonzero by the Hasse bound. Therefore the projected ambiguity vanishes. This use of the comparison only requires rational coefficients and concerns absolute cycles. No equivariance assertion at $`q\mid M`$ is used.

Put $`\alpha,\beta:X_0(M)\to X_0(N)`$ for the degeneracies $`z\mapsto z,qz`$. On absolute homology there exist $`\mathfrak z_E,X,Y\in\mathcal K(E)`$ with
```math
\begin{aligned}
 \varphi_* Z_N(x)&=\lambda(x)\mathfrak z_E,\\
 \varphi_*\beta_* Z_M(t)&=\lambda(\alpha_*t)X+\lambda(\beta_*t)Y .
 \end{aligned}                                                    \tag{2}
```
In fact these maps are in the $`f`$-eigensystem for the prime-to-level Hecke operators by the preceding paragraph. By strong multiplicity one and oldform theory, the corresponding plus eigenspaces have dimensions one and two. At level $`M`$ the differentials are $`f(z)\,dz`$ and $`qf(qz)\,dz`$. Thus the displayed functionals span the duals. This argument applies to vector-valued maps since the domain is finite dimensional. In particular $`\mathfrak z_E=\varphi_*Z_N(x)/\lambda(x)`$ for any absolute rational cycle with nonzero denominator.

## 2. First distribution, by transfer of a path

Use $`\alpha^!`$ for the transfer of Betti paths, with all lifts counted, and $`\alpha^*,\beta^*`$ for pullback in motivic cohomology. We claim on absolute cycles that
```math
(q-1) Z_M(\alpha^! x)
                 =(\beta^*-\alpha^*)Z_N(x).                      \tag{3}
```
It suffices to check on the open curve by additive expansion in the allowed edges. For an edge $`[u:v]`$ at level $`N`$, the $`q+1`$ lifts have the same projective row at $`N`$ and all projective rows at $`q`$. This follows by reducing the cosets for $`\Gamma_0(M)\subset\Gamma_0(N)`$ at $`q`$. Their entries stay nonzero modulo $`M`$ since both are nonzero modulo $`N`$.

On the marked level $`M`$ let $`R`$ be the point of order $`M`$, $`P=qR`$, $`I=\langle NR\rangle`$, and $`\rho:A\to A/I`$ the quotient isogeny of the variable elliptic curve. Write $`R=R_N+R_q`$ for its primary decomposition with $`qR_N=P`$ and $`R_q`$ generating $`I`$. The two lower marks are $`P`$ and $`\rho R_N`$. For each choice of unit multiplier $`j`$ at level $`N`$, the diamond average at $`q`$ and the sum over lifted rows yield
```math
\frac1{q-1}\!
 \sum_{\substack{U,V\in I\\(U,V)\ne(0,0)}}
        \{g(juR_N+U),g(jvR_N+V)\}.
```
Indeed every nonzero row occurs once before division by $`q-1`$, using the Chinese remainder theorem and the invariance under simultaneous sign. The sum with the origin included is the symbol of the two products over $`I`$, hence the symbol on $`A/I`$ at $`\rho R_N`$ by the Siegel distribution law. The omitted origin is the symbol on $`A`$ at $`q^{-1}P`$, with inverse taken modulo $`N`$. Averaging over $`j`$ removes this last change of mark. This proves (3). Only the cyclic subgroup $`I`$ enters the lifted-row calculation.

Apply $`\varphi_*\beta_*`$ to (3). Both $`\beta_*\alpha^*`$ on compact motivic cohomology and $`\beta_*\alpha^!`$ on homology are the Hecke correspondence at $`q`$ of level $`N`$. Also $`\beta_*\beta^*`$ and $`\alpha_*\alpha^!`$ multiply by $`q+1`$. Equations (2) give
```math
(q+1)X+a_qY=\frac{q+1-a_q}{q-1}\mathfrak z_E .
                                                                    \tag{4}
```

## 3. Second distribution, with one entry divisible by $`q`$

Let $`W`$ be the subspace of the free rational vector space on the allowed projective Manin rows at level $`N`$ for which the start cusp sums and the end cusp sums separately vanish. Thus each vector of $`W`$ represents an absolute cycle. Every absolute cycle has such a representative. In an edge expression with total boundary zero replace each edge by half its difference with the reversed edge $`[-v:u]`$. This preserves its class and kills the two sums separately.

On this free space use the permutation $`H[u:v]=[qu:v]`$ at level $`N`$. It has finite order and preserves $`W`$. To check this, the cusp with primitive column $`(A,C)^{\mathsf T}`$ on $`X_0(N)`$ has invariants
```math
d=(C,N),\qquad A(C/d)\bmod (d,N/d).
```
For the end cusp of the row $`[u:v]`$, the numerator is $`v^{-1}`$ modulo $`(u,N)`$. At the start the numerator is $`-u^{-1}`$ modulo $`(v,N)`$. Thus $`H`$ multiplies the residual end label by $`q`$ and the start label by $`q^{-1}`$, preserving the denominators $`d`$. In particular the two sets of cusp sums are permuted.

Lift the row to a row $`J[u:v]=[qu:v']`$ of level $`M`$, where $`v'\equiv v\bmod N`$ and $`q\nmid v'`$. This is well-defined projectively. At level $`M`$ the end label has acquired a factor $`q`$ in its denominator invariant, while the start denominator is prime to $`q`$. The residual modulus is unchanged since $`q`$ occurs just once in $`M`$. The cusp formula therefore gives separate vanishing of the lifted endpoints for $`x\in W`$. Moreover
```math
\alpha_*Jx=Hx,\qquad\beta_*Jx=x .                    \tag{5}
```
For the latter, conjugate the representing matrix by $`{\rm diag}(q,1)`$. It stays integral since its lower-left entry is a multiple of $`q`$, and the endomorphism $`z\mapsto qz`$ fixes the two endpoints $`0,\infty`$ before applying the matrix.

The second identity of motivic classes, after applying the degeneracy push, is
```math
(q-1)\beta_*Z_M(Jx)
            =q Z_N(x)+(1-T_q)Z_N(Hx),\qquad x\in W .             \tag{6}
```
To prove it work first on the open curve with a mark $`P`$ of order $`N`$ and cyclic subgroup $`I`$ of order $`q`$. The maps $`\widehat\alpha,\widehat\beta`$ to the marked curve have marks $`P`$ and $`\rho(q^{-1}P)`$ on $`A`$ and $`A/I`$, respectively. This is the intermediate cover obtained by forgetting the generator of $`I`$. Its square over $`\beta`$ with $`X_1(N)\to X_0(N)`$ is Cartesian at the generic point, since the dual isogeny uniquely recovers the source mark from the target mark. The same holds over $`\alpha`$.

For fixed multiplier $`j`$ at $`N`$, the first Siegel argument for the lift is $`juP`$. The second varies through $`jv q^{-1}P+V`$ with $`0\ne V\in I`$. Thus after multiplying by $`q-1`$, its averaged symbol on the marked intermediate is the average over $`j`$ of
```math
\{\widehat\alpha^*g_{ju,N},\widehat\beta^*g_{jv,N}\}
      -\widehat\alpha^*\{g_{ju,N},g_{jq^{-1}v,N}\}.               \tag{7}
```
The difference again comes from removing the zero lift. To push the first term by $`\widehat\beta`$, fix a target mark $`P'`$. The source marks are the images of $`P'`$ under the isogenies with kernels $`I'`$ ranging over the $`q+1`$ lines in the target $`q`$-torsion. Siegel distribution gives, in multiplicative notation,
```math
\prod_{I'}\prod_{U\in I'}g(juP'+U)
      =g(juP')^q\,g(qjuP').
```
The zero element occurs $`q+1`$ times and each nonzero element occurs once. This proves the norm identity by the multiplication-by-$`q`$ distribution law. By the projection formula the first term of (7) gives $`qZ_N[u:v]+Z_N[qu:v]`$ after diamond averaging. The second gives $`T_q Z_N[qu:v]`$, since $`[u:q^{-1}v]=[qu:v]`$ projectively. Summation on $`W`$ proves (6) on the open curve. All three input cycles are absolute, so compactness and injectivity of restriction give the stated identity.

Applying $`\varphi_*`$ to (6) and using (5) gives
```math
\lambda(Hx)\left(X-\frac{1-a_q}{q-1}\mathfrak z_E\right)
  +\lambda(x)\left(Y-\frac{q}{q-1}\mathfrak z_E\right)=0
   \qquad(x\in W).
```
The two parenthesized vectors also satisfy the homogeneous equation from (4). These equations determine both vectors to be zero. Otherwise
$`a_q\lambda(Hx)=(q+1)\lambda(x)`$ on all of $`W`$. This is impossible because $`\lambda`$ is nonzero there, $`H`$ has finite order, and $`|a_q|<q+1`$. Hence
```math
X=\frac{1-a_q}{q-1}\mathfrak z_E,\qquad
       Y=\frac{q}{q-1}\mathfrak z_E .                             \tag{8}
```
In particular no restriction $`q\equiv1\bmod N`$ is needed.

For the distribution conventions in (3), (6), and the next section, the law used is
```math
\prod_{U\in\ker\rho}g(B+U)=g(\rho B)
```
when $`\rho B\ne0`$, with equality in rationalized units. One way to verify the normalization is to use a smoothing integer $`m>1`$ prime to 6, congruent to 1 modulo the torsion orders and the degrees in the calculation. The norm of the smoothed theta function has the prescribed divisor on the target and its normalization under multiplication by 2, by the Cartesian norm square for coprime degrees. The quotient by the target theta function is therefore a constant on each elliptic fiber with cube 1. Divide in the rationalized unit group by $`m^2-1`$, with a common sign according to the theta convention. This also proves the multiplication-by-$`q`$ version. See §7.3.2 of Sharifi–Venkatesh and the normalization argument at lines 145–159 of [The / build/sections/04-siegel.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-two-primary-Birch-Swinnerton-Dyer-formula-in-Selmer-corank-at-most-one-October-6-2026/build/sections/04-siegel.tex).

## 4. Closedness, old levels and the exact scalar

Use $`G=(\mathbb Z/q)^\times/\{\pm1\}`$ and write a superscript $`{}^\circ`$ for centering over $`G`$. For $`D\mid N`$, let $`v`$ be any integer with $`(v,D)=1,\ v\equiv a^{-1}\bmod q`$, and put
```math
e_{D,a}=[D:v]\quad\text{at level }Dq .
```
This is independent of $`v`$ projectively. The end cusp has denominator invariant $`D`$, the start cusp has invariant 1, and both residual moduli are 1. Thus $`e_{D,a}^\circ`$ is an absolute cycle. One can choose either sign representative for $`a`$ when using its plus image, since $`[D:-v]`$ is the complex conjugate edge.

Change variable by $`z=-1/(Mt)`$. In rational units the two factors of the original symbol become
```math
\begin{aligned}
 u_b(Nz)&=g_{Nb,M}(t)^w,\\
 u_{b/a}(z)&=g_{b/a,q}(Nt)^w
            =\left(\prod_{v\equiv b/a\bmod q,\ v\bmod M}
                      g_{v,M}(t)\right)^w.
 \end{aligned}                                                     \tag{9}
```
The first transformation uses inversion of the Siegel label. The second product is distribution for the isogeny $`t\mapsto Nt`$ whose map on uniformizing coordinates is multiplication by $`N`$. The $`N`$ preimages of the horizontal argument give exactly these labels. In working with torsion coordinates one may choose representatives modulo sign, since the individual units are invariant under sign in rationalized units.

Group the terms of (9) by $`d=(v,N)`$ and put $`D=N/d`$. The two labels on the lower level $`Dq`$ are now $`(Db,v/d)`$. Their reductions modulo $`q`$ are $`(Db,b/(ad))`$. Thus the appropriate row at that level is $`e_{D,ad}`$, with the factor $`d`$ in the second subscript. As $`b`$ runs modulo sign and $`v`$ runs over this stratum, the rows form its full diamond orbit once. Indeed the multiplier modulo $`q`$ is $`b`$ and its component modulo $`D`$ is forced by the second entry, which is a unit there. There are $`d_{Dq}`$ rows. If $`\pi_D:X_0(M)\to X_0(Dq)`$ forgets the extra level, the Fricke transform of the centered symbol on the marked curve is therefore
```math
w^2 p_M^*\sum_{d\mid N} d_{Dq}\,
                    \pi_D^* Z_{Dq}(e_{D,ad}^{\circ}),\qquad D=N/d .
                                                                    \tag{10}
```
Centering commutes with multiplication by $`d`$ on $`G`$. Formula (10) proves unramifiedness before the push to the elliptic curve.

The inversion on the marked curve may be computed over a cyclotomic field. The averaged expression on the right of (10) is pulled back from the rational unmarked curve, and Fricke on that curve is rational. Pullback followed by normalized field transfer gives the original rational class. Consequently no field degree occurs in (10). Nor is there any choice of residue correction left to make. More generally a sum of symbols of constants with functions that is itself unramified on a projective curve over a number field vanishes in rational $`K_2`$. Expand the constants in a basis of their finite-dimensional span in the rationalized multiplicative group. The vanishing of the residues at all geometric points forces the divisor of each corresponding rationalized function to be zero. Each such function is constant, and $`K_2`$ of a number field is torsion. The same conclusion after finite extension descends by transfer.

Let $`w_N\in\{\pm1\}`$ be the Fricke eigenvalue of $`f(z)\,dz`$. On the unmarked curve, forgetting $`q`$ after $`W_M`$ is $`W_N\beta`$. Thus the projected map on $`\mathcal K`$ is $`w_N\varphi_*\beta_*`$. The terms $`D<N`$ in (10) vanish under this map. Indeed the corresponding map of Jacobians has differential test given by tracing $`q f(qt)\,dt`$ from $`M`$ to $`Dq`$, which is zero by newness at the missing prime power of $`N`$. One can take the trace one prime at a time and conjugate the cosets by $`{\rm diag}(q,1)`$, using $`q\nmid N`$. The Jacobian correspondence criterion in §1 applies because these classes are already compact.

For the remaining row write $`e_a=e_{N,a}`$. Its first push $`\alpha_*e_a`$ is $`[0:1]`$ as an ordinary relative path at level $`N`$, independent of $`a`$. We only use its centered push, which is zero. For the second push take
$`\gamma=\left(\begin{smallmatrix}u&b\\ N&v\end{smallmatrix}\right)`$
of determinant 1. Choose $`B\equiv v/N\bmod q`$. Then
```math
\begin{pmatrix}qu&qb\\ N&v\end{pmatrix}
          =\gamma'\begin{pmatrix}1&B\\0&q\end{pmatrix},
           \qquad \gamma'\in\Gamma_0(N).
```
Consequently $`\beta_*e_a=\{B/q\to\infty\}`$. For $`C\equiv-a\bmod q`$ choose $`A`$ with $`Aq-NBC=1`$, possible since $`B\equiv(Na)^{-1}\bmod q`$. The matrix
```math
\begin{pmatrix}A&B\\ NC&q\end{pmatrix}W_N
```
takes $`\{\infty\to C/q\}`$ to $`\{B/q\to\infty\}`$. In this orientation the value is $`+w_N S(a/q)`$. Here $`S(-x)=S(x)`$, and the mean over $`a`$ is zero by the Hecke relation and $`L(E,1)=0`$. Therefore
```math
\lambda(\alpha_*e_a^\circ)=0,\qquad
       \lambda(\beta_*e_a^\circ)=w_N S(a/q).
```

Finally $`(p_M)_*p_M^*=d_M`$ and the projective index in the definition of $`T_q`$ is $`d_M\Psi(M)`$. Using (8), (10) and $`w_N^2=1`$ gives
```math
\begin{aligned}
 T_q(a)
   &=\frac{w^2 d_M}{\Psi(M)}\,w_N\varphi_*\beta_*Z_M(e_a^\circ)\\
   &=\frac{w^2 q d_N}{\Psi(M)}\,S(a/q)\,\mathfrak z_E ,
 \end{aligned}
```
since $`d_M=(q-1)d_N`$. This proves (1).

At least one symbol in (1) is nonzero. In fact choose
$`\gamma=\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)\in\Gamma_0(N)`$
with $`S(\gamma\infty)\ne0`$, using the nonzero period functional on absolute cycles and the surjection from the modular group of this level to the homology of the compact curve. Then $`C\ne0`$. Dirichlet's theorem supplies infinitely many primes $`q=Cm+D`$ outside $`6N`$ with $`m`$ integral. Since $`S(m)=S(0)=0`$, invariance of the differential gives
```math
S((Am+B)/q)=S(\gamma\infty)+S(m)=S(\gamma\infty).
```
Every linear combination of the centered classes is thus the same linear combination of the rational plus modular symbols times a single nonzero class. The analytic calculation in [`symbol-regulator.md`](symbol-regulator.md) evaluates its period in the normalization (2),
```math
\rho_E(\mathfrak z_E)
                 =-\frac{N c_\varphi}{\phi(N)}
                          \frac{L(E,2)\Omega_E}{\pi}.
```
This calculation by itself gives no value for the higher derivative at 1 in terms of the height determinant.

## Appendix. The determinant tower before the inverse Tate twist

This appendix describes a raw norm system lifting the same class. It gives the motivic normalization at the bottom of the étale construction in (16) of [`symbols.md`](symbols.md). We take a prime $`\ell\nmid 6N`$. We use neither the dual exponential nor any higher reciprocity formula in this appendix.

Let $`R`$ be the order-$`N`$ mark on $`Y_1(N)`$. Choose fixed smoothing integers $`c,d>1`$ congruent to 1 modulo $`N`$ and prime to $`6N\ell`$, and put $`D_0=(c^2-1)(d^2-1)`$. At level zero use the symbol of $`{}_c g(uR),{}_d g(vR)`$. For $`j\ge1`$, let $`F_j=\mathbb Q(\mu_{\ell^j})`$ and choose compatible primitive roots $`\zeta_j`$ with $`\zeta_{j+1}^{\ell}=\zeta_j`$. On the marked curve over $`F_j`$ take the trace from the finite cover with labels
```math
\ell^jP=uR,\quad \ell^jQ=vR,\qquad
       e_{N\ell^j}(P,Q)=\zeta_j
```
of $`\{{}_c g(P),{}_d g(Q)\}`$. In both cases pass to the unmarked curve by $`d_N^{-1}(p_N)_*`$, and divide by $`D_0`$. Call the resulting classes $`C_j[u:v]`$ in the motivic cohomology of the open curve. In particular $`C_0[u:v]=Z_N[u:v]`$. At higher levels this notation refers to the chosen edge expression. No factorization through absolute Manin homology at higher levels is needed.

The $`N`$-parts of $`P,Q`$ are collinear. Since $`\ell\nmid N`$, the determinant condition of having exact order $`\ell^j`$ says precisely that the $`\ell`$-parts form a basis. On those parts the above pairing is the usual level-$`\ell^j`$ pairing raised to $`N`$. At every step above the first all division lifts of a basis remain bases. The determinant maps to the previous determinant by the $`\ell`$-th power. Thus field trace from $`F_{j+1}`$ to $`F_j`$ runs over exactly the lifts of the determinant, and over each old pair the two division sets form a Cartesian product. Bilinearity and Siegel distribution give
```math
{\rm cor}_{F_{j+1}/F_j} C_{j+1}[u:v]=C_j[u:v]
               \qquad(j\ge1).                                    \tag{11}
```

For the first trace the two unrestricted division sets give $`C_0`$. Subtract the tuples whose $`\ell`$-parts both belong to a common line $`I\subset A[\ell]`$, summing over the $`\ell+1`$ lines, and add back $`\ell`$ copies of the pair with both $`\ell`$-parts zero. For each line the sum over its two independent translation indices is the product on $`A/I`$ at the image of $`\ell^{-1}R`$, with the inverse modulo $`N`$. This follows by the same isogeny distribution as in (3). Thus the sum over the lines is $`T_\ell C_0`$ on the unmarked curve. The added-back pair is unchanged by diamond averaging. It follows that
```math
{\rm cor}_{F_1/\mathbb Q} C_1[u:v]
                  =(1-T_\ell+\ell)Z_N[u:v].                       \tag{12}
```
In particular the trace multiplier on the elliptic component of a closed edge expression is $`1-a_\ell+\ell=\#E(\mathbb F_\ell)`$. The coefficient in (12) is for the ordinary cup, before inserting any inverse-root factor.

For the arithmetic realization on the open curve take the geometric-degree-one Hochschild–Serre edge of the étale cup. It exists on all classes since geometric degree two of the affine curve vanishes. Project by the relative map dual to pullback along a parametrization sending all cusps to zero. To get this map translate $`\varphi`$ by $`-\varphi(\infty)`$, multiply by a common order of the cusp differences from Manin–Drinfeld, then divide the induced map by that fixed order. On compact symbols this agrees with ordinary elliptic pushforward. The projected classes have coefficients in $`H^1(F_j,V_\ell E(1))`$. For a fixed rational edge expression $`x`$ with zero boundary and $`\lambda(x)\ne0`$, write $`b_j(x)`$ for these projections. Then
```math
\begin{aligned}
 {\rm cor}_{F_{j+1}/F_j} b_{j+1}(x)&=b_j(x)\quad(j\ge1),\\
 {\rm cor}_{F_1/\mathbb Q} b_1(x)
       &=\#E(\mathbb F_\ell)\lambda(x)\,r_{\rm et}(\mathfrak z_E),
 \end{aligned}
```
where $`r_{\rm et}`$ denotes the étale realization in that coefficient space. The smoothed units give integral Kummer classes and the traces are unnormalized. Thus the fixed edge coefficients, $`D_0,d_N`$ and the fixed cusp multiplier suffice to clear denominators for an integral lift of the construction. In (11) the smoothed distribution identities may be taken integrally at $`\ell`$ since the normalization ambiguity of cube roots of unity has trivial $`\ell`$-adic Kummer class. The motivic identity gives no assertion that $`r_{\rm et}(\mathfrak z_E)`$ is nonzero.

Finally replacing $`u`$ by $`-u`$ has no effect at level zero. At level $`j\ge1`$ the substitution $`P\mapsto-P`$ inverts the determinant, so the new class is the image of the old one under the cyclotomic involution $`\sigma_{-1}`$. Thus symmetrizing those two lifts preserves the raw bottom class and retains only the even component of the raw system. Multiplying by the inverse Tate basis in the cyclotomic inverse limit reverses this parity. Consequently the bottom comparison (12) alone does not compute the even central specialization of an inverse-twisted family.
