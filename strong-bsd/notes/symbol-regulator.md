# Modular symbols as regulators on one fixed elliptic curve

Let $`E/\mathbb Q`$ have positive analytic rank $`r`$, conductor $`N`$, normalized newform $`f`$, full real period $`\Omega_E`$, and minimal differential $`\omega_E`$. Recall the rational plus modular symbol
```math
S(x)=\frac{1}{\Omega_E}\Re\!\left(2\pi i\int_{i\infty}^x f(z)\,dz\right).
```
Write the real regulator pairing of a rational symbol on $`E`$ as
```math
\rho_E(\{u,v\})=
 \int_{E(\mathbb C)}
       \big(\log|u|\,d\arg v-\log|v|\,d\arg u\big)
                      \wedge\overline{\omega_E}.
```
Extend this convention linearly, using the usual compatibility with transfer. No $`2\pi i`$ is divided out of the displayed integral. The symbols below are rationalized, including the corrections at cusps. We make no claim of integrality on a model over the integers.

**Result.** For each prime $`q\nmid6N`$ and $`a\in\mathbb F_q^\times`$ there are explicit classes $`B_q(a)`$ on this same elliptic curve, given by transfers of products of Siegel units, with
```math
\boxed{\displaystyle \rho_E(B_q(a))
                    =\frac{L(E,2)\Omega_E}{\pi}\,S(a/q).}          \tag{1}
```
The normalization is independent of $`q`$. Thus the real leading coefficient and the finite modular-symbol moments can be studied using the same finite lists of regulator values. This is a calculation of real regulators. Equality of regulator values does not imply equality of motivic or étale classes. No general injectivity hypothesis on the regulator is used.

## 1. Finite construction

Put $`G=\mathbb F_q^\times/\{\pm1\}`$, $`h=(q-1)/2`$, $`w=24q`$. For $`b\in G`$ write
```math
u_b(z)=g_{(b/q,0)}(qz)^w
       =\left(e^{2\pi iz\,q B_2(b/q)/2}
              \prod_{n\ge1,\ n\equiv\pm b\bmod q}(1-e^{2\pi inz})\right)^w ,
```
using representatives $`1\le b\le q-1`$. This does not depend on the sign chosen. With the notation of the preceding calculation, these units have rational Fourier expansions and transform under $`\Gamma_0(q)`$ by $`b\mapsto b d_\gamma^{-1}`$. In particular on $`X_1(Nq)`$ both $`u_b(z)`$ and $`u_b(Nz)`$ are defined. Galois acts on the two index sets by the same permutation from multiplication by a unit, using the marked cusp or the Siegel transformation formula.

Use additive notation for rational $`K_2`$ symbols, and set
```math
\Xi_q(a)=\sum_{b\in G}\{u_b(Nz),u_{b/a}(z)\},\qquad
 \Xi_q^\circ(a)=\Xi_q(a)-\frac1h\sum_{a'\in G}\Xi_q(a').
```
The sums are invariant under both simultaneous index actions. Take the pushforward of $`\Xi_q^\circ(a)`$ to $`E`$ via the degeneracy to $`X_0(N)`$ and a fixed modular parametrization $`\varphi`$, with
```math
\varphi^\ast\omega_E=2\pi i\,c_\varphi f(z)\,dz .
```
Descend by normalized field transfer if working over a cyclotomic field. Correct any remaining residues at images of cusps using the torsion-divisor construction after (6) of the perturbation note. These corrections have zero real regulator pairing. Denote by $`T_q(a)`$ the result divided by the index $`[\mathrm{PSL}_2(\mathbb Z):\overline{\Gamma_1(Nq)}]`$, where the bar means the image in the projective group. Division by the index uses the same normalization as $`\mathcal R_f`$. Define
```math
B_q(a)= -\frac{2\Psi(Nq)}{c_\varphi w^2 Nq}\,T_q(a),
 \qquad \Psi(L)=[\mathrm{SL}_2(\mathbb Z):\Gamma_0(L)].
```
These operations refer to the rationalized group of unramified $`K_2`$ symbols on the smooth projective curve. Choices of residue corrections do not affect (1).

## 2. The character computation

Let $`\chi`$ be a nontrivial character of $`G`$, regarded as a primitive even Dirichlet character modulo $`q`$. It need not be quadratic. Put
```math
\mathcal Z_\chi=\frac1w\sum_{b\in G}\chi(b)\log|u_b|,\qquad
 F_\chi(z)=\frac1{2\pi i w}\sum_{b\in G}\chi(b)\frac{u'_b(z)}{u_b(z)}
      =\frac{B_{2,\chi}}4
        -\sum_{n\ge1}\left(\sum_{d\mid n}d\chi(d)\right)e^{2\pi inz}.
```
They have character $`\chi`$ in weights zero and two respectively. In particular $`\partial\mathcal Z_\chi=\pi i F_\chi(z)\,dz`$. The coefficients here are complex-linear combinations of logarithms, with no conjugation of the character when taking the $`(1,0)`$-part.

The Eisenstein sum $`A_\chi`$ of the perturbation note now has character $`\bar\chi`$, and
```math
A_\chi(z,1)=-\frac{2\pi\tau(\chi)}{q^2}\mathcal Z_{\bar\chi}(z).
```
Indeed the nonzero frequency $`n`$ at $`c=qv`$ has the Gauss factor $`v\tau(\chi)\bar\chi(n/v)`$ when $`v\mid n`$. The constant agrees by $`L(2,\chi)=\pi^2\tau(\chi) B_{2,\bar\chi}/q^2`$. Equation (6) there holds with the Dirichlet twist $`f\otimes\chi`$. The character of the product is still trivial. The local series for the twist uses $`\chi(p)`$ at the same good primes as the imprimitive Dirichlet function $`L^{(N)}(2s,\chi)`$, which cancels. Consequently
```math
\int_{\Gamma_0(Nq)\backslash\mathbb H}
       \mathcal Z_{\bar\chi}(Nz) F_\chi(z)\overline{f(z)}\,dx\,dy
       =\frac{Nq^2}{32\pi^3\tau(\chi)}
                        L(E,2)L(f\otimes\chi,1).
```

Now apply the $`\bar\chi`$-weighted sum in $`a`$ to $`\Xi_q^\circ(a)`$. The summand indexed by $`b,c=b/a`$ has coefficient $`\bar\chi(b)\chi(c)`$. With the integration-by-parts convention of the perturbation note the formula becomes
```math
\sum_{a\in G}\bar\chi(a)\mathcal R_f(\Xi_q^\circ(a))
     =-\frac{i w^2 Nq^2}{8\pi^2\tau(\chi)\Psi(Nq)}
                         L(E,2)L(f\otimes\chi,1).                  \tag{2}
```
On the other hand the ordinary Gauss identity for modular symbols gives
```math
2\sum_{a\in G}\bar\chi(a)S(a/q)
    = \frac{\tau(\bar\chi)}{\Omega_E}L(f\otimes\chi,1).             \tag{3}
```
The factor 2 is necessary since $`G`$ indexes sign pairs. The $`\chi=1`$ transform vanishes on both sides being compared. On the class side this follows by mean subtraction. On the modular-symbol side the sum over nonzero residues is $`(a_q-2)L(E,1)/\Omega_E=0`$, by the Hecke relation and positive rank.

Using $`\tau(\chi)\tau(\bar\chi)=q`$ and Fourier inversion on $`G`$ in (2) and (3) therefore gives
```math
\mathcal R_f(\Xi_q^\circ(a))
    =-\frac{i w^2 Nq}{4\pi^2\Psi(Nq)} L(E,2)\Omega_E S(a/q).
```
The pullback of $`\overline{\omega_E}`$ contributes $`-2\pi i c_\varphi`$ on passing to $`\rho_E(T_q(a))`$. The resulting coefficient is $`-c_\varphi w^2 Nq/(2\pi\Psi(Nq))`$ times $`L(E,2)\Omega_E S(a/q)`$. This proves (1).

## 3. The real extraction and the residue exponents

Let $`\mathscr B`$ be the rational span of all these classes, modulo the kernel of $`\rho_E`$ on that span. There is a distinguished vector $`B_\circ`$ in this quotient, normalized by
```math
\rho_E(B_\circ)=L(E,2)\Omega_E/\pi .
```
Indeed choose any $`q,a`$ with $`S(a/q)\ne0`$ and divide $`B_q(a)`$ by that rational number. Such a choice exists by the first additive Fourier coefficient estimate of the modular-symbol note, since $`a_1(f)=1`$. Equation (1) implies
```math
B_q(a)=S(a/q) B_\circ
                  \qquad\text{in }\mathscr B.                     \tag{4}
```
In this quotient the equality is immediate. A statement in rational motivic cohomology requires a separate argument using Hecke and Manin relations.

For the archimedean side put $`Q=\sqrt N/(2\pi)`$ and use
```math
W_r(x)=\frac1{r!}\int_x^\infty e^{-u}\log^r(u/x)\,du,\qquad
 K_q(a)=4\sum_{m\ge1} W_r(m/Q)\cos(2\pi ma/q).
```
Take both signs in summing over $`a\in\mathbb F_q^\times`$. Then, in the one-dimensional real space $`\mathscr B\otimes\mathbb R`$,
```math
\begin{aligned}
 B_q^{\rm an}&=\frac1q\sum_{a\in\mathbb F_q^\times}K_q(a) B_q(a),\\
 B_q^{\rm an}&=\left(\frac{C_E}{\Omega_E}
                   +O_{E,r,\epsilon}(q^{-1/4+\epsilon})\right)B_\circ ,\\
 \rho_E(B_q^{\rm an})&=\frac{L(E,2)}\pi C_E+
                                  O_{E,r,\epsilon}(q^{-1/4+\epsilon}).
 \end{aligned}                                                      \tag{5}
```
This follows by (1) and the additive Fourier estimate and Mellin inversion in [`symbols.md`](symbols.md). The sine terms vanish by evenness. For rational classes at finite stages, truncate the kernel at $`m\le\lceil(\log q)^2\rceil`$ and approximate each resulting $`K_q(a)`$ by a rational to within $`1/q`$. The exponential tail and $`S(a/q)\ll_E\log q`$ give an additional error $`O_E(q^{-1}\log q)`$.

For the finite side take a fixed $`D_E>0`$ clearing all the rational plus symbols. For any exponent homomorphism $`\lambda:\mathbb F_q^\times\to\mathbb Z/m`$, the same list, now in the lattice $`\mathbb Z B_\circ`$ modulo $`m`$, gives
```math
\sum_{a\in\mathbb F_q^\times} \lambda(a)^r D_E B_q(a)
   =\left(\sum_{a\in\mathbb F_q^\times}
                    \lambda(a)^r D_E S(a/q)\right)B_\circ .        \tag{6}
```
This lattice is a lattice of regulator values. No claim about an integral $`K`$-group follows from the clearing of $`S`$ alone.

The desired value in (5) is $`\frac{L(E,2)}{\pi}\Omega_E\operatorname{Reg}_E\#\mathrm{Ш}(E)\prod c_p/|E(\mathbb Q)_{\rm tors}|^2`$. The operations in (5) and (6) differ. Their use of identical underlying classes is not a comparison of the two operations. An ordinary rational $`K_2`$ symbol has a Tate twist in its étale realization relative to the central Kato class, and removing that twist in an Iwasawa family requires an additional construction.
