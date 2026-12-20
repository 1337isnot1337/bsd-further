# A relative calculation with nontrivial Sha

The comparison of §6 in [`relative.md`](relative.md) concerns two unramified quadratic twists with equal positive rank. Here is an example in which the two Tate–Shafarevich groups have different orders, calculated independently of the leading coefficients. It works over a global function field. The mechanism that makes it work is an integral Frobenius endomorphism on a single finite-rank module.

I use the classical theory of Jacobians, the Weil polynomial of a curve, Tate modules over finite fields, Kummer theory in flat cohomology, Lang's theorem, and the Néron model interpretation of everywhere locally soluble torsors. The arithmetic calculation does not invoke a BSD or Artin–Tate formula.

## 1. The pair

Let $`k=\mathbb F_{19}`$, $`q=19`$, and
```math
f=x(x-1),\quad g=(x-2)(x-4),\quad h=(x-5)(x-14).
```
Take the smooth projective models
```math
A:y^2=fg,\qquad B:y^2=fh,\qquad H:y^2=gh,
 \qquad C:\ u^2=fg,\quad v^2=fh.
```
There are two points at infinity on each elliptic quotient, and four on $`C`$, all rational. Fix one point at infinity on each quotient as origin. Let $`K=k(C)`$, $`J=\operatorname{Jac}(C)`$.

At $`z=3x/(2x+1)`$ one has
```math
f(z)h(z)=12 f(x)g(x)/(2x+1)^4 .
```
Since 12 is nonsquare, the elliptic curves $`A,B`$ are quadratic twists. A change in the chosen rational origin is absorbed by a translation on the Jacobian. The corresponding quadratic extension of $`K`$ is the constant extension to $`\mathbb F_{19^2}`$, unramified at every place.

The point counts over $`k`$ are respectively $`16,24,28`$. They follow by summing $`1+\chi(F(x))`$ over $`0\le x<19`$ for $`F=fg,fh,gh`$ and adding two. Thus the traces are $`4,-4,-8`$. The degree-four map $`C\to\mathbb P^1`$ has six branch points, each with two points of ramification index two, so $`g(C)=3`$. The three nontrivial character quotients are $`A,B,H`$, the last given by $`uv/f`$. Pullback gives an isogeny
```math
A\times B\times H\longrightarrow J.
```
Indeed the three elliptic images have distinct sign characters, and their total dimension is three. The pushforwards composed with pullback give multiplication by 2 on their own factors and zero on the others. In particular the isogeny has kernel killed by 2. In calculations at 2 we keep the integral lattice of $`J`$ itself.

## 2. The full point lattices

Write $`U=A`$ or $`B`$ and $`a=4`$ or $`-4`$, respectively. Properness and the universal property of the Jacobian give
```math
U(K)=U(k)\oplus\operatorname{Hom}_k(J,U).
```
Let $`\pi:C\to U`$ be the quotient of degree two. Its pullback $`\pi^*:U\to J`$ is injective. Indeed its kernel is killed by two, and a nonzero geometric point of the kernel would give an étale double cover of $`U`$ through which $`\pi`$ factors. This contradicts ramification, since the two degrees are the same. By duality $`\pi_*`$ thus has connected kernel. This kernel is isogenous to the other two factors, neither of which admits a nonzero map to $`U`$ over $`k`$ since their traces differ from $`a`$. Consequently the integral lattice of homomorphisms is exactly
```math
\operatorname{Hom}_k(J,U)=\operatorname{End}_k(U)\pi_*.
```

Both curves are ordinary. Their Frobenius discriminant is $`a^2-4q=-60`$. The four rational roots of the quartic give all of the two-torsion by differences of branch points. Hence Frobenius minus one factors through multiplication by two. Its half is an endomorphism with order discriminant $`-15`$, the field discriminant, so the endomorphism ring is the full order of $`\mathbb Q(\sqrt{-15})`$.

For a map $`C\to U`$ the canonical quadratic height in degree units for $`[O]`$ is its degree, by pullback and the multiplication law. Thus the full Poincaré pairing on the free group is $`2\operatorname{Tr}(x\bar y)`$ on this order, since $`\pi`$ has degree two. The Gram matrix in the basis $`1,(1+\sqrt{-15})/2`$ is
```math
\begin{pmatrix}4&2\\2&16\end{pmatrix}.
```
The rank is two, its determinant is 60, the regulator is $`60(\log q)^2`$, and the two torsion orders are $`t_A=16,t_B=24`$.

## 3. The arithmetic determinant

Here is the integral calculation. Let $`T`$ be a finite free unimodular $`\mathbb Z_\ell`$-lattice with symmetric form and isometry $`F`$. Assume the eigenvalue 1 is semisimple and $`M=\ker(1-F)`$ has nondegenerate form. Put $`W=M^\perp\cap T`$. Write $`\det'(1-F)`$ for the determinant on the rational orthogonal complement. Then
```math
v_\ell(\det'(1-F))=v_\ell(\det M)
       +\operatorname{length}_{\mathbb Z_\ell}\bigl(\operatorname{coker}(1-F)_{\rm tors}\bigr).       \tag{1}
```
Here $`\det M`$ means the Gram determinant. Indeed $`M`$ is primitive, so unimodularity makes restriction $`T\to M^*`$ surjective. Its kernel is $`W`$, and $`T/(M+W)\simeq M^*/M`$. Under $`1-F`$ this quotient is isomorphic to $`(1-F)T/(1-F)W`$. The torsion cokernel is $`W/(1-F)T`$. Multiplication of the two indices gives (1), including at $`\ell=2`$.

Apply this for $`\ell\ne19`$ with
```math
T=\operatorname{Hom}(T_\ell J,T_\ell U),\qquad
 F(X)=F_U X F_J^{-1}.
```
The form is $`\operatorname{Tr}(X Y^\dagger)`$ using the polarization adjoints. In symplectic bases it pairs the matrix units up to signs and permutation, hence is unimodular. The Frobenius similitudes have the same multiplier, so $`F`$ is an isometry. By the finite-field homomorphism theorem the fixed lattice is the full Hom lattice of §2 tensored with $`\mathbb Z_\ell`$. On that lattice the form is exactly the displayed height form in degree units, since $`\pi_*\pi^*=[2]`$.

To identify the torsion term, for every positive $`n`$ use the sequence with homomorphisms of finite flat group schemes in the middle
```math
0\to \operatorname{Hom}_k(J,U)/n
 \to \operatorname{Hom}_k(J[n],U[n])
 \to \mathrm{Ш}(U/K)[n]\to0 .                                           \tag{2}
```
The smooth proper group over $`C`$ is the Néron model. Its first cohomology is the everywhere locally trivial subgroup by the unramified description for a Néron model and Lang's theorem at each finite residue field. Equivalently the local integral torsors are trivial by smooth lifting, and unramified classes glue on the base curve. Apply the flat Kummer sequence on $`C`$. The constants $`U(k)/n=H^1(k,U[n])`$ split off via a rational basepoint.

Pull the multiplication cover $`[n]:J\to J`$ back along the pointed Abel–Jacobi map and push the resulting torsor out along $`J[n]\to U[n]`$. Over $`\bar k`$ this identifies $`\operatorname{Hom}(J[n],U[n])`$ with $`H^1(C_{\bar k},U[n])`$. For $`n`$ prime to the characteristic this follows from the abelian fundamental group. For $`n=p^a`$ in characteristic $`p`$, the ordinary summands over $`\bar k`$ are étale or multiplicative. For the former use the abelian pro-$`p`$ fundamental group and for the latter use $`H^1(C_{\bar k},\mu_{p^a})=J[p^a](\bar k)`$ and Cartier duality. Here $`\bar k^\times`$ is $`p`$-divisible. The pushout construction sends the restriction of a homomorphism to torsion to the Kummer class of the corresponding pointed map. Descent gives the invariants since $`H^2(k,U[n])=0`$ by finite-field cohomological dimension and the vanishing of $`H^1(\bar k,U[n])`$ from the flat Kummer sequence. This proves (2).

For $`n=\ell^j`$, $`\ell\ne19`$, the middle term of (2) is $`\ker(1-F\bmod \ell^j)`$. The exact sequence from multiplication by $`\ell^j`$ on $`T`$ identifies its quotient by the reduced fixed lattice with $`\operatorname{coker}(1-F)[\ell^j]`$. Taking large $`j`$ shows that the torsion term in (1) measures precisely $`\mathrm{Ш}(U/K)[\ell^\infty]`$.

At 19, use the prime-to-19 isogeny in §1. On the étale 19-torsion lines the three Frobenius eigenvalues are $`4,-4,-8\bmod19`$, pairwise distinct. On the multiplicative lines use the dual description. Over the perfect field the ordinary 19-torsion splits into these two parts and there are no cross homomorphisms. Thus $`\operatorname{Hom}_k(J[19],U[19])`$ has dimension two over $`\mathbb F_{19}`$. Those two dimensions are already supplied by the free point group. By (2) there is no 19-primary Sha.

## 4. The two orders and the comparison

Take the Weil polynomial of each elliptic quotient to be $`X^2-bX+q`$, $`b=4,-4,-8`$. For $`U`$ with roots $`\alpha,\bar\alpha`$, a distinct trace $`b`$ contributes
```math
\prod_{\lambda^2-b\lambda+q=0}
       (1-\alpha/\lambda)(1-\bar\alpha/\lambda)
       =(a-b)^2/q
```
to $`\det'(1-F)`$, by evaluating $`X^2-bX+q`$ at $`\alpha,\bar\alpha`$. The matching factor contributes $`(1-\alpha/\bar\alpha)(1-\bar\alpha/\alpha)=(4q-a^2)/q`$ after removing the two fixed lines. Thus
```math
q^3\det'(1-F)=60(2a)^2(a+8)^2 .
```
Equation (1) and the characteristic-prime calculation now give
```math
\#\mathrm{Ш}(A/K)=9216,\qquad \#\mathrm{Ш}(B/K)=1024 .
```
Indeed $`q`$ divides neither integer and all other prime valuations have been accounted for. In particular there are no other primary parts.

One can check the analytic side directly. The product of the two zeta functions of $`C`$ at $`\alpha q^{-s}`$ and $`\bar\alpha q^{-s}`$ is $`L(U/K,s)`$, by the closed point factors of a constant elliptic curve. Its numerator is $`\det(1-q^{1-s}F)`$ because the multiset of eigenvalues of $`J`$ is invariant under $`\lambda\mapsto q/\lambda`$. Its denominator at 1 is $`t_U^2/q`$. Consequently
```math
C_{U/K}=\frac{q(\log q)^2}{t_U^2}\det'(1-F).
```
The coefficient ratio is $`81/4`$, the same as
```math
\frac{60\cdot9216}{60\cdot1024}\left(\frac{24}{16}\right)^2 .
```
The individual coefficients also have the expected factors since every component number is one and $`\chi(C,\operatorname{Lie}U)=1-3=-2`$. The computation of Sha used only the torsion presentations and the integral complement index.

**What transfers.** The lattice identity (1) is purely algebraic. Its usefulness here comes from two further facts. The numerator of the analytic function is the characteristic polynomial of the same endomorphism, and (2) is a compatible presentation at every finite level. In the rational problem the restriction-energy norm recovers the complex determinant, and the Selmer arguments have integral presentations. An identification strong enough to use (1) for those two constructions is missing. Equality of their nullities does not determine either index in its proof.
