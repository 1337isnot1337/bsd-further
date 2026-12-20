# Keeping the Mellin limit while changing the regulator

Work in rank two and use the notation of the compatible-logarithms calculation. There is a choice of norm-compatible factors with a **nonzero ordinary regulator pairing against the original newform**, despite the vanishing of the untwisted projection in (9) of that calculation. The limit along the imaginary path is unchanged. Thus the regulator of the auxiliary units is not an invariant of that limit.

## 1. A pair of modular units

Choose a positive odd fundamental discriminant $`M>1`$ congruent to 1 modulo $`24N`$ with $`L(E^{M},1)\ne0`$. The density and rank hypotheses of the October and December papers give such a choice since this progression has positive squarefree density and the twist sign is positive. Alternatively assume just the availability of this one twist. Set $`\chi=\chi_M`$, $`C=NM^2`$, and denote $`L(E^M,s)`$ by $`L_\chi(s)`$. Write
```math
W(z)=\prod_{b\bmod M}\Delta(z+b/M)^{\chi(b)},\qquad
 F_\chi(z)=\frac{1}{2\pi i\,\tau(\chi)}\frac{W'(z)}{W(z)}
          =-24\sum_{n\ge1}\chi(n)\sigma_1(n)e^{2\pi i n z}.
```
On $`\Gamma_0(M^2)`$ an element with bottom row $`(c,d)`$ permutes the translations by $`b\mapsto d^2 b\bmod M`$, with common weight factor $`(cz+d)^{12}`$. This follows by moving the translation across the matrix and using $`M^2\mid c`$. Quadraticity and the zero sum of $`\chi`$ therefore make $`W`$ a modular unit. It is defined over a number field by its expansion. Gauss summation gives the derivative. Its leading coefficient at infinity is 1 since $`\sum b\chi(b)=0`$ with representatives in $`[0,M)`$ and $`\chi`$ even.

Choose a rational prime $`l\nmid C`$. Put
```math
\alpha_h=\mu(h)/h\quad(h\mid C)
```
and choose $`b_1,b_l\in\mathbb Q`$ by
```math
\sum_{h\mid C}\alpha_h+b_1+b_l=0,\qquad
 \sum_{h\mid C}(C/h)\alpha_h+b_1+l b_l=0 .
```
Let $`D>0`$ clear all denominators, and put
```math
U(z)=
 \Delta(z)^{D b_1}\Delta(lz)^{D b_l}
             \prod_{h\mid C}\Delta((C/h)z)^{D\alpha_h}.
```
The first equation makes $`U`$ a modular unit of level $`Cl`$. The second makes its Fourier expansion start with 1 at infinity.

For any two modular units define an index-normalized regulator pairing
```math
\mathcal R_f(U,W)=\frac1{\Psi(L)}
 \int_{\Gamma_0(L)\backslash\mathbb H}
   \big(\log|U|\,d\arg W-\log|W|\,d\arg U\big)
                      \wedge\overline{f(z)\,dz},
 \qquad \Psi(L)=[\mathrm{SL}_2(\mathbb Z):\Gamma_0(L)] .
```
Here $`L`$ is any common level, or one can replace $`\Gamma_0(L)`$ by any common finite-index subgroup with its own index. Then
```math
\boxed{\displaystyle
 \mathcal R_f(U,W)=
     \frac{-12i\,\tau(\chi) D C}{\Psi(C)\zeta(2)}
                         L_\chi(1)L_\chi(2)\ne0 .}                 \tag{1}
```
This is the ordinary real regulator paired with a complex differential, explaining the imaginary scalar. It is not the Néron–Tate regulator.

## 2. Proof of (1)

Let $`\mathcal E(z,s)`$ be the full level-zero-weight Eisenstein series
$`\tfrac12\sum_{(c,d)=1} y^s/|cz+d|^{2s}`$.
Write $`\mathcal E_\infty^C`$ for the sum restricted by $`C\mid c`$. Unfolding gives, initially far to the right,
```math
\int_{\Gamma_0(C)\backslash\mathbb H}
       \mathcal E_\infty^C(z,s)F_\chi(z)\overline{f(z)}\,dx\,dy
 =
 -\frac{24\Gamma(s+1)}{(4\pi)^{s+1}}\,
       \frac{L_\chi(s+1)L_\chi(s)}{\zeta^{(C)}(2s)}.                \tag{2}
```
Here $`\zeta^{(C)}`$ omits the primes of $`C`$. Indeed the Dirichlet series before multiplying by the scalar has coefficients $`a_n(f)\chi(n)\sigma_1(n)`$ at $`n^{-1-s}`$. The good-prime numerator is $`1-p^{-2s}`$, the primes of $`N`$ have no such numerator by the geometric recurrence, and the primes of $`M`$ contribute 1. The reciprocal Euler product at $`s=2`$ for the twist converges absolutely.

Use the identity
```math
\mathcal E_\infty^C(z,s)=
 \frac{\zeta(2s)}{\zeta^{(C)}(2s)}C^{-s}
          \sum_{h\mid C}\mu(h)h^{-s}\mathcal E((C/h)z,s)
```
from Möbius inversion, and the Kronecker limit formula
```math
\mathcal E(z,s)=\frac{3}{\pi(s-1)}+\mathrm{constant}
                   -\frac1{2\pi}\Theta(z)+O(s-1),\qquad
 \Theta(z)=\log|\Delta(z)|+6\log y .
```
The absence of a pole on the right of (2) implies $`\int F_\chi\bar f\,dx\,dy=0`$ on that level, since the residue of the Eisenstein series is a nonzero constant. Taking the constant coefficient in (2) gives
```math
\int_{\Gamma_0(C)\backslash\mathbb H}
       \left(\sum_{h\mid C}\alpha_h\Theta((C/h)z)\right)
                  F_\chi\bar f\,dx\,dy
       =\frac{3C}{\pi\zeta(2)}L_\chi(1)L_\chi(2).                  \tag{3}
```
The factors omitted at $`C`$ cancel. Continuation and coefficient extraction inside the integral are justified by exponential cusp decay of $`f`$ against polynomial growth.

The correction terms $`\Theta(z),\Theta(lz)`$ have zero pairing on the common level $`Cl`$. The product of each with $`F_\chi`$ is a weight-two function of level dividing $`M^2l`$, coprime to $`N>1`$. Tracing $`f`$ to $`M^2l`$ gives zero by newness and the Chinese remainder theorem. Since the exponents of $`U`$ sum to zero, replacing the corrected sum of $`\Theta`$'s by $`D^{-1}\log|U|`$ changes it just by a constant. This constant pairs to zero.

Finally $`(d\arg W)^{1,0}=\pi\tau(\chi) F_\chi(z)\,dz`$. Integration by parts makes the two terms of the regulator equal after the displayed subtraction, since $`\partial(\log|U|\log|W|)`$ pairs to zero against the conjugate cusp differential. Cusp boundary terms vanish by exponential decay. Using $`dz\wedge d\bar z=-2i\,dx\,dy`$ and (3) proves (1).

There is a field-of-definition problem with this first construction. Conjugating the roots of unity by $`b\mapsto ub`$ sends $`W`$ to $`W^{\chi(u)}`$. Thus the symbol with $`U`$ has zero Galois trace to the rational curve. We next use a pair whose two signs agree.

## 3. A rational projected symbol

For the same $`M,\chi`$, define
```math
B_{2,\chi}=M\sum_{a=1}^M\chi(a) B_2(a/M),\qquad
 B_2(x)=x^2-x+1/6,\qquad b=B_{2,\chi}/4 ,
```
```math
Z(z)=e^{2\pi i b z}\prod_{n\ge1}(1-e^{2\pi i nz})^{\chi(n)},\qquad
 F(z)=\frac{Z'(z)}{2\pi i Z(z)}
    =b-\sum_{n\ge1}\left(\sum_{d\mid n}d\chi(d)\right)e^{2\pi i nz}.
```
Take $`w=24M`$ and put $`V=Z^w`$. This is a product of classical Siegel units. Indeed multiply $`g_{(a/M,0)}(Mz)^{w\chi(a)}`$ for one representative of each pair of units $`\pm a\bmod M`$. The product formula for a Siegel unit gives exactly $`V`$, since the two factors for the residue pair have exponents $`n\equiv\pm a\bmod M`$, and the Bernoulli powers sum to $`wb`$. The chosen power kills the Siegel multipliers and integral shifts of the argument in its level vector. For $`\gamma\in\Gamma_0(M)`$, conjugating by the dilation $`M`$ and applying the transformation rule gives
```math
V(\gamma z)=V(z)^{\chi(d_\gamma)}.                 \tag{4}
```
In particular $`F`$ has weight two and character $`\chi`$.

The unit is defined over the cyclotomic field on $`X_1(M)`$. Its expansion at the standard marked cusp has rational coefficients. A cyclotomic automorphism taking the mark $`\zeta_M`$ to $`\zeta_M^u`$ moves this cusp by the corresponding diamond operation. On that cusp the transformed function has the original rational expansion. Thus (4) and the expansion principle give $`V^\sigma=V^{\chi(u)}`$ (the reciprocal diamond convention gives the same sign). The same holds after the rational degeneracy $`z\mapsto Nz`$ from level $`NM`$, since $`(M,N)=1`$. Consequently the **pair** of units $`V(Nz),V(z)`$ gives a symbol fixed both by the relevant diamond actions and by cyclotomic conjugation. One can always use normalized transfers with rational coefficients to the modular curve over $`\mathbb Q`$, followed by pushforward under a modular parametrization. The possible boundary at cusps is harmless for testing against the holomorphic cusp differential.

With precisely the convention of (1), we obtain
```math
\boxed{\displaystyle
 \mathcal R_f(V(N\,\cdot),V)
   =-\frac{i w^2 N M^2}{8\pi^2\tau(\chi)\Psi(NM)}
                            L(E,2)L_\chi(1).}                      \tag{5}
```
In particular the pairing with the rational elliptic quotient is nonzero. The $`\Psi(NM)`$ factor is valid because the *integrand* descends to $`\Gamma_0(NM)`$, as both characters are equal and quadratic.

### Proof

For $`\Re s>1`$ put
```math
A_\chi(z,s)=\frac12\sum_{(c,d)\ne(0,0),\,M\mid c}
                  \frac{\chi(d)y^s}{|cz+d|^{2s}} .
```
Let $`P(z,s)`$ denote the primitive sum restricted to $`NM\mid c`$. Möbius inversion gives
```math
L^{(N)}(2s,\chi)P(z,s)=N^{-s}\sum_{h\mid N}
        \mu(h)\chi(h)h^{-s} A_\chi((N/h)z,s),
```
with the factors at $`N`$ omitted on the left. Pair against $`F\bar f`$. The terms $`h>1`$ vanish by newness, as their products with $`F`$ have trivial character and lower level. Unfolding $`P`$ gives a scalar $`-\Gamma(s+1)/(4\pi)^{s+1}`$ times
```math
\sum_{n\ge1}\frac{a_n(f)}{n^{s+1}}\sum_{d\mid n}d\chi(d)
    =\frac{L(E,s+1)L(E^M,s)}{L^{(N)}(2s,\chi)} .
```
At a good prime outside $`M`$ the generating-function numerator is $`1-\chi(p)p^{-2s}`$. At $`p\mid M`$ only the local factor of $`E`$ at $`s+1`$ remains, and at $`p\mid N`$ there is no numerator by the geometric recurrence. Thus
```math
\int_{\Gamma_0(NM)\backslash\mathbb H}
             A_\chi(Nz,s) F(z)\overline{f(z)}\,dx\,dy
  =-\frac{N^s\Gamma(s+1)}{(4\pi)^{s+1}}L(E,s+1)L(E^M,s).           \tag{6}
```

The nonprincipal Eisenstein series is regular at 1 and gives
```math
A_\chi(z,1)=-\frac{2\pi\tau(\chi)}{M^2}\log|Z(z)|.
```
In detail, the $`c=0`$ row gives $`L(2,\chi)y`$, and the other rows have no constant term. For $`c=Mv>0`$ the nonzero frequency $`n`$ requires $`v\mid n`$ and contributes the Gauss factor $`v\tau(\chi)\chi(n/v)`$ times $`\pi e^{-2\pi|n|y}/(Mv)^2`$. This is the Fourier expansion of the logarithm as stated. The constant matches by the ordinary Fourier series of $`B_2`$, which gives $`L(2,\chi)=\pi^2\tau(\chi) B_{2,\chi}/M^2`$. The expansion follows by Poisson summation first for $`\Re s>1`$ and continuation, or by taking the limit from the right in the nonconstant Fourier terms with exponential decay. Substituting in (6) and using the same integration by parts as for (1) proves (5).

The formula computes a nonzero regulator functional on symbols of the open curve. If a class on the compact curve is wanted, one may first push forward the symbol along the parametrization to $`E`$, where its residues are supported on the finitely many images of cusps. These images differ by torsion. Over a finite normal field splitting them, for each $`P\ne O`$ choose a function of divisor $`n_P(P)-n_P(O)`$ with $`n_P P=O`$. Subtract the symbol of the residue at $`P`$ and this function, divided by $`n_P`$. It cancels that residue. The product formula for tame symbols cancels the last residue at $`O`$. If necessary choose the parametrization carrying the cusp at infinity to $`O`$ first. Such constants paired with functions do not change the regulator tested against a holomorphic differential, by integration by parts. Normalized transfer descends the corrected class to $`\mathbb Q`$. This argument uses localization and transfer for rational $`K_2`$, with the same sign convention for residues as in the compatible-logarithms note.

## 4. Varying the pairing at fixed analytic limit

For this section take the prime $`l`$ outside $`MN`$ with $`l\equiv1\bmod M`$. Define
```math
U_0(z)=V(Nz)/V(z)^N,\qquad
       W_0(z)=V(z)^l/V(lz).
```
Both have leading term 1 and order zero at infinity. The pairing of $`V(z)`$ against $`W_0`$ vanishes by trace of $`f`$ to $`Ml`$, as $`N>1`$ is coprime to this level. The normalized trace of $`V(lz)`$, understood multiplicatively as a norm to the power $`1/(l+1)`$ in the rationalized group of units, is $`V(z)`$. Indeed, taking the product of the translates
```math
V(lz)\prod_{j=0}^{l-1}V((z+j)/l)=V(z)^{l+1}       \tag{7}
```
follows directly from the product expansion and $`\chi(l)=1`$. The leading root of unity from the translations is 1 since $`wb`$ is integral and $`l`$ is odd. This is the ordinary $`l+1`$ coset calculation for the one-sided level increase. The extra character in (4) causes no change on the subgroup with $`\chi(d_\gamma)=1`$, since $`l\equiv1\bmod M`$. Integration and trace on any common cover give
```math
\mathcal R_f(U_0,W_0)=(l-1)\mathcal R_f(V(N\,\cdot),V).        \tag{8}
```

Choose distinct primes $`p,q`$ outside $`MNl`$ with $`p,q\equiv1\bmod M`$. In the compatible-logarithms construction take $`a=Ml`$. Intersect all groups there with the kernel of the diamond character $`\chi`$ on $`\Gamma_0(M)`$, so that all the individual units are invariant. This does not change the degrees at $`p,q`$, since elementary unipotents for the prescribed cosets can be chosen trivial modulo $`M`$. Write $`S_p=S_{p,Np^i},S_q=S_{q,Nq^j}`$ for those Mellin units. For any fixed integers $`x,y`$ replace them by
```math
\widetilde S_p=S_p\left(\frac{U_0(p^i z)^p}{U_0(p^{i-1}z)}\right)^x,\qquad
 \widetilde S_q=S_q\left(\frac{W_0(q^j z)^q}{W_0(q^{j-1}z)}\right)^y.  \tag{9}
```

**Norm calculation.** For $`B=U_0`$ or $`W_0`$ and $`t=p`$ or $`q`$, (7) holds with $`t,B`$ in place of $`l,V`$. For the dilates in $`B`$, multiplication by $`N`$ or $`l`$ permutes the residues in the product. At a step of degree $`t^2`$ above the first, the normalized coset calculation of the compatible-logarithms note uses the $`t`$ translates in (7) with the $`j=0`$ term omitted, each repeated $`t`$ times. More explicitly the norm of $`B(t^{n+1}z)`$ is
```math
\left(B(t^n z)^{t+1}/B(t^{n-1}z)\right)^t .
```
The integral matrices factored out at each translation are in the kernel of the character, because the original lower-left entries are divisible by $`MNl`$ after removing the tower powers, and the transformed bottom-right entries agree up to powers of $`t`$ modulo $`M`$. At the first step all $`t+1`$ translates occur, each repeated $`t`$ times. Thus the factors in parentheses in (9) have norm equal to the previous factor to the power $`t^2`$, and normalized first trace $`B^{t-1}`$. This proves the same averaging identity as before.

**Limit calculation.** Neither added unit contributes to the limit on the imaginary axis. For $`B=U_0,W_0`$, the logarithmic primitive of $`B(t^n z)`$ based at $`z_\ast=i/\sqrt N`$ tends to zero exponentially for fixed $`z`$ in the upper half-plane. Near infinity this follows from the expansion with leading coefficient 1. Along $`z=iv`$, $`v>0`$, the cusp expansion at zero and the expansion at infinity give the uniform estimate
```math
\big|\log B(it^n v)-\log B(it^n/\sqrt N)\big|
 \ll_B (1+1/(t^n v))e^{-c_B t^n v}+O_{B,N}(e^{-c_{B,N}t^n}),
```
where the branch is real on the imaginary axis. Cusp decay of $`f`$ and the same estimate as in (5) of the compatible-logarithms calculation show that the modified degree-two integrals still converge to $`C_E`$ with an exponentially small error in $`\sqrt{\min(p^i,q^j)}`$ for fixed $`x,y`$.

**Regulator calculation.** In the pairing of the modified units, the contribution of $`S_p,S_q`$ is zero by the projection to powers of a common unit. The two cross terms vanish by the diamond involution, since only one factor changes sign in logarithmic coordinates. Such an involution on the double cover exists by prescribing the diagonal entries modulo $`M`$ and completing to a determinant-one integral matrix at the given level. For example take an integer $`d`$ prime to the level with $`\chi(d)=-1`$, an inverse $`u`$ modulo the square of the level, and a matrix with diagonal $`u,d`$, lower-left equal to the level, and upper-right $`(ud-1)`$ divided by the level. It normalizes the subgroup imposing the character kernel. For the last term the two separate trace calculations apply, since at each step the other factor is pulled back from below. Equations (5) and (8) give exactly
```math
\boxed{\displaystyle
 \mathcal R_f(\widetilde S_p,\widetilde S_q)=
 -xy (p-1)(q-1)(l-1)
 \frac{i w^2 N M^2}{8\pi^2\tau(\chi)\Psi(NM)}
                         L(E,2)L(E^M,1).}                          \tag{10}
```

This provides infinitely many distinct values of the ordinary regulator, including zero, with the same analytic limit and the same normalized norm laws. The two changes in (9) concern auxiliary units, with no modification of $`E`$, the path, its differential, or the original height matrix. In particular any proposed direct comparison using only the value of this regulator must specify additional arithmetic information selecting or normalizing the units. The calculation does not rule out a comparison using a distinguished construction.

## 5. Checks

A second calculation of (5) gave the same constant, including the character Gauss factor and the index. For a nonsplit auxiliary $`l`$, the corrected second unit in (8) would give the factor $`(l^2-\chi(l))/(l+1)`$ by the character-weighted Hecke trace. Only the split case is needed above.

The program [`trace-check.cc`](../checks/trace-check.cc) checks logarithms of absolute values at $`z=5/17+3i/19`$, using $`N=389`$, auxiliary multiplier 5, ordinary tower primes 2, 3, 7 and the character of discriminant 5 at tower prime 11. It tests the first two coset averages and a Siegel product identity by modular reduction and Fourier expansion in 100-digit arithmetic. The largest observed error divided by $`1+|\text{target}|`$ was less than $`1.3\cdot 10^{-84}`$. These tests require no nonvanishing for the chosen twist. They do not check the branches of complex logarithms, the integral (5), or the strong BSD comparison.
