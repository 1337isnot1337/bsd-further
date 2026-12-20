# The pole and the regular part of one series on genus-one curves

> [Check of the counting arguments](divisor-count-audit.md). Under the stated inputs, the comparison of the two constants is equivalent to the missing BSD formula.

The finite Fourier transform of the number of roots of a section detects the curve itself. In degree at least three this removes the two signs in the pencil construction of [`marked.md`](marked.md). A single scalar series, summed over all locally soluble torsor classes of the prescribed period dividing $`m`$, carries their order in its residue and the rational point lattice in the regular part. The first calculation below is independent of elliptic RH, rank equality and finiteness of the entire group Sha. The last comparison uses those inputs and is open.

## 1. The series and its two local tests

Fix $`E/\mathbb Q`$, an integer $`m\ge3`$ and put $`A_m=\mathrm{Ш}(E)[m]`$, $`h_m=|A_m|`$. This is a finite group by finite descent. Choose one genus-one curve $`X_a`$ in each class $`a\in A_m`$ and a rational line bundle $`L_a`$ of degree $`m`$ on it. Existence follows from the degree-$`m`$ Picard torsor and Brauer reciprocity as in §5 of [`divisor-count.md`](divisor-count.md). Take $`X_0=E`$, $`L_0=\mathcal O(mO)`$.

As in §2 there, choose a rational basis of $`H^0(X_a,L_a)`$ integral and full at every good prime. At such primes use smooth proper models and line bundle extensions. The complete system embeds $`X_a`$ in $`\mathbb P^{m-1}`$ over $`\mathbb Q`$ and over every good residue field, by the degree bound. Write $`Y_a`$ for the embedded curve. At a good prime $`p`$, write $`n_p=\#E(\mathbb F_p)=\#Y_a(\mathbb F_p)`$.

The section coordinates $`s`$ and the point coordinates $`y`$ are dual. For $`P\in Y_a(\mathbb F_p)`$ let $`\ell_P`$ be its vector line. On the finite spaces put
```math
f_{a,p}(s)=\sum_P\mathbf1_{\ell_P^\perp}(s),\qquad
   g_{a,p}(y)=\sum_P\mathbf1_{\ell_P}(y).
```
The former counts the rational zeros of the section, including all $`n_p`$ points for the zero section. The latter away from zero is the indicator $`[y]\in Y_a(\mathbb F_p)`$, and $`g_{a,p}(0)=n_p`$. By character orthogonality, with the unitary Fourier transform,
```math
\widehat f_{a,p}=p^{m/2-1}g_{a,p},\qquad
      \widehat g_{a,p}=p^{1-m/2}f_{a,p}.                          \tag{1}
```
In particular the root count and the membership test are exactly dual. For $`m=2`$, coincident evaluation lines must instead be counted with their multiplicities and the two vector spaces identify by the alternating form. In that case a sum of line indicators is its own symplectic transform.

Let $`\mathcal P(t)`$ be all good primes $`\le e^t`$, and $`M=\prod_{p\in\mathcal P(t)}p`$. Use Euclidean length $`\|\cdot\|`$ in the chosen coordinates. A primitive integer vector means its coordinates have greatest common divisor one. Define the scalar series
```math
D_t(z)=\frac12\sum_{a\in A_m}
        \sum_{\substack{y\in\mathbb Z^m\ {\rm primitive}\\
                 [y\bmod p]\in Y_a(\mathbb F_p)\ (p\mid M)}}
                         \|y\|^{-z},\qquad \Re z>m.               \tag{2}
```
A vector and its negative give one projective point. The local conditions on a primitive vector are precisely the product of the second tests in (1). This keeps all primes in $`\mathcal P(t)`$, with no exceptions chosen using rational points.

## 2. Two asymptotics at the same pole

Let $`v_m=\pi^{m/2}/\Gamma(1+m/2)`$ be the volume of the unit ball. Let $`y_P`$ denote the primitive projective coordinates of $`P\in E(\mathbb Q)`$ in $`Y_0`$, and put
```math
D_{\rm rat}(z)=\sum_{P\in E(\mathbb Q)}\|y_P\|^{-z}
                               \quad(\Re z>0).
```
This converges locally uniformly there. In fact $`\log\|y_P\|=(m/2)H_E(P)+O_E(1)`$ for fixed $`m`$ and basis, by the height machine applied to $`mO`$, with $`H_E`$ the canonical logarithmic $`x`$-height. The Mordell–Weil theorem now gives convergence.

The following statements hold for each fixed choice of the data, with constants allowed to depend on them. First, $`D_t`$ continues meromorphically to $`\Re z>m-1`$, with just a simple pole at $`m`$ and residue
```math
\boxed{\displaystyle
       \rho_t=\frac{m v_m}{2\zeta(m)}\, h_m
               \prod_{p\mid M}\frac{(p-1)n_p}{p^m-1}.}           \tag{3}
```
Second, for some $`\delta,c>0`$ and all sufficiently large $`t`$,
```math
\boxed{\displaystyle
      \sup_{|z-m|\le\delta}
       \left|D_t(z)-\frac{\rho_t}{z-m}-D_{\rm rat}(z)\right|
                          \ll M^{-c}.}                            \tag{4}
```
In (4) the canceled point is interpreted by continuity. The contribution of every nontrivial torsor to the regular part in this disk is $`O(M^{-c})`$ after subtracting its own pole.

### Proof

Write $`N_t(R)`$ for the number of terms in (2) up to radius $`R`$, counting signs by the factor $`1/2`$. Define $`N_{\rm rat}`$ similarly. For each curve the number of allowed residue vectors modulo $`M`$ is
```math
K=\prod_{p\mid M}(p-1)n_p=M^{2+o(1)}
```
by Hasse and the prime number theorem. For $`R\ge M`$ we have
```math
N_t(R)=\frac{\rho_t}m R^m
      +O\left(K\left((R/M)^{m-1}+R\right)\right).                 \tag{5}
```
Indeed a fixed residue class has lattice count $`v_m(R/M)^m+O_m((R/M)^{m-1}+1)`$, by covering with cubes. Impose primitivity by summing over common divisors $`d\le R`$ prime to $`M`$ with Möbius weights. Division by $`d`$ permutes the allowed residue vectors, and the boundary errors sum as claimed since $`m\ge3`$. The main term acquires $`\zeta(m)^{-1}\prod_{p\mid M}(1-p^{-m})^{-1}`$. Extending this divisor sum costs $`O(KR/M^m)`$. This proves (5) and the continuation with (3) by partial summation. For use below, when $`R\ge M^2`$, (5) gives an error $`O(M^{3-m+o(1)}R^{m-1})`$.

For a small fixed $`b>0`$ depending only on the embeddings,
```math
N_t(R)=N_{\rm rat}(R)\qquad (1\le R\le M^b).         \tag{6}
```
To see this, take finite systems of homogeneous integral equations cutting out the curves over $`\mathbb Q`$, with maximum degree $`d_*`$. Their values on the indicated vectors are divisible by $`M`$ away from a fixed finite list of primes, since the embeddings agree with their reductions away from that list. The absolute values are $`O(R^{d_*})`$. Choose $`0<b<1/(2d_*)`$. All equations must vanish once $`M`$ is large enough. A nontrivial torsor has no rational points, and the trivial one contributes exactly the claimed set. Conversely rational points on it reduce into the curve at every good prime by properness and compatibility of the chosen lattice of sections. The same argument also works with an empty set of points on an individual nontrivial torsor.

In the intermediate range $`M^b\le R\le M^2`$, take an initial subproduct $`L`$ of the primes of $`M`$ with $`L\le R^{1/3}`$, maximal among initial subproducts. Then $`L\ge R^{1/3}e^{-t}=R^{1/3-o(1)}`$, uniformly since $`\log M\sim e^t`$. Keeping only these congruences and dropping primitivity gives
```math
N_t(R)\ll L^{2+o(1)}(R/L)^m
                  \le R^{m-(m-2)/3+o(1)}.                      \tag{7}
```
Each vector of residues of the smaller modulus still has to be nonzero at its prime factors. This is essential for the exponent 2 in the bound.

For $`\Re z>m`$, write the difference on the left of (4) as
```math
\frac{\rho_t}{m}
     +z\int_1^\infty
       \left(N_t(R)-N_{\rm rat}(R)-\frac{\rho_t}m R^m\right)
                                      R^{-z}\frac{dR}{R}.         \tag{8}
```
The added constant comes from $`z/(z-m)=1+m/(z-m)`$. We have $`\rho_t=M^{2-m+o(1)}`$. For $`|z-m|\le1/12`$, its term up to $`M^2`$ contributes $`O(M^{2-m+1/6+o(1)})`$ to the integral. The other two counting terms cancel below $`M^b`$, and in the intermediate range (7) and $`N_{\rm rat}(R)\ll(1+\log R)^{r/2}`$ give $`O(M^{-b/5})`$ for large $`t`$. Above $`M^2`$, use the error in (5) and the same bound on rational points. This gives $`O(M^{3-m-2(1-1/12)+o(1)})`$ plus a smaller term. These bounds justify continuation of (8) and prove (4) with $`\delta=1/12`$ and, for example, $`c=b/6`$.

## 3. How many derivatives can be used

Define $`u_t=2\pi/(m e^\gamma t)`$, $`J_t=\lfloor t^2\rfloor`$ and the finite expression
```math
W_t=\sum_{j=0}^{J_t}\frac{(u_t-m)^j}{j!}
      \left(\frac{d}{dz}\right)^j
        \left(D_t(z)-\frac{\rho_t}{z-m}\right)_{z=m}.
```
The expression uses only the regular Laurent coefficients at the pole. It obeys
```math
\boxed{\displaystyle
        W_t=\frac{d(e^\gamma t)^{r/2}}{\sqrt{R_E}}
                            \big(1+O_E(t^{-1})\big),}             \tag{9}
```
where $`d=|E(\mathbb Q)_{\rm tors}|`$ and $`R_E`$ is the regulator in the height convention of §2. The fixed embeddings and $`m`$ may enter the error constants.

Indeed the error from replacing the regular part by $`D_{\rm rat}`$ in this expression is $`O(M^{-c}(J_t+1)(m/\delta)^{J_t})`$ by Cauchy's bound in (4). This is $`O(M^{-c/2})`$. One could take $`J_t`$ up to a sufficiently small fixed multiple of $`\log M`$. For the remaining series the individual Taylor terms evaluated at $`u_t`$ are nonnegative, since $`\log\|y_P\|\ge0`$. The tail is bounded above by
```math
\left(\frac{m-u_t}{m-u_t/2}\right)^{J_t+1}
                                   D_{\rm rat}(u_t/2).
```
This is $`O_E(e^{-c'_m t} t^{r/2})`$ by the height comparison and Gaussian lattice count. Finally the same height comparison gives
```math
D_{\rm rat}(u_t)
       =(1+O_E(t^{-1}))\sum_{P\in E(\mathbb Q)}
                      \exp\!\left(-\frac{\pi H_E(P)}{e^\gamma t}\right),
```
and Poisson summation on the free point lattice proves (9), including torsion multiplicity. This is a finite extrapolation using (4) in a small fixed disk. It does not require convergence of the Taylor series of the regular part of $`D_t`$ all the way down to $`u_t`$.

## 4. The functional equation in the section coordinates

To impose primitivity at the primes of $`M`$, replace $`g_{a,p}(0)`$ by zero, keeping the other values unchanged. Denote this function by $`g^0_{a,p}`$. Its transform is $`p^{1-m/2} f^0_{a,p}`$ for the centered root count
```math
f^0_{a,p}(s)=f_{a,p}(s)-n_p/p .
```
This adjustment matters, since a multiple divisible by $`p`$ of a primitive vector missing the curve modulo $`p`$ would otherwise still pass the local test. Take products over $`p\mid M`$, denoted by $`g^0_{a,M}`$ and $`f^0_{a,M}`$. For $`\Re z>m`$ set
```math
F_t(z)=\frac12\sum_{a\in A_m}\sum_{s\ne0}
                              f^0_{a,M}(s)\|s\|^{-z},\qquad
        G_t(z)=\frac12\sum_{a\in A_m}\sum_{y\ne0}
                              g^0_{a,M}(y)\|y\|^{-z},
```
using all integer vectors. For $`M>1`$ we have
```math
\begin{split}
        G_t(z)&=\zeta(z)\prod_{p\mid M}(1-p^{-z})\,D_t(z),\\
        G_t^*(z)&=M^{1-m/2} F_t^*(m-z),\qquad
        H^*(z)=(M/\pi)^{z/2}\Gamma(z/2)H(z),\\
        F_t(0)&=-\tfrac12 h_m\prod_{p\mid M}n_p(1-1/p).
 \end{split}                                                       \tag{10}
```
The first identity follows by summing over contents prime to $`M`$. At each prime the Fourier transform is unchanged by multiplying its argument by a unit. Thus the unit factors in the Chinese remainder identification of additive characters have no effect. For the full theta functions, including zero, ordinary Poisson summation gives
```math
\sum_{a,y} g^0_{a,M}(y)e^{-\pi x\|y\|^2/M}
           =M^{1-m/2}x^{-m/2}
                   \sum_{a,s}f^0_{a,M}(s)e^{-\pi\|s\|^2/(Mx)} .
```
Mellin integration with $`x^{z/2}dx/(2x)`$, splitting at 1 and retaining the two constant terms, yields the second identity by meromorphic continuation. The zero coefficient of the first theta function is zero and that of the second is $`h_m\prod n_p(1-1/p)`$. The latter contributes minus that coefficient divided by $`z`$ to $`F_t^*(z)`$ at zero. Since $`\Gamma(z/2)\sim2/z`$, the last identity follows. In particular the residue in (3) is also obtained directly from this transformation, with $`m v_m=2\pi^{m/2}/\Gamma(m/2)`$.

## 5. What must still be compared

Put $`b_0=\Omega_E\prod_{p\mid N} c_p(E)(1-a_p/p)`$ and define the normalized residue
```math
\begin{split}
           U_t
            &=\frac{2\zeta(m)b_0}{m v_m}\rho_t
                       \prod_{p\mid M}\frac{p^m-1}{p(p-1)}\\
            &=-\frac{2b_0 F_t(0)}{\prod_{p\mid M}(p-1)}
              = h_m\, b_0\prod_{p\mid M}\frac{n_p}{p}.
 \end{split}                                                       \tag{11}
```
Thus $`U_t`$ uses the pole and $`W_t`$ uses the first $`1+\lfloor t^2\rfloor`$ regular coefficients of the **same** series at that pole. The powers $`(e^\gamma t)^r`$ are absent from their definitions. Using the analytic smoothed prime-product inputs of [`twists.md`](twists.md) and (9), one obtains for a smooth probability density $`\phi`$ supported in $`(1,2)`$,
```math
\lim_{T\to\infty}\int_1^2 \phi(v)
             \log\left(\frac{U_{Tv}}{\sqrt2\, W_{Tv}^2}\right)dv
       =\log\!\left(\frac{h_m\Omega_E R_E\prod_{p\mid N}c_p(E)}
                                    {d^2 C_E}\right).             \tag{12}
```
This includes rank zero. With finite Sha, strong BSD is equivalent to these limits tending to zero as $`m`$ tends to infinity through factorials. No control uniform in $`m`$ is needed for that iterated limit.

The pole is determined by the sizes of the residue curves. The regular coefficients also depend on their simultaneous embeddings. The basic Fourier equation exchanges the residue with a constant term of a centered root count. It does not equate that constant term with the square in (12). Indeed the construction up to (11) is additive in the collection of embedded curves. Adding another copy of any nonsoluble curve changes the residue, while (4) shows its effect on the regular coefficients used in (9) is negligible. An argument using (10) alone, without the fact that **every torsor class occurs exactly once**, cannot impose the needed comparison.
