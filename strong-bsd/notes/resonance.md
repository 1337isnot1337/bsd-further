# Polar lines of the two reflections

Use $`u=w+s-1,\ s'=1+2u-s`$. There are two different issues at $`u=0`$. The first is the possibility of a joint meromorphic germ. The second is whether intersections of the polar lines impose a ratio on their generic residues. The first has a negative answer under the continuation hypothesis below. For the second, even a decaying periodic scalar with just the indicated poles leaves two free amplitudes.

## 1. Propagation for a fixed angular test

Take the hypotheses and results of [`joint-continuation.md`](joint-continuation.md) §§4–6, in particular the no-local-branch condition at infinity and the exceptional primes, and the inputs for its continuation to $`\Re u>1/2`$. Fix a product $`\phi`$ of nonzero nonnegative smooth angular tests, locally constant at the finite places. No rational split direction is required here.

For each integer $`n\ge1`$ consider both lines
```math
s=(2n+1)u,\qquad s=1-(2n+1)u.                      \tag{1}
```
On $`\Re u>1/2`$ each is a genuine generic pole of $`\mathcal F_\phi(u;s)`$. Its residue in $`s`$ at fixed $`u`$ continues separately to $`\Re u>0`$ and is nonzero as a meromorphic function there.

Indeed the horizontal residue at $`s=u`$ is $`-\mathcal V_\phi R(u)`$ with the angular integral and ratio of (8)–(9) of that note. The first line in (1) is carried to $`s=u`$ by $`n`$ pairs, each consisting of the Poisson operation followed by the order operation. For the second line prepend one order operation. The residues are the horizontal residue on the transported test times the scalar factors and the transverse derivative, respectively $`+1,-1`$ for the full change of coordinate. The operations depend meromorphically on the parameters and are regular at generic points of these lines. The resulting expressions continue separately by the continuation of $`R`$ and the finite number of angular operations.

To see nonvanishing, choose a real $`0<u<1/(4n+2)`$ avoiding the isolated zeros and poles of $`R(u)`$. Such a choice exists since $`R`$ is meromorphic on the right half-plane and nonzero for large real $`u`$. For $`j=n,\ldots,1`$ the Poisson inputs have $`w=1-2ju`$, and the subsequent order inputs have $`s=1-(2j-1)u`$. The optional initial order input is $`1-(2n+1)u`$. Every one of these arguments lies in $`(1/2,1)`$. The Poisson kernels take nonzero nonnegative local tests to strictly positive functions. The order multipliers are positive and their global scalar is finite and nonzero. Thus the final angular integral is strictly positive. This evaluation only uses the continued expression for the residue. By the identity theorem it proves generic nonvanishing also in the original right half-plane.

## 2. Obstruction along the entire divisor $`u=0`$

Suppose the fixed-test function in §1 continues meromorphically to
$`\{\Re u>0\}\times\mathbb C_s`$. **There is no joint meromorphic extension through any point $`(0,s_0)`$ with finite $`s_0`$.** The hypothesis of continuation on the whole right half-plane is additional. The argument also applies to a proposed local extension required to have the indicated generic poles wherever the lines enter the neighborhood from the right.

In fact the poles on each connected line in (1) persist generically by uniqueness of continuation. Write any proposed germ near $`(0,s_0)`$ as a quotient of holomorphic functions in a polydisk with denominator $`h`$ not identically zero. This denominator must vanish along each portion of (1) inside the polydisk with $`\Re u>0`$, by density of the generic poles. If $`\Re s_0>0`$, use an open subdisk of $`s`$ with $`\Re s>0`$. At every such $`s`$,
```math
h(s/(2n+1),s)=0
```
for all large $`n`$. If $`\Re s_0\le0`$, take a subdisk with $`\Re s<1`$ and instead use $`h((1-s)/(2n+1),s)=0`$. In either case accumulation at $`u=0`$ implies $`h(\cdot,s)=0`$ identically, and variation of $`s`$ gives $`h=0`$, a contradiction.

The same proof works on a finite cover $`u=t^k`$, choosing the roots in a sector lying over the right half-plane. For a generic fixed $`s`$ even a one-variable meromorphic extension in $`u`$ through zero fails. On each line the exceptional points where it is not the local simple polar divisor with a nonzero residue are discrete. Their projections for all $`n`$ comprise a countable set, outside which the indicated slices encounter actual poles accumulating at zero. This assertion concerns the divisor $`u=0`$, and says nothing about continuation through $`\Re u=0,\ u\ne0`$.

## 3. A separate scalar formulation

Use the candidate equations in [`exceptional-step.md`](exceptional-step.md) §5. The compatible moving tests and full global equations required for this formulation remain hypotheses. Suppose
```math
\mathcal F_u(s)=\frac{\zeta(2-2s)}{\zeta(2s)}\mathcal F_u(1-s),
       \qquad \mathcal F_u(s)=\mathcal F_u(s').
```
Set
```math
M_u(s)=\prod_{j\ge0}\zeta(2s+4ju)\zeta(2s'+4ju),\qquad
    Y(u,s)=M_u(s)\mathcal F_u(s).
```
The product has normally convergent tails for $`\Re u>0`$. Its ratio under $`s\mapsto s+2u`$ is $`\zeta(2-2s)/\zeta(2s)`$, and it is invariant under $`s\mapsto s'`$. Hence $`Y`$ is $`2u`$-periodic and invariant under $`s\mapsto1-s`$.

If $`Y`$ is meromorphic on the right half-plane times $`\mathbb C_s`$ and has a genuine generic pole at $`s=0`$ or $`s=u`$, the conclusion of §2 follows directly from periodicity, using $`s=2nu`$ or $`s=(2n+1)u`$ for **all** integer $`n`$. For fixed $`s`$ with $`\Re s\ne0`$ choose large indices with the matching sign. The conclusion holds for $`\mathcal F_u(s)`$ too. On each line $`s=ku`$ the factors of $`M`$ have arguments $`(2k+4j)u`$ and $`2+(4-2k+4j)u`$. A zero slope gives $`\zeta(0)`$ or $`\zeta(2)`$, both finite and nonzero. All remaining factors are generically finite and nonzero there. Thus division by $`M`$ leaves the generic poles on these lines intact.

Write $`A(u),B(u)`$ for the generic residues in $`s`$ of $`Y`$ at $`0,u`$, respectively. These are continued along the two divisors **before** specialization in $`u`$. A common scalar depending meromorphically on $`u`$ can be removed from $`Y,A,B`$ without changing $`B/A`$. In the normalization of the exceptional-step note the two candidate residues would give
```math
\frac{B(u)}{A(u)}=\frac{\mathcal A(u)}{2\mathcal D_*(u)}
            \longrightarrow \frac{1}{d}\sqrt{\frac{bR_E}{C_E}}
                  \qquad (u\downarrow0).                          \tag{2}
```
Under the hypotheses there, the additional evaluation sought for strong BSD is $`1/\sqrt{\#\mathrm{Ш}(E)}`$. No evaluation of that value is assumed below.

## 4. Two free amplitudes and the intersections

For $`c=\pi/(2u)`$ let
```math
C_u(s,a)=c\left[\cot(c(s-a))-\cot(c(s-1+a))\right].
```
It has the two symmetries of $`Y`$, with residues $`+1,-1`$ on the translates of $`a,1-a`$ when they are distinct. Thus
```math
A(u)C_u(s,0)+B(u)C_u(s,u)                    \tag{3}
```
is a joint meromorphic family on $`\Re u>0`$ for **arbitrary** meromorphic amplitudes. For real $`u>0,\ 1/u\notin\mathbb Z`$, there are four distinct poles modulo $`2u`$ for nonzero amplitudes, and (3) decays at both imaginary ends of the cylinder. Conversely, for such $`u`$, if the only poles are simple and among these four, (3) is forced by the residues and decay, uniformly over a period. Indeed the difference is entire periodic and bounded, hence constant, with limit zero. Polynomial growth in $`|\Im s|`$ instead allows a constant because in the coordinate $`e^{\pi i s/u}`$ all nonconstant Laurent coefficients vanish by taking the radius to zero or infinity. Without such pole and growth assumptions (3) is only a model for the principal parts.

For the following local formulas assume $`A,B`$ are holomorphic at $`u_0>0`$, after removing a common scalar if necessary. Assume only the indicated simple polar lines in the relevant neighborhood, with no additional pole on $`u=u_0`$. After subtraction of their displayed principal parts the remainder is holomorphic. Indeed the transverse linear equations of the two lines are local coordinates and multiplying the difference by their product gives a holomorphic numerator divisible by each equation.

* If $`u_0=1/(2m+1)`$, $`m\ge0`$, put $`\delta=1-(2m+1)u`$. At the two crossings near $`s=0`$ and $`s=u`$ the respective singular parts are
```math
\frac{A(u)}s-\frac{B(u)}{s-\delta},\qquad
     \frac{B(u)}{s-u}-\frac{A(u)}{s-u-\delta}.
```
  On the slice $`u=u_0`$ the actual residues are $`A-B,B-A`$ evaluated there. For fixed $`t\ne0,1`$ the limit of $`\delta Y(u,t\delta)`$ is $`A(u_0)/t-B(u_0)/(t-1)`$. Holomorphy of the specialized slice would require $`A(u_0)=B(u_0)`$. The symmetries allow either a pole or its cancellation.

* If $`u_0=1/(2m)`$, $`m\ge1`$, put $`\delta=1-2mu`$. In coordinates $`x=s`$ and $`x=s-u`$, respectively, the singular parts are
```math
D(u)\left(\frac1x-\frac1{x-\delta}\right),
                          \qquad D=A,\ B
```
  in that order. Both singular parts vanish on specialization. Differentiation in $`u`$ at fixed $`x`$ produces a double-pole coefficient $`2mD(u_0)`$. The disappearance of the pole on the slice puts no restriction on this coefficient.

For example a simultaneous pole of $`M_u(0)`$ in $`u`$ must be taken into account before using these slice formulas. Since (3) realizes all the crossings at once, the intersection constraints alone do not impose a relation on the two amplitudes, even as $`u`$ varies.

## 5. A two-value identity

At a real nonresonant $`u`$ take the part (3) of $`Y`$, removing any remaining term first. Write $`Y_0,Y_1`$ for its values at $`s=1/2,1/2+u`$, and put $`\theta=\pi/(4u)`$. Direct evaluation gives
```math
Y_0=2c(A\cot\theta-B\tan\theta),\qquad
          Y_1=2c(B\cot\theta-A\tan\theta).                       \tag{4}
```
For positive real $`A,B`$, the same weak sign of these two values is equivalent to $`A/B`$ lying between $`\tan^2\theta`$ and $`\cot^2\theta`$. Along a sequence approaching odd resonances in the sense $`\tan^2\theta\to1`$, that sign requirement would force $`A/B\to1`$. Such a scalar sign argument would therefore be too strong for the proposed limit with nontrivial Sha.

There is a vector variant for any finite-dimensional Hermitian space. In the same notation,
```math
\|Y_0\|^2-\|Y_1\|^2
        =4c^2(\cot^2\theta-\tan^2\theta)
                  (\|A\|^2-\|B\|^2).                            \tag{5}
```
The two cross terms cancel. If $`|\sin(2\theta)|,|\cos(2\theta)|`$ stay bounded below, the matrix in (4) divided by $`2c`$ and its inverse are uniformly bounded, and the factor $`|\cot^2\theta-\tan^2\theta|`$ is bounded below. Thus asymptotic equality of the squared norms relative to their sum is equivalent on the two sides of (5). For example $`u_n=1/(4n+1/2)`$ gives $`\theta=n\pi+\pi/8`$.

If $`A`$ were supported at one of $`h`$ indices with amplitude $`a>0`$, and $`B`$ had equal positive amplitude $`b_0`$ at each, such a norm identity would give $`b_0/a\to1/\sqrt h`$. This requires an additional identity as well as an appropriate family of tests. An ordinary collection of locally soluble torsors admitting rational degree-two divisors can index only classes in $`\mathrm{Ш}(E)[2]`$, since such a divisor gives a rational point on the degree-two Picard torsor, whose class is twice the original one. No norm identity or family indexed by all of Sha follows from the scalar equations.

## 6. Exact comparison on the separately continued lines

Return to the fixed angular tests in §1. In this section the double cover $`Y^2=F(t,1)`$ is a degree-two pencil on $`E/\mathbb Q`$ itself. Use the integral discriminant and exceptional set conventions of [`joint-continuation.md`](joint-continuation.md), with simple reduction of the quartic outside $`S`$. In particular there are no local branches at the exceptional places, including infinity. Take the inputs to the half-step calculation in [`half-step.md`](half-step.md). Write $`C_E`$ for the uncompleted leading coefficient, $`d`$ for the rational torsion order, $`R_E`$ for the regulator and $`b=\Omega_E\prod_p c_p`$ for the full period times the Tamagawa factors in the minimal convention.

For every integer $`m\ge1`$ set
```math
u_m=\frac1{2m+1},\qquad s_{\rm diag}(u)=\frac{1+u}{2}.
```
Two lines meet the diagonal at this parameter. They are $`s=(m+1)u`$ and $`s=1-mu`$. Call them $`A,B`$ in this order for even $`m`$, reversing the order for odd $`m`$. Let $`R_A,R_B`$ denote their residues in the coordinate $`s`$ at fixed $`u`$ for the angular function with initial test $`\phi`$. These letters label lines as in §6 of the joint-continuation note, independently of the scalar amplitudes of §§3–5 here. Continue the two residues separately before evaluating at the intersection. Then
```math
\boxed{\displaystyle
          -\frac{R_A(u_m)}{R_B(u_m)}
                  = \frac1d\sqrt{\frac{bR_E}{C_E}}
                              \big(1+O(u_m^{1/3})\big) .}             \tag{6}
```
This comparison does not assume the scalar equations of §3 or a continuation of the full two-variable function to these intersections. It is uniform in all nonzero nonnegative product tests of §1, even if the initial test changes with $`m`$. The pencil and exceptional set stay fixed. In particular the two residues have opposite signs. They are individually regular and nonzero at these parameters.

To prove it, use the order and Poisson operations of §1. In descending order $`k=m,\ldots,1`$ use the following choices.

| path | even $`k`$ | odd $`k`$ | endpoint |
|---|---|---|---|
| $`A`$ | Poisson | order | $`s=u`$ |
| $`B`$ | order | Poisson | $`s=1`$ |

Indeed the input of a Poisson operation is $`s=(k+1)u`$, and its output is $`1-(k-1)u`$. An order input is $`s=1-ku`$ and its output is $`ku`$. The transverse derivative on both paths is $`(-1)^m`$. The order parameter $`s`$ or the Poisson parameter $`w`$, as appropriate, is always $`1-ku`$. At $`u=u_m`$ these all belong to $`(1/2,1)`$. The two points of departure coincide at $`s=(1+u_m)/2`$. This proves the claims about the transports for the generic lines and the regularity and positivity of all local steps at the intersection. The nonvanishing of $`R(u_m)`$ also follows from the half-step formula, since no zeta argument there hits 1 and the shifted elliptic factors are nonzero.

Use $`W_s,L_s,g_s`$ at the exceptional primes and infinity as defined in [`exceptional-step.md`](exceptional-step.md) §§1–3 and [`real-step.md`](real-step.md) §§1–2. Initialize each $`L_s`$ on $`1/2\le s\le1/2+u`$ by the corresponding fixed test $`\phi_v`$. The only initial value needed at $`u_m`$ is the interior midpoint, so matching across the two outer walls is unnecessary. The real order operator is multiplication by $`W_{1-s}`$. At a finite exceptional prime it is multiplication by $`\beta_s W_{1-s}`$, directly from the discriminant and character factors. Absorb these $`\beta_s=(1-p^{-2s})/(1-p^{-2+2s})`$ into the scalar of the order operation, giving exactly
```math
\frac{\zeta^S(2-2s)}{\zeta^S(2s)}\prod_{p\in S}\beta_s
                =\frac{\zeta(2-2s)}{\zeta(2s)}=:\eta(s).
```
The remaining order step sends $`L_s`$ to $`L_{1-s}`$ and the raw Poisson operation sends $`L_s`$ to $`L_{1+2u-s}`$. Hence the two transported local tests, with these scalars removed, are exactly $`L_u`$ on path $`A`$ and $`L_1=g_0`$ on path $`B`$.

Let $`c_A,c_B`$ be the products of $`\eta`$ on the two paths. At $`u=u_m`$, writing $`\mathcal B`$ for the zeta product of §4 of the exceptional-step note, we have
```math
\frac{c_A}{c_B}
      =\frac{\prod_{1\le k\le m,\ k\ {\rm odd}}\eta(1-ku)}
             {\prod_{1\le k\le m,\ k\ {\rm even}}\eta(1-ku)}
      =\prod_{j=1}^m\frac{\zeta((4j-2)u)}{\zeta(4ju)}
      =\frac{1}{\zeta(2)\mathcal B(u)}.                               \tag{7}
```
For the middle equality the denominator of $`\eta(1-ku)`$ has index $`2m+1-k`$ in the list $`\zeta(2ku)`$, exchanging parity and supplying exactly the indices $`m+1,\ldots,2m`$. For the last equality the unused tail of the first product in $`\mathcal B`$ begins with $`\zeta(2+2u)/\zeta(2)`$. Multiplying by the second product telescopes to $`1/\zeta(2)`$.

Define $`H_\infty,K_\infty,\mathsf H_p,\mathsf K_p,\mathcal D_*`$ by the same formulas as in the real-step and exceptional-step notes, now using these transported tests and this pencil. All are positive at $`u_m`$. The horizontal volume and the split sum of (8) in the joint-continuation note give
```math
\mathcal V_{L_u}=\frac12 K_\infty\prod_{p\in S}\mathsf K_p,\qquad
 \mathcal R_{g_0}=\frac{1}{\zeta(2)}
                H_\infty\mathcal D_*\prod_{p\in S}\mathsf H_p .
```
Here $`K_\infty=\tfrac12\int L_u`$, $`\mathsf K_p=(1-p^{-2})\langle L_u\rangle`$, and $`B_*\prod_{p\in S}(1+p^{-1})=1/\zeta(2)`$. There are no branch terms. Thus (9) of the joint-continuation note and (7) give the exact identity
```math
\boxed{\displaystyle
     -\frac{R_A}{R_B}
        =\frac{c_A\,\mathcal V_{L_u} R(u)}
               {c_B\,\mathcal R_{g_0}}
        =\frac{\mathcal A(u)}{2\mathcal D_*(u)},\qquad
     \mathcal A(u)=\frac{R(u)}{\mathcal B(u)}
           \frac{K_\infty}{H_\infty}
                   \prod_{p\in S}\frac{\mathsf K_p}{\mathsf H_p}
               \quad(u=u_m).}                                      \tag{8}
```
Here $`R=K/H`$ is the good-prime product outside $`S`$. The sign of $`c_A/c_B`$ is the sign of $`\mathcal B(u)`$. The remaining quotient $`R(u)/\mathcal B(u)`$ is positive by the half-step formula. This accounts for both parities of $`m`$.

## 7. Uniformity in the initial test

We give the local uniformity needed in (8). The two grids and step operators $`Q_{s,u}`$ are exactly those of the real-step and exceptional-step notes. On the upper end $`s\to1/2`$, put $`\delta=1/2-s,\ v=\delta+u`$. Up to a scalar tending to one, each step is a convolution $`P_v`$ of probability mass one applied after multiplication by a weight lying between $`e^{-C\delta}`$ and $`e^{C\delta}`$. This last assertion uses the absence of local branch points. The symmetric probability kernel is at least $`c_0 v`$ everywhere relative to the angular probability measure, for fixed positive $`c_0`$ and all small $`v`$. At infinity this follows from the normalized power $`|\sin t|^{-1+2v}`$ and at finite places from $`|[x,y]|_p^{-1+2v}`$. Both probability convolutions converge to the identity uniformly on each fixed continuous function, since the mass outside any fixed neighborhood of the center is $`O(v)`$.

Normalize the adjoint density arriving from the lower end of a product to have integral one. It is nonnegative. If its essential infimum is $`l`$, the next normalized density has essential infimum at least
```math
e^{-2C\delta}\big((1-c_0v)l+c_0v\big)
                      \ \ge\ (1-C_1v)l+c_1v
```
with $`C_1,c_1>0`$ and $`0<C_1v<1`$ near the upper end. This uses the constant part $`c_0v`$ of the kernel and the upper bound for the normalizing integral. Through any sufficiently small fixed interval $`\epsilon/2\le\delta\le\epsilon`$ the sum of the $`v`$'s tends to infinity as $`u\downarrow0`$. Iterating the last bound from zero gives a positive lower bound independent of $`u`$ at all subsequent upper steps. Normalize each initial test to have mass one, which leaves the ratio unchanged. Its pairing with the arriving density is then bounded below by a positive constant.

We need uniformity in this pairing under one more step. At finite places the adjoint densities all have one fixed level, since they start at one, all the weights are constant on a common finite partition by residue balls in the absence of branches, and convolution preserves that level. Their supremum norms are therefore bounded by the reciprocal of the smallest ball mass.

At infinity we show that the normalized adjoint densities $`h`$ have bounded $`C^1`$ norms at the upper end. On $`\epsilon/2\le\delta\le\epsilon`$, the probability convolution gains at least $`\epsilon`$ derivatives in the $`L^2`$ Sobolev scale. Indeed its Fourier coefficients are $`O_\epsilon((1+|j|)^{-\epsilon})`$ by integrating the kernel to distance $`1/|j|`$ from its singularity and integrating by parts outside that distance. Take $`\epsilon`$ small so $`2v<1/2`$ in this band. All multipliers are uniformly smooth there, and normalization costs a bounded scalar. Starting with bounded $`H^{-1}`$ norm by the mass-one property, a fixed number of steps reaches bounded $`H^2`$ norm, hence bounded $`C^1`$ norm.

For preservation up to the top, split $`P_v`$ with a smooth cutoff into a nonnegative kernel supported away from the singularity and its nonnegative complement. Given any large fixed $`D`$, the first part has mass at least $`Dv`$ for all sufficiently small $`v`$, by taking the excluded neighborhood small. Indeed off that neighborhood its density divided by $`v`$ tends to a constant times $`|\sin t|^{-1}`$, of divergent integral as the neighborhood shrinks. The first part has $`C^1`$ norm $`O_D(v)`$, so its convolution with $`h`$ has the same bound by total mass. The other part convolves with $`C^1`$ operator norm at most $`1-Dv`$. The multiplier and normalization together cost at most $`1+Cv`$ in $`C^1`$ since the real quartic is positive and smooth on the circle. Choose $`D>C+1`$ and then take $`\epsilon`$ small enough. The resulting iteration preserves a uniform $`C^1`$ bound.

Consequently $`P_v h=h+O(v)`$ uniformly for these adjoint densities. At infinity use the Lipschitz bound and the first absolute moment of the kernel, and at finite places use the mass outside a fixed residue ball. The full unnormalized adjoint step of $`Q_{s,u}`$ therefore also sends $`h`$ to $`h+O(v)`$, since its scalar is $`1+O(v)`$. At the top of either grid the actual seed is the initial test or one raw Poisson transform of it with parameter $`1/2+O(u)`$ from above. For this extra transform the same estimate on $`h`$ costs $`O(u)`$. By duality, inserting one upper step costs $`O(v)`$ in the log of the final product mean, independently of the initial test, using the positive lower bound on the pairing. Inserting $`J`$ upper steps costs $`O(J^2u)`$ when $`Ju`$ is small.

At the lower end and $`s=O(Ju)`$ the convolution part, divided by its row mass, is $`1+O(Ju)`$ in $`L^2`$ uniformly in the row. This follows by differentiating the determinant or sine power, whose logarithmic derivative is square integrable with a fixed small extra negative power. The row mass differs from its limit by $`O(Ju)`$. The multiplier differs from its limit by $`O(Ju)`$ uniformly, since there are no branches and the finite weights have removable singularities at zero. For any nonnegative input of positive weighted mass the normalized output is a mixture of the normalized rows. Thus it is $`1+O(Ju)`$ in $`L^2`$, and a second step gives $`I+O(Ju)`$ uniformly before normalization by Cauchy–Schwarz, where $`I=I_+`$ or $`I_p`$. In particular restoring $`J`$ lower steps contributes $`J\log I+O(J^2u)`$ to the log mean. The final two normalized outputs at grid points $`0,u`$ are $`1+O(u)`$ uniformly by applying the same argument to the last few steps.

Take the trimmed product in §5 of the real-step note or §3 of the exceptional-step note with $`J\ge3,\ Ju`$ small, and replace its final input $`1`$ by the initial local test. Denote the log of its mean by $`B_J(t)`$, where $`s_j(t)=2u(j+t)`$. The top and bottom estimates just given yield
```math
B_J(t+1)-B_J(t)=-\log I+O(Ju)\quad(t=-1/2,0).
```
The pointwise midpoint bound of those notes has the same $`O(1/J)`$ error because the initial test is a common nonnegative factor independent of $`t`$, also where it vanishes. Cauchy–Schwarz at shifts $`0,1`$ and then $`-1/2,1/2`$ gives
```math
B_J(1/2)-B_J(0)=-\tfrac12\log I+O(1/J+Ju).
```
Restoring the omitted steps costs $`O(J^2u)`$ in this difference. Taking $`J=\lfloor u^{-1/3}\rfloor`$ gives $`O(u^{1/3})`$. The scalar products restored in §6 of the real-step note and §3 of the exceptional-step note have relative errors $`O(u)`$ in their equivalents. Indeed the smooth positive factors have bounded second log derivatives on the closed intervals, so pairing adjacent intervals gives an $`O(u)`$ error in the alternate integral of their log derivatives. The rational and Wallis products have relative errors $`O(1/N)=O(u)`$ by direct substitution and Stirling's formula, and each unmatched top factor is $`1+O(u)`$. This proves the local equivalents there with uniform relative error $`O(u^{1/3})`$.

## 8. The differential and the rate in (6)

Write $`dt/Y=\lambda\omega_{\min}`$ for the rational differential on the double cover, with $`\lambda\in\mathbb Q^\times`$. Integration in the two sheets gives
```math
I_+=|\lambda|_\infty\Omega_E,\qquad
              I_p=|\lambda|_p\frac{c_p n_p/p}{(1+p^{-1})^2},
                   \qquad n_p/p=L_p(E,1)^{-1}.
```
Indeed the change of differential multiplies the local measure by its absolute value, as in (3) of the exceptional-step note. Outside $`S`$ the odd-prime smooth double cover has differential $`dt/Y`$ generating the regular differential line integrally. This is immediate off ramification, follows from $`dt/Y=2\,dY/F'(t,1)`$ at finite ramification and uses the reciprocal chart at infinity. The smooth proper model has a section and good reduction, so this generator differs from the minimal differential by a unit. The product of the displayed local absolute values is therefore one. Each local endpoint ratio scales by the square root of the corresponding measure factor. Formula (5) of the exceptional-step note now gives
```math
\mathcal A(u_m)=
                 \sqrt{b/C_E}\left(\frac{\pi}{2u_m}\right)^{r/2}
                               \big(1+O(u_m^{1/3})\big).
```
To check the rate for the remaining products in $`R/\mathcal B`$, the even-over-odd product at spacing $`h`$ of $`f(t)\sim a t^d`$ has relative error $`O(h)`$ in $`a^{-1/2}(\pi/(2h))^{d/2}`$ when $`g(t)=\log(f(t)/(t/(1+t))^d)`$ is smooth on $`[0,\infty)`$, tends to zero and has integrable first and second derivatives. Indeed summing the differences of $`g`$ over alternate intervals gives $`-g(0)/2+O(h\|g''\|_1)`$. The product for $`t/(1+t)`$ alone equals $`\sqrt\pi\,\Gamma(1+1/(2h))/\Gamma(1/2+1/(2h))`$. These conditions hold for $`L^S(E,1+t)`$ by the assumed rank and nonvanishing and absolute convergence far to the right. They also hold for each $`(1-p^{-t})(1-p^{-2-t})`$ from the exceptional zeta factors.

Finally the pencil has involution $`P\mapsto T-P`$ for some $`T\in E(\mathbb Q)`$. Over a fixed finite extension choose $`Q`$ with $`2Q=T`$. The pencil coordinate is a fixed projective linear change of the $`x`$-coordinate of $`P-Q`$, so its logarithmic projective height is
```math
\log\|v(P)\|= H_E(P-Q)+O(1)
                 =H_E(P)+O(1+\sqrt{H_E(P)}),
```
in the convention $`H_E=2\widehat h`$ for the $`x`$-height. Thus on a free-lattice basis the height is the regulator quadratic form up to $`O(1+\|n\|)`$ for the integral coordinate vector $`n`$. After scaling $`n`$ by $`\sqrt{2u}`$ the perturbation in the Gaussian sum costs relative $`O(\sqrt u)`$, since the absolute termwise difference is at most $`C u(1+\|n\|)e^{-c u\|n\|^2}`$. The unperturbed Gaussian has exponentially small relative error by Poisson summation. There are $`d`$ torsion translates and every split direction has exactly two distinct rational lifts. With the uniform endpoint shapes this gives
```math
\mathcal D_*(u_m)=\frac{d}{2\sqrt{R_E}}
                 \left(\frac{\pi}{2u_m}\right)^{r/2}
                        \big(1+O(\sqrt{u_m})\big).
```
For rank zero the same expression follows by direct counting, and the half-step product uses the exponent zero. Substitution into (8) proves (6). The two coefficients are now compared at a common sequence of intersections. Their comparison still does not explain the factor $`1/\sqrt{\#\mathrm{Ш}(E)}`$.
