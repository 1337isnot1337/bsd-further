# Selmer masks fixed by Fourier transform and their value at zero

Work continuing [`finite-kummer.md`](finite-kummer.md) and [`central-theta.md`](central-theta.md). There are two different finite results. Local Haar probabilities give a canonical origin distribution whose squared norm measures the image of a higher Selmer group. A separate interpolation theorem keeps every primitive pair coefficient unchanged while realizing a range of origin distributions, even for positive semidefinite kernels proportional to orthogonal projections. Neither theorem evaluates the ratio of the analytic leading coefficient to the regulator.

## 1. Local interpolation

Write $`V_M=(\mathbb Z/M)^2`$. Use counting measure for norms and the unitary symplectic transform
```math
\mathcal F_M f(h)=M^{-1}\sum_{u\in V_M} f(u)e([u,h]/M).
```
This operator is an involution. For coprime levels the CRT twists the arguments by local units, so tensor products of unit-invariant fixed vectors are fixed. For a prime $`p`$ an angular function with values $`r_d`$ on the nonzero columns of each line $`d\in\mathbb P^1(\mathbb F_p)`$, and $`z`$ at the origin, has transform
```math
r_{[h]}+\frac{z-\sum_d r_d}{p}\quad(h\ne0),\qquad
   \frac{z+(p-1)\sum_d r_d}{p}\quad(h=0).
```
In particular the exact fixed point condition is $`z=\sum r_d`$.

Take primes of good odd reduction for the binary quartic $`F`$ of the $`x`$-map, with $`\mathcal N_p`$ the nonempty set of nonsplit directions, $`N_p=\#\mathcal N_p`$, and $`\mathcal D_p`$ the complement. This includes the branch directions in $`\mathcal D_p`$. There are two useful extensions of data $`x=(x_d)_{d\in\mathcal D_p}`$ on the split lines.

* To prescribe $`z`$ arbitrarily, keep the split data and take $`r_d=(z-\sum x_d)/N_p`$ on the nonsplit lines. This minimizes the norm subject to both prescriptions. In particular write $`R_{p,d}`$ for this extension of one split-line indicator with $`z=0`$, and $`B_p`$ for the extension of zero split data with $`z=1`$.
* To minimize the norm with $`z`$ free, use the linear extension $`L_p x`$ with
```math
r_d=-\frac{\sum x_d}{N_p+p-1}\quad(d\in\mathcal N_p),
    \qquad z=\rho_p\sum x_d,\quad
    \rho_p=\frac{p-1}{N_p+p-1}.
                                                               \tag{1}
```
Indeed the variable cost is $`(p-1)|z-\sum x_d|^2/N_p+|z|^2`$ after averaging over the nonsplit lines. These minima hold among all fixed vectors with the prescribed split values on all nonzero columns. Averaging over unit scalings preserves the constraints and the fixed space since Fourier transform interchanges a scaling with its inverse. The norm is strictly convex after squaring.

Use the notation of §1 of [`finite-kummer.md`](finite-kummer.md). In particular
```math
\mathcal S_j=\operatorname{Sel}_j(E/\mathbb Q),\quad
  \mathcal A_j=\kappa_j(E(\mathbb Q)),\quad a_j=|\mathcal A_j|,\quad
  h_j=\#\mathrm{Ш}(E)[j].
```
Choose the higher level $`n=k^2L_0`$ there, $`q:\mathcal S_n\to\mathcal S_k`$, and a nonempty finite system of good witness primes $`\Sigma`$ of product $`W`$. Write $`\mathcal U_\xi`$ for the allowed split tuples at these primes. The witness argument implies that $`\mathcal U_\xi`$ is empty for $`\xi\notin\operatorname{im}q`$, that $`\mathcal U_\xi=\mathcal U_{-\xi}`$, and that different projected sign classes have disjoint supports. The same statements hold on increasing $`L_0`$ through multiples supported on the primes dividing $`k`$, with a new witness set if needed.

For arbitrary $`z_\xi`$ define
```math
J_\xi=\sum_{\mathbf d\in\mathcal U_\xi}
                \bigotimes_{p\mid W} R_{p,d_p}
          +z_\xi\bigotimes_{p\mid W} B_p .
                                                               \tag{2}
```
It is fixed by each local transform. If $`u`$ is a primitive integral column representing $`x(P)`$ for $`P\in E(\mathbb Q)`$, then for any integer $`b`$
```math
J_\xi(bu)=\mathbf1_{(b,W)=1}\,
          \mathbf1_{\kappa_k(P)\in\{\xi,-\xi\}}
                   + z_\xi\mathbf1_{W\mid b}.
                                                               \tag{3}
```
Indeed at a witness prime the residue is split or zero. Any mixed tuple containing both types kills both terms of (2). Thus already in squarefree level the origin is free given only the split data. The values on nonsplit primitive columns can change here. Section 3 removes that freedom from the input by fixing all primitive values.

## 2. A canonical probability distribution at zero

For $`p\in\Sigma`$, let $`n_p=\#E(\mathbb F_p)`$, $`H_p=\#(E(\mathbb F_p)/nE(\mathbb F_p))`$ and $`c_{\eta,p}`$ be the local coset for $`\eta\in\mathcal S_n`$. Give the points in that coset uniform probability and push forward by $`x`$. This gives
```math
\mu_{\eta,p}(d)=\frac{H_p}{n_p}
       \#\{\bar P\in E(\mathbb F_p):\ x(\bar P)=d,\
                                    [\bar P]=c_{\eta,p}\}.
```
The mass is one, also at cosets containing points of order dividing two. In particular branch points are counted once. Define
```math
V_\xi=\frac{1}{|\mathcal S_n|}
          \sum_{q\eta=\xi}\bigotimes_{p\mid W}L_p\mu_{\eta,p},
 \qquad V=\sum_\xi V_\xi,\qquad \rho_W=\prod_{p\mid W}\rho_p .
```
These are the tensor extensions given by (1). Equivalently, within the space of unit-invariant functions fixed separately at each prime, this is the least-norm extension of the given split tuples of probabilities. To see this, at each prime the range of $`L_p`$ is orthogonal to the kernel of split restriction. The tensor product of these ranges is orthogonal to every tensor summand with at least one kernel factor. No minimum is asserted over vectors fixed only by the simultaneous global transform.

The same vector gives two distributions,
```math
\begin{split}
   \frac{V_\xi(0)}{V(0)}
      &=\frac{\mathbf1_{\xi\in\operatorname{im}q}}
                      {|\operatorname{im}q|},\qquad V(0)=\rho_W,\\
   \frac{V_\xi(u)}{V(u)}
      &=\frac{\mathbf1_{\xi\in\{\alpha,-\alpha\}}}
                      {|\{\alpha,-\alpha\}|},
       \qquad \alpha=\kappa_k(P),\quad u\ {\rm primitive},\
                    [u]=x(P).
 \end{split}                                                     \tag{4}
```
The first line uses the equal sizes of the fibers of $`q`$ on its image. For the second, $`\eta=\kappa_n(P)`$ has positive local probabilities at every witness, so $`V(u)>0`$. Every label contributing positively projects to the indicated sign class by the witness test. Negation preserves the local probabilities and exchanges the two projected labels. The quotients in (4) are taken after evaluation. The quotients themselves need not be Fourier fixed.

In particular the transformed origin vector satisfies the exact norm identity
```math
\boxed{\quad
 \frac{|\mathcal S_k|}{\rho_W^2}
    \sum_{\xi\in\mathcal S_k}|(\mathcal F_W V_\xi)(0)|^2
  =[\mathcal S_k:\operatorname{im}q]
  =\frac{h_k}{\#([n/k]\mathrm{Ш}(E)[n])}.
 \quad}                                                         \tag{5}
```
Here $`\mathrm{Ш}(E)[n]`$ maps by multiplication by $`n/k`$ onto the subgroup displayed. Indeed the Kummer exact sequences at $`n`$ and $`k`$ intertwine this map on $`\mathrm{Ш}`$ and reduction on $`E(\mathbb Q)/nE(\mathbb Q)`$, the latter surjective onto $`E(\mathbb Q)/kE(\mathbb Q)`$. Thus the image of $`q`$ contains $`\mathcal A_k`$ with the stated quotient. Alternatively the unnormalized character transform on $`\mathcal S_k`$ sends the first distribution in (4) to the indicator of $`(\operatorname{im}q)^\perp`$. If the primary parts of $`\mathrm{Ш}(E)`$ for all primes dividing $`k`$ have bounded exponent, one can choose $`n/k`$ sufficiently divisible there, giving exactly $`h_k`$ in (5). This uses a higher Selmer group. The analytic leading coefficient does not enter.

## 3. Exact orthogonal interpolation on every primitive column

**Lemma.** Let $`W>1`$ be squarefree. Give real data $`g_1,\ldots,g_t`$ on the tuples $`\prod_{p\mid W}\mathbb P^1(\mathbb F_p)`$, including all nonsplit tuples. Let $`\pi_i>0`$ with $`\sum_i\pi_i=1`$. At level $`M=W^2\ell^3`$, for a sufficiently large auxiliary prime $`\ell\nmid W`$, there are real unit-invariant functions $`F_i`$ fixed by each local Fourier transform, with $`H=\sum_i F_i`$, satisfying
```math
\begin{split}
   F_i(u)&=g_i(([u\bmod p])_{p\mid W})\qquad
                           (u\text{ primitive at every }p\mid M),\\
   H(0)&=1,\qquad F_i(0)=\pi_i,\qquad
   \langle F_i,F_j\rangle=\delta_{ij}\pi_i\|H\|^2 .
 \end{split}                                                     \tag{6}
```
Rational data and weights admit rational functions. For any finite list of prescriptions with the same summed data $`\sum g_i`$, the level and $`H`$ can be chosen in common, even if the numbers of labels differ.

**Proof.** First lift each $`g_i`$ to a fixed vector $`L_i`$ at level $`W^2`$. At a prime $`p\mid W`$, for one local line function $`g`$ set
```math
h(u)=\mathbf1_{p\nmid u}\,g([u\bmod p])\quad (u\in V_{p^2}).
```
This is understood to be zero on $`pV_{p^2}`$. Since $`h`$ factors through reduction modulo $`p`$, $`\mathcal F_{p^2}h`$ is supported on $`pV_{p^2}`$. Thus $`h+\mathcal F_{p^2}h`$ is fixed and gives $`g`$ on primitive columns. Its origin can be set to zero by subtracting the appropriate multiple of the fixed vector $`\mathbf1_{p\mid u}`$. Each term is rational for rational $`g`$, by the line sum formula in §1. Tensor and extend linearly to all tuples. The sum of these linear lifts depends only on $`\sum_i g_i`$. Add $`\bigotimes_{p\mid W}\mathbf1_{p\mid u}`$ to the first lift, so $`H_0=\sum_iL_i`$ has $`H_0(0)=1`$ and is independent of the distribution of the individual data.

At $`\ell^3`$ use the fixed vectors
```math
C=1+\ell^3\mathbf1_{u=0},\qquad
 D=\frac{\mathbf1_{\ell\mid u}+\ell\mathbf1_{\ell^2\mid u}}{1+\ell},
 \qquad A=C-(1+\ell^3)D.
```
Indeed $`\mathcal F_{\ell^3}`$ sends $`\mathbf1_{\ell^j\mid u}`$ to
$`\ell^{3-2j}\mathbf1_{\ell^{3-j}\mid u}`$. Both $`C`$ and $`A`$ have value one on primitive columns, $`D(0)=1`$ and $`A(0)=0`$.

There is an $`\ell`$-dimensional space of fixed vectors
```math
U_y(u)=\mathbf1_{\ell\mid u}\, y(u/\ell\bmod\ell),
  \qquad y(0)=0,\qquad \sum_{d\in\mathbb P^1(\mathbb F_\ell)} y_d=0 ,
```
with $`y`$ angular on the nonzero columns. In fact the transform of $`U_y`$ is $`U_{\mathcal F_\ell y}`$, as one sees by summing over the $`\ell^2`$ lifts of each $`u/\ell\bmod\ell`$. These vectors are supported on columns divisible by $`\ell`$ exactly once, have zero mean there, and are orthogonal to $`C,D,A`$. The inner product on this space is $`\ell^2(\ell-1)\sum_d y_d y'_d`$.

Choose one nonzero such vector $`U`$, and for a positive parameter $`b`$ put
```math
T=A+D+bU,\qquad
    B=A-\frac{\langle A,A+D\rangle}{b\|U\|^2}\,U .
```
Then $`T(0)=1`$, $`B(0)=0`$, $`B\perp T`$, and both have value one on every primitive column. Also $`\|T\|\to\infty`$ and $`\|B\|`$ stays bounded for $`b\to\infty`$. Set
```math
H=H_0\otimes T,\quad K_i=L_i-\pi_i H_0,\qquad
 F_i=\pi_i H+K_i\otimes B+H_0\otimes Y_i ,
```
where $`Y_i`$ will lie in the space of the $`U_y`$ orthogonal to $`U`$. The three summands come from mutually orthogonal subspaces. All values required in (6) already hold, and $`\sum_i K_i=0`$. To impose the Gram and sum conditions it remains to realize
```math
\operatorname{Gram}(Y_i)
   =\|T\|^2\big(\operatorname{diag}(\pi)-\pi\pi^{\mathsf T}\big)
     -\frac{\|B\|^2}{\|H_0\|^2}\operatorname{Gram}(K_i).
                                                               \tag{7}
```
Both terms kill the all-ones vector. The first matrix in parentheses is positive definite on its orthogonal complement, since the weighted variance vanishes only on constants. Thus for sufficiently large $`b`$ the right side is positive semidefinite of rank at most $`t-1`$, and it is realized in the indicated space as soon as $`\ell-1\ge t-1`$. It forces $`\sum_iY_i=0`$ by taking the norm squared. This proves (6).

For rational inputs use a difference of two line indicators for $`U`$, and a sufficiently large integer $`b`$. Taking differences from disjoint pairs of the remaining lines gives $`\lfloor(\ell-1)/2\rfloor`$ pairwise orthogonal rational vectors of squared norm $`2\ell^2(\ell-1)`$. Choose $`\ell`$ large enough that at least $`4(t-1)`$ are available. Rational symmetric elimination expresses the matrix in (7), divided by this squared norm, as a sum of at most $`t-1`$ rational rank-one outer products times positive rational coefficients. Each coefficient is a sum of four rational squares by the four-square theorem after clearing square denominators. These vectors thus realize (7) rationally. Finally one can use a common $`\ell,U,b`$ for finitely many prescriptions and the same $`H_0`$ whenever the summed input agrees. $`\square`$

## 4. Interpolation in the projective span

There is also a squarefree version at $`M=W\ell`$ for the additional requirement in §6 of [`central-theta.md`](central-theta.md). A function in the projective span is a linear combination of the indicators of rank-one direct summands. These indicators are fixed by Fourier transform and give the delta basis on primitive projective data. Hence for a fixed modulus this extra requirement leaves no freedom at zero if the entire primitive data are fixed.

Suppose $`Z=\sum_{\mathbf d}\sum_i g_i(\mathbf d)\ne0`$. Require the first line of (6) only for primitive columns with $`[u\bmod\ell]\in\mathcal D_\ell`$, retaining **every** $`W`$-tuple for such columns. Then all conclusions of the lemma hold in the projective span at $`W\ell`$. In fact take $`L_i`$ to be the unique projective lift at $`W`$, so $`H_0(0)=Z`$. At the auxiliary prime $`\ell`$, use the following angular values, extended to the origin by their sums,
```math
\begin{array}{c|ccc}
      &\mathcal D_\ell& \mathcal N_\ell & 0\\ \hline
   A  &1&-|\mathcal D_\ell|/N_\ell&0\\
   D  &0&1/N_\ell&1 .
 \end{array}
```
Use zero-mean functions supported on the nonsplit directions for $`U,Y_i`$, with $`Y_i\perp U`$. These are orthogonal to $`A,D`$, vanish at the origin, and have a space of dimension $`N_\ell-1`$ before imposing $`Y_i\perp U`$. Replace $`D`$ by $`Z^{-1}D`$ in the formulas for $`T,B`$ only. Thus $`T(0)=Z^{-1}`$, $`B(0)=0`$, both are one on the split directions and $`T\perp B`$. The proof of (7) now applies verbatim. Differences from disjoint pairs of nonsplit lines have squared norm $`2(\ell-1)`$, and $`N_\ell\to\infty`$, so rational interpolation also follows. All factors lie in the local projective span since they satisfy the origin condition of §1. This construction changes some primitive data at the auxiliary nonsplit directions.

## 5. Application to the central pair coefficient

Choose any union $`\mathcal B`$ of sign classes satisfying
$`\operatorname{im}q\subseteq\mathcal B\subseteq\mathcal S_k`$, and write $`J=|\mathcal B|`$, $`I=\mathcal B/\{\pm1\}`$, $`s_i=|i|`$ for $`i\in I`$. Take $`g_i=\mathbf1_{\mathcal U_\xi}`$ for $`\xi\in i`$. The summed input is independent of $`\mathcal B`$ since every additional label has $`g_i=0`$, and $`Z>0`$ in §4 since the zero Kummer class is witnessed by $`O`$. Use (6) with $`\pi_i=s_i/J`$ and put
```math
\Phi(u,v)=\frac{a_k^2}{|\mathcal S_k|}
                 \sum_{i\in I}\frac{F_i(u)F_i(v)}{s_i}.
                                                               \tag{8}
```
As a kernel on $`V_M`$ with counting measure, $`\Phi`$ is real positive semidefinite. It is separately fixed by Fourier transform in each variable, and
```math
\begin{split}
   \Phi&=\frac{a_k^2\|H\|^2}{|\mathcal S_k|J}\,
                    \operatorname{Proj}_{\operatorname{span}(F_i)},\\
   \Phi(0,0)&=M^{-2}\sum_{u,v\in V_M}\Phi(u,v)
            =\frac{\operatorname{tr}(\Phi)}{|I|\|H\|^2}
            =\frac{a_k^2}{|\mathcal S_k|J}.
 \end{split}                                                     \tag{9}
```
The projection identity follows from $`\|F_i\|^2/s_i=\|H\|^2/J`$ and orthogonality. For the origin use $`\sum_i \pi_i^2/s_i=1/J`$. More generally (6) with arbitrary probabilities makes the origin $`(a_k^2/|\mathcal S_k|)\sum_i\pi_i^2/s_i`$, minimized for these weights by Cauchy–Schwarz. The common $`H`$ can be used for all finitely many choices of $`\mathcal B`$ above.

With §3, for every pair of primitive integral columns the value of (8) equals
```math
\frac{1}{|\mathcal S_k|}\sum_{\xi\in\mathcal S_k}
       \frac{a_k^2}{|\{\xi,-\xi\}|^2}\,f_\xi(u)f_\xi(v) .
                                                               \tag{10}
```
Indeed all members of $`i`$ have the same primitive test, and the sum over them cancels one of the two factors $`s_i`$ in the denominator. In particular the pair cutoff and determinant restriction in §4 of [`central-theta.md`](central-theta.md) do not affect this equality. For the squarefree projective construction of §4 here, (10) holds whenever both columns are primitive and split at $`\ell`$, hence for every rationally split pair. At other primitive columns the two masks differ by a fixed bounded factor in absolute difference. The power error in (4) of that note, summed as in its (6), implies that replacing (10) by (8) still preserves the arithmetic limit. In detail, terms with nonzero difference have no split main term, and on each dyadic interval $`R\le m<2R`$ the summed error after the $`1/m`$ weighting is $`O_{M,E,k,g}(R^{-1/4+16\delta})`$. This applies also to the fixed cutoff $`X=e^{\delta T}`$ on the support there, and to the projective prime-power version of the same estimate.

Choose the finite exceptional set $`S`$ for the pair series to include the primes dividing $`M`$, and use this same $`S`$ for all comparisons. For each nonzero $`K_j`$ in (1) of that note, the product $`\Phi K_j`$ is separately Fourier fixed at level $`Mj`$ by CRT, with the same assertion for $`K_j^*`$. In particular
```math
\sum_{j\ge1}\frac{(\Phi K_j)(0,0)}{j^s}
       = \frac{a_k^2}{|\mathcal S_k|J}
               \frac{\zeta^S(s)}{L^S(E,s)}
                       \qquad(\Re s>3/2).
                                                               \tag{11}
```
The Fourier assertion is termwise before convolution by the alternating weights. For the squarefree version and $`K_j^*`$, the entire product belongs to the projective span, so its origin in (11) is also the unnormalized sum over $`\mathbb P^1(\mathbb Z/Mj)^2`$.

If $`\operatorname{im}q=\mathcal A_k`$, choosing $`\mathcal B=\operatorname{im}q`$ gives $`1/h_k`$ as the factor in (11). Choosing $`\mathcal B=\mathcal S_k`$ gives $`1/h_k^2`$. These factors differ if $`h_k>1`$, despite the common primitive values in §3 or the common arithmetic leading term in §4. Without the deep lift hypothesis, the first factor is $`1/(h_k\,\#([n/k]\mathrm{Ш}(E)[n]))`$. These choices change the label set.

## 6. Fixing the label set, rank, trace and total mask

One can also vary the origin at a fixed label set with at least two sign classes. Keep the desired Gram weights $`\pi_i=s_i/J`$, and choose a second probability vector $`\theta`$ on the same set. In (6) we can require $`F_i(0)=\theta_i`$ with the other conditions of that lemma unchanged. Use $`D_*=D`$ in §3 and $`D_*=Z^{-1}D`$ in §4. Set
```math
D'=D_*-\frac{\langle D_*,T\rangle}{b\|U\|^2}U,\qquad
 C_i=K_i\otimes B+(\theta_i-\pi_i)H_0\otimes D'.
```
Then $`D'\perp T`$, $`D'`$ vanishes on the required auxiliary columns and $`H_0(0)D'(0)=1`$. Its norm stays bounded since $`D_*\perp U`$. Consequently $`\sum_iC_i=0`$, $`C_i\perp H`$, and the norms of the $`C_i`$ are bounded independently of large $`b`$. Take
```math
F_i=\pi_i H+C_i+H_0\otimes Y_i,\qquad
 \operatorname{Gram}(Y_i)=
     \|T\|^2(\operatorname{diag}(\pi)-\pi\pi^{\mathsf T})
             -\frac{\operatorname{Gram}(C_i)}{\|H_0\|^2}.
```
The same proof works, since the available $`Y_i`$ are orthogonal to all of $`T,B,D'`$. One can use a single sufficiently large $`b`$ for every $`\theta`$ in the simplex by compactness and the uniform bound on the $`C_i`$.

The first line of (9) and both the rank and the trace therefore stay fixed, along with $`H`$ and all prescribed input data. The new value of $`\Phi(0,0)`$ is
```math
\frac{a_k^2}{|\mathcal S_k|}
       \sum_i\frac{\theta_i^2}{s_i}
    =\frac{a_k^2}{|\mathcal S_k|}\left(
        \frac1J+\sum_i\frac{(\theta_i-\pi_i)^2}{s_i}\right).
                                                               \tag{12}
```
Thus the normalized trace identity in the second line of (9) is an additional normalization, equivalent under these conditions to $`\theta=\pi`$. If two or more labels have identically zero $`g_i`$, changing only their weights while preserving their sum even keeps $`\Phi(0,u)`$ fixed on the prescribed columns, as follows by substituting $`F_i(u)=g_i`$ into (8).

If the desired orthogonality is for the projective data themselves, §4 and this variation work also with counting inner products on $`\mathbb P^1(\mathbb Z/W)`$ and $`\mathbb P^1(\mathbb F_\ell)`$ throughout the Gram construction. The reasoning uses only tensor inner products and the orthogonality of the zero-mean nonsplit contrasts to the two constant-on-subsets functions $`A,D`$. A disjoint difference now has squared norm $`2`$. In this version the rank and trace are for the kernel restricted to the projective set, while the origin remains the sum of the projective data. This gives a separate construction for that inner product.

Thus the norm detects an image index with the higher Selmer input, and one can match a specified finite label normalization by honest Fourier-fixed kernels. Positivity of the mask and its projection property alone cannot distinguish additional labels invisible on the rational split points. No positivity of the product $`\Phi K_j`$ is claimed. Establishing the leading coefficient formula still requires an arithmetic argument comparing the prescribed elliptic factors with the primitive contribution.

## 7. The single-column series and the exact content weight

For $`p\notin S`$ use the following unit-invariant fixed vectors,
```math
X_p(u)=
 \begin{cases}
   1 &[u\bmod p]\in\mathcal D_p,\\
   1-(p+1+a_p)/N_p &[u\bmod p]\in\mathcal N_p,\\
   -a_p &p\mid u ,
 \end{cases}
 \qquad X_{p^2}(u)=p\mathbf1_{p\mid u},
 \qquad X_{p^j}=0\quad(j\ge3).
```
Here $`a_p=p+1-\#E(\mathbb F_p)`$ denotes the usual elliptic trace, distinguished from the Kummer image size $`a_k`$ used earlier. The prime case follows from §1 and the prime-square case from self-annihilation of $`pV_{p^2}`$. Extend multiplicatively with $`X_1=1`$, zero on moduli sharing a prime with $`S`$. For a fixed unit-invariant Fourier-fixed mask $`G`$ at level $`M`$ supported in modulus primes from $`S`$, the coefficients $`GX_j`$ are fixed at level $`Mj`$, and
```math
\sum_j \frac{(GX_j)(0)}{j^s}
             =\frac{G(0)}{L^S(E,s)}\qquad(\Re s>3/2).
                                                               \tag{13}
```
In particular this holds simultaneously for the $`V_\xi`$ in §2 after enlarging $`S`$ to contain the witness primes.

For a primitive nonzero integral $`u`$, integer $`b\ge1`$, and $`Y\ge1`$, put $`c_S=\prod_{p\in S}(1-1/p)/\zeta^S(2)`$. Uniformly one has
```math
\sum_{j\le Y}X_j(bu)
    =c_S Y\,\mathbf1_{u\ {\rm split}}
           \prod_{\substack{p\mid b\\p\notin S}}\frac{n_p}{p+1}
       +O_{F,S,\epsilon}\big(Y^{1/2} b^\epsilon
                                      \|u\|^{1+\epsilon}\big).
                                                               \tag{14}
```
Multiplying through by $`G(bu)`$ costs at most a fixed factor in this error. In particular (3) gives both the prime-to-$`W`$ labeled part and the $`W`$-divisible unlabeled part for $`G=J_\xi`$.

For the proof take the primitive quadratic character $`\chi`$ of the squareclass of $`F(u)`$, with $`\chi=1`$ if $`F(u)`$ is a square including zero. Its conductor $`f\ll_F\|u\|^4`$. Factor the Dirichlet series for $`X_j(bu)`$ by the series for $`\mu^2(j)\chi(j)`$, with local quotient
```math
\frac{1+X_p(bu)x+X_{p^2}(bu)x^2}{1+\chi(p)x},
      \qquad x=p^{-s}.
```
The quotient coefficients have absolute Dirichlet norm at $`1/2`$ bounded by $`O_{F,S,\epsilon}((b\|u\|)^\epsilon)`$. Indeed off $`S`$, the primes dividing $`b`$, and those dividing a nonzero $`F(u)`$, the discrepancy $`X_p(bu)-\chi(p)`$ is $`O(1/p)`$, since $`2N_p=p+1+a_p-b_p`$ with at most four branch directions $`b_p`$. For $`F(u)=0`$ it is identically zero off $`S`$ and the primes dividing $`b`$. The local absolute norm at ordinary primes is $`1+O(p^{-3/2})`$. Each exceptional prime contributes $`O(1)`$ by Hasse, including the prime-square term $`p\,p^{-1}`$. Use $`C^{\omega(d)}\ll_{C,\epsilon}d^\epsilon`$ for the exceptional product and shrink $`\epsilon`$ to absorb the fourth power.

For nonprincipal $`\chi`$ the partial sums are bounded in absolute value by $`B=O(\sqrt f\log(2f))`$, with $`B\ge1`$. This follows by completing the interval modulo $`f`$, using the primitive Gauss sum magnitude $`\sqrt f`$ and the harmonic bound for interval Fourier coefficients. Expanding $`\mu^2(j)=\sum_{a^2\mid j}\mu(a)`$ bounds the squarefree character sum up to $`y`$ by
$`\sum_{a\le\sqrt y}\min(B,y/a^2)\ll\sqrt{By}`$.
For the principal character the ordinary squarefree count is $`y/\zeta(2)+O(\sqrt y)`$, also for $`0<y<1`$. Convolving gives (14). In the principal case the quotient at $`1`$ removes $`1+1/p`$ at each $`p\in S`$, and at a prime $`p\mid b`$ outside $`S`$ replaces $`1+1/p`$ by $`1-a_p/p+1/p=n_p/p`$. This proves the asserted content factor.

## 8. A sharper size cutoff for the central pair series

For both $`Q_j,Q_j^*`$ of [`central-theta.md`](central-theta.md), and primitive integral $`u,v`$ with $`\Delta=[u,v]\ne0`$, one can sharpen (4) there to
```math
\sum_{j\le Y}Q_j(u,v)=
   (\log2)c_SY\mathbf1_{u,v\ {\rm split}}
       +O_{F,S,\epsilon}\left(
           Y^{1/2+\epsilon}(\|u\|\|v\|)^{1+\epsilon}
                                   |\Delta|^{1/2}\right).
                                                               \tag{15}
```
Here and below the same formula holds with stars. This permits **every $`0<\delta<1/14`$** in (6) and (10) of that note.

In detail, for $`i=u,v`$ let $`\chi_i,f_i`$ be as in §7. Put $`B_i=1`$ for a principal character and otherwise take $`B_i\ge1`$ of size $`O(\sqrt{f_i}\log(2f_i))`$ bounding all initial sums. For $`A(y)=\sum_{ab\le y}\chi_u(a)\chi_v(b)`$, one has for all $`y>0`$
```math
A(y)-2A(y/2)
    =y(\log2)\mathbf1_{\chi_u=\chi_v=1}
              +O\big(\sqrt{yB_uB_v}\log(2+y)\big).
```
For $`y\le 2B_u B_v`$ the trivial divisor bound $`O(y\log(2+y))`$ suffices. Above this range, when both characters are nonprincipal, cut the hyperbola at $`I=\sqrt{y B_u/B_v}`$, $`J=y/I`$. The two pieces and overlap are bounded by $`IB_v+JB_u+B_uB_v`$. If only $`\chi_u`$ is nonprincipal, the first piece is $`yL(1,\chi_u)+O(I+yB_u/I)`$ by partial summation. The other piece and overlap cost $`O(JB_u)`$. The linear term cancels in the difference. The reversed case is identical with the variables exchanged. With both principal the usual divisor sum has error $`O(\sqrt y)`$ and gives the displayed main term.

As in the central pair note, the Dirichlet series of $`Q_j`$ is
$`(1-2^{1-s})L(s,\chi_u)L(s,\chi_v)H(s)`$. The $`H`$-factor at $`p`$ is
```math
\left(1+\sum_{j\ge1}K_{p^j}(u,v)x^j\right)
       \frac{(1-\chi_u(p)x)(1-\chi_v(p)x)}{1-x},\qquad x=p^{-s}.
```
For $`\sigma=1/2+\eta`$, $`0<\eta<1/2`$, the absolute norm of the coefficients of $`H`$ at $`\sigma`$ is
```math
\ll_{F,S,\eta}|\Delta|^{1/2}(\|u\|\|v\|)^\eta .
```
Indeed ordinary primes outside $`S`$, $`\Delta`$ and the nonzero form values cost $`1+O(p^{-1-\sigma}+p^{-2\sigma})`$. Other primes away from $`\Delta`$ cost $`O(1)`$ each, and primes of $`\Delta`$ cost $`O(p^{1-\sigma})`$ since $`|K_p|\ll p`$. The starred terms of depth $`j\ge2`$ have size $`O(p^{1-j})`$, costing at most $`O(p^{-1-2\sigma})`$ in the first local factor. The product estimate follows by bounding the fixed constants per exceptional prime as in §7.

Convolution with the hyperbola estimate proves (15), taking $`\eta`$ small relative to $`\epsilon`$. For two split columns $`H(1)=c_S`$, since all higher powers vanish there. Summing the error over both columns of size $`O(R^\delta)`$ with the $`1/j`$ weight on $`R\le j<2R`$ costs $`O(R^{-1/2+7\delta+\epsilon'})`$ for any $`\epsilon'>0`$, by $`|\Delta|\le\|u\|\|v\|`$ in the Euclidean norm and partial summation with the same cutoff as in the central note. This proves the enlarged range and works with any of the fixed bounded masks above.

The same range holds in §§3–5 of [`squarefree-theta.md`](squarefree-theta.md). There the discrepancy at ordinary primes is $`O(p^{-1/2})`$, costing $`O(p^{-1-\eta})`$ in the absolute local norm above one. Deleting the primes $`p\le T`$ costs at most $`\prod_{p\le T}(1+O(p^{-\sigma}))\le\exp(O(\sqrt T))`$. In the translation variant the extra primes dividing a nonzero value of the fixed bidegree $`(2,2)`$ form $`G_A(u,v)`$ cost at most $`O_{A,\eta}((\|u\|\|v\|)^\eta)`$ off the determinant by the same divisor bound. Thus the error in (7) of that note can be replaced by the error in (15) here times $`\exp(O_{F,A,\epsilon}(\sqrt T))`$, keeping its original main term. This factor and $`1/c_T`$ have subexponential growth, absorbed by the strict inequality $`7\delta<1/2`$ on blocks with $`\log R\gg T`$.
