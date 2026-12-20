# What restriction energies determine beyond the rank

> In the December manuscript, source labels `st:11.2` and `st:11.4` correspond to printed Lemmas 11.9 and 11.13. See the [review](LEDGER.md).

Work on strong BSD over the rationals. This argument uses the December papers as hypotheses. The arithmetic evaluation of the determinant in §4 remains open.

The input throughout §§1–3 is the restriction system in *The Riemann hypothesis for elliptic curves over Q and their symmetric powers*, at commit `da599f2cecbc41da346df8a6f7af76ef37f27771`. Source

[rh-sym / build/main.tex](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex)

The argument below extends the central-frequency lower bound to all frequencies simultaneously. The key point is that the extra scalar thickness needed to make a signed perturbation admissible costs nothing in the limit if it is spread over nonresonant translates. The scalar zeta factor has no central zero.

## 1. An inequality at fixed width

Write a profile in the notation of (11.1) as
```math
e^{x/2}P(x,\gamma)=a(x)+4\langle\gamma,f(x)\rangle ,
 \qquad a\ge8|f|,
```
where $`a,f`$ are real scalar and real four-vector step functions of bounded support. Use a finite common partition into open intervals, ignoring endpoints. We allow intervals shorter than one. The short interval bound (11.5) applies directly to each nonzero step by using the square of its angular polynomial divided by $`a^2`$, which lies in $`[1/4,9/4]`$. Thus the pieces, and their finite maximum $`P`$, are regular. Put
```math
{\cal E}_w(P)=-d(K_w(P))-(w-\mu(P))\nu(P),\qquad w>\mu(P).
```
In particular this subscript is the actual width. The paper sometimes uses excess width in the energy argument.

For $`\widehat g(u)=\int g(x)e^{iux}\,dx`$, set
```math
{\cal B}(P)=\tfrac12\sum_{u\in Z_0}|\widehat a(u)|^2+
                  \sum_{u\in Z_E}\|\widehat f(u)\|^2 .
```
The multisets are the signed ordinates of the nontrivial zeros of zeta and of the completed elliptic function on their respective central lines, repeated with multiplicity. They include the $`r`$ central zeros of the latter. Both sums converge, by the step-function bound $`O_P(1/|u|)`$ and the reciprocal-square sum in §11.3.

**Claim.** For every admissible width
```math
{\cal E}_w(P)\ge {\cal B}(P).            \tag{1}
```

Here is the comparison needed to prove this. Fix a compact interval containing the template support. Form $`Q`$ from $`n`$ disjoint translated copies of the template, replacing $`(a,f)`$ on copy $`j`$ by $`(A_j a,B_j f)/n`$ in the translated coordinate. Assume $`A_j\ge |B_j|`$ and $`\sup_j A_j\le M`$. The copies have shifts $`jD`$ for $`1\le j\le n`$, with $`D`$ greater than the diameter plus one. We may either keep $`P`$ at shift zero or take the initial profile to be zero, denoted by $`P_*`$ in either case. Uniformly for $`w>\mu(P_*+Q)`$,
```math
{\cal E}_w(P_*+Q)-{\cal E}_w(P_*)\le
 {\cal B}(P_*+Q)-{\cal B}(P_*)+O_{P,M}(1/n).                 \tag{2}
```

To verify (2), use the Increment of cost lemma (source line 47025) with the weights one, average by the four right translations as in (12.1), and add the exact change in $`\mu\nu`$ before making any estimates. This leaves the change in $`S`$ of (12.1) and the following errors.

* Partition each copy into the same bounded number of short intervals. The sum of the upper bounds for $`\xi(Q_I)`$ is $`O_{P,M}(1/n)`$ by (11.5) and quadratic scaling, including when $`A_j`$ tends to zero. A zero piece costs zero.
* The star in (11.4) omits mixed terms at only finitely many primes fixed by $`P`$. The rescaled new profile is bounded by $`O_{P,M}(1/n)`$ everywhere. Its overlap with the fixed old profile is $`O_{P,M}(1/n)`$ at every lag. Sum over the powers of those primes using (11.10). The omitted primes in passing from (12.1) to the unmodified measures (11.7) also have finite total variation. This time the new-new overlap is bounded by the squared $`L^2`$ norm, again $`O_{P,M}(1/n)`$.
* For the unmodified measures, apply the second primitive from the proof of the Rectangle estimate lemma (source line 47137), retaining the paired zero terms. For one pair of elliptic ordinates $`\pm u`$ its primitive is $`2(1-\cos ux)/u^2`$. The second derivative gives $`2\cos ux`$, precisely the two Fourier terms. The scalar coefficient is half this, and the central quadratic contributes $`r\|\widehat f(0)\|^2`$. The rectangle formula justifies this on steps without differentiating the series pointwise.
* After the zero terms are removed, each primitive is a linear multiple of $`|x|`$ plus a constant multiple of $`\sum_{k\ge0}(1-e^{-r_k|x|})/r_k^2`$ with $`r_k=(\alpha+k)/\beta>0`$, as in §11.3. On one copy the four-corner formula bounds the remaining pairing by a constant times the squares of its coefficients. On distinct copies the linear and constant terms cancel in the four corners and the remainder is $`O_P(e^{-c |i-j|D})`$ before including coefficients, for some $`c>0`$. Thus the new-new terms sum to $`O_{P,M}(1/n)`$, and so do the old-new terms. Old-old terms have already canceled.

This proves (2). In particular no bound on the comass of the new profile has entered the error.

## 2. Canceling finitely many frequencies

Take finite sets $`U_0,U_E`$ of distinct positive ordinates from the two lists. Choose $`D`$ as above with the extra property that $`u\mapsto e^{iuD}`$ is injective on the union of the two sets of **all** signed ordinates and zero, disregarding multiplicities. The excluded spacings are countable. Use
```math
\begin{split}
 B_j&=-1-2\sum_{v\in U_E}\cos(vjD),\\
 A_j&=1+2|U_E|+2|U_0|-2\sum_{v\in U_0}\cos(vjD).
 \end{split}
```
Here $`A_j\ge 1+2|U_E|\ge|B_j|`$, so each new step satisfies $`A_j a\ge 8|B_j f|`$, and $`A_j\le1+2|U_E|+4|U_0|`$. The new mass is $`O_{P,M,D}(1/n)`$ by the factor $`e^{-jD/2}`$, so the original width remains admissible. At frequency $`u`$ the new angular transform is the old one times
$`n^{-1}\sum_j B_j e^{iujD}`$. The finite geometric sum tends to $`-1`$ for the elliptic center and the selected signed elliptic frequencies, and to zero at the other elliptic frequencies. For the scalar transform the corresponding average using $`A_j`$ tends to $`-1`$ at the selected signed scalar frequencies and zero at the remaining scalar zeros. The large constant in $`A_j`$ has no contribution since $`\zeta(1/2)\ne0`$.

Boundedness of the multipliers permits dominated convergence. Nonnegativity of the energy of $`P+Q`$ in (2) now bounds the energy of $`P`$ below by the sum of all the canceled terms, counting their multiplicities. Exhausting both lists proves (1). Coincidences between the two spectra cause no difficulty since the two multipliers are separate.

## 3. Equality after averaging translates

Let $`\tau_y`$ translate the **rescaled** profile, i.e. translate the pair $`(a,f)`$ by $`y`$, and put
```math
Q_{n,D}=\frac1n\sum_{j=1}^n\tau_{jD}P.
```
For every $`b>0`$, the following expression uses only degrees, masses and comasses in the geometric system.
```math
{\cal G}(P):=\lim_{n\to\infty}\limsup_{D\to\infty}
             {\cal E}_{\mu(Q_{n,D})+b}(Q_{n,D})
           ={\cal B}(P).                                      \tag{3}
```
Indeed, (1) and (2) with zero initial profile give a two-sided error between zero and $`C_P/n`$ for the difference of energy and spectral sum. The latter is at most $`{\cal B}(P)`$ by the triangle inequality. For fixed $`n`$, its limsup is exactly $`{\cal B}(P)`$. For any finite set of frequencies, arbitrarily large positive integral $`D`$ make their phases simultaneously as close to one as desired, by simultaneous approximation or an exact period. All omitted terms are nonnegative. Taking finite sets of successively larger spectral weight proves the assertion. The spacing needed for this lower estimate may be resonant. The generic spacing in §2 was used only to establish (1).

## 4. An exact determinant in terms of geometric degrees

Let $`P_{x,v}`$ have $`(a,f)=(8,v)1_{(0,x)}`$, for a real unit vector $`v`$ or the zero vector. Fix a unit vector $`e`$ and take
```math
B(x)={\cal G}(P_{x,e})-{\cal G}(P_{x,0})-rx^2
     =4\sum_{\substack{u\in Z_E\\u>0}}\frac{1-\cos(ux)}{u^2}.
```
In particular $`B`$ is bounded and nonnegative. For $`s>0`$ define
```math
D(s)=\frac12\int_0^\infty B(x)
           \left(\int_0^s t^2 e^{-tx}\,dt\right)dx .
```
It is important to use the difference after taking (3) for each profile. Tonelli and
$`\int_0^\infty e^{-tx}(1-\cos ux)dx=u^2/(t(t^2+u^2))`$ give
```math
D(s)=\sum_{u>0}\log(1+s^2/u^2).
```
Thus, for $`\alpha=\sqrt{N_E}/(2\pi)`$, $`C_E=L^{(r)}(E,1)/r!`$,
```math
\boxed{\displaystyle \log C_E
   =\lim_{s\to\infty}\left(s\log\alpha+\log\Gamma(1+s)
                      -r\log s-D(s)\right).}                  \tag{4}
```
Indeed the order-one Hadamard factorization of the completion at $`1+s`$, pairing opposite zeros, is
$`\alpha C_E s^r\exp D(s)`$. The functional equation removes the exponential linear factor. Dividing by $`\alpha s^r`$ and using $`L(E,1+s)\to1`$ gives (4). At finite $`s>1/2`$ the term to add inside the parentheses to obtain $`\log C_E`$ exactly is $`+\log L(E,1+s)`$. The factor $`\frac12`$ in $`D`$ accounts for the signed spectrum, independently of the half weight on the scalar spectrum that already canceled.

The right side of (4) can therefore be defined using only geometric restriction energies, the conductor, and the rank. To obtain strong BSD we still need to evaluate it as
```math
\log\Omega_E + \log\operatorname{Reg}_E + \sum_p\log c_p
   +\log\#\mathrm{Ш}(E/\mathbb Q)-2\log\#E(\mathbb Q)_{\rm tors}.
```
No identification of the integral lattice or the finite cohomology group is contained in the Fourier cancellation. An isometry of real spaces alone cannot fix a covolume since passage to a sublattice of index $`m`$ multiplies its squared covolume by $`m^2`$.
