# Common divisors of the coefficients at conductor 1088

Use $`M=19\cdot43\cdot B`$ and the full sign space $`X`$ from [`tor-examples.md`](tor-examples.md). The $`k`$ prime factors of $`B`$ belong to $`\mathcal P`$, with $`k`$ even. Write $`\epsilon`$ for the quartic symbol of [`tor-colors.md`](tor-colors.md). In this note, $`\nu(Z)`$ means the minimum of the two-adic valuations of the coefficients of $`Z`$ in the group basis. It differs from the augmentation order computed in that example.

Under the rank-zero inputs in [`tor-signs.md`](tor-signs.md),
```math
\nu(Z_M)=1\quad\Longleftrightarrow\quad\epsilon(B)=0 .             \tag{1}
```
This shows the raw coefficient bound of the torsion note is sharp in arbitrarily large dimension. Under the additional exact rank-zero input in §3 of the quartic symbol note,
```math
\nu(\widetilde Z_M)\ge\min(4,1+k/2)
      \qquad\text{with equality for }k=0,2,4.                    \tag{2}
```
For instance, for infinitely many choices of $`B`$ all of whose primes have bit zero, the inclusion-exclusion correction changes the coefficient valuations from one to at least four. The exact augmentation order in either case is $`k+2`$.

## 1. The uncorrected symbol

Every $`q\mid B`$ has $`a_q\equiv2\bmod4`$. If omitted, its factor $`a_q-2\chi_D(q)`$ is divisible by four. At 19 and 43 one has $`a_q\equiv0\bmod4`$, so the two raw omission factors have valuation one apiece. Hence the only possible nonzero bits of $`2^{-(k+2)}\chi_D(Z_M)`$ are at $`D=M`$, where the bit is one, and $`D=B`$, where it is $`\epsilon(B)`$ by (4) of the quartic symbol note. For $`B=1`$ this last bit is zero by the trivial evaluation. Fourier inversion divides by $`2^{k+1}`$. Modulo two every coefficient after division by two is therefore $`1+\epsilon(B)`$. This proves (1).

## 2. The corrected evaluations through precision eight

Let $`H`$ be the set of even subsets $`J`$ of the primes of $`B`$, and write $`b_J=\prod_{p\in J}p`$, $`m_0=19\cdot43`$. For $`D\in X`$ put
```math
v(D)=2^{-k-2}\chi_D(\widetilde Z_M)\in\mathbb Z_2 .
```
The characters containing exactly one of 19 and 43 have negative sign, so $`v(D)=0`$. Write $`h_q=\#E(\mathbb F_q)`$ and let $`\chi_D(q)`$ denote a multiplicative sign for $`q\nmid D`$.

First take $`D=m_0 b_J`$. The twist has rank zero and trivial two-primary group. Rational torsion has order two. Indeed two different primes of ramification with original good reduction exclude odd torsion, by inertia acting by negation at a prime different from the possible torsion prime. The split condition at two preserves its component number, and at 17 the component number is one. Thus the exact rank-zero input gives
```math
z_0(D)/2^{|J|+2}\equiv1\pmod8 ,
```
since the order of the finite odd group is a square. For $`q\mid B`$ put $`c_q=-h_q/2`$, an odd integer. The corrected factor at an omitted $`q`$, divided by two, is $`c_q+1-\chi_D(q)`$. Therefore
```math
v(m_0 b_J)\equiv
              \prod_{q\mid B/b_J}(c_q+1-\chi_{m_0 b_J}(q))
                        \pmod8 .                                  \tag{3}
```

Write $`x_q=1_{q\in J}`$. There exist a sign $`C`$, signs $`\delta_q`$, and a polynomial $`P`$ over $`\mathbb F_2`$ of degree at most two in these bits, such that
```math
v(m_0 b_J)\equiv
       C(-1)^{|J|/2}\prod_{q\in J}\delta_q\, (1+4P(x))\pmod8.      \tag{4}
```
For a fixed odd $`c_q`$ the unit $`c_q+1-\chi_D(q)`$ agrees modulo four with $`c_q\chi_D(q)`$. On choosing the sign of $`c_q\bmod4`$, the remaining ratio modulo eight is $`1+4l_q`$ with $`l_q`$ affine in the bit of $`\chi_D(q)`$. For an omitted prime the latter bit is affine in $`x`$ by quadratic reciprocity or by the product formula for the character. Extend it using the same product with the $`q`$-coordinate omitted. The resulting correction $`\sum_q(1-x_q)l_q`$ has degree at most two. The constant signs of $`c_q`$ and of $`(m_0/q)`$ over omitted primes contribute only a constant times a character. Finally
```math
\prod_{\substack{p\in J\\q\mid B/b_J}}(p/q)=
     \prod_{p\in J}\prod_{\substack{q\mid B\\q\ne p}}(p/q)
           \prod_{\{p,q\}\subset J}(p/q)(q/p).
```
All these primes are three modulo four. The last product is
$`(-1)^{\binom{|J|}{2}}=(-1)^{|J|/2}`$, proving (4).

Now take $`D=b_J`$. Both 19 and 43 are omitted. Their corrected factors are divisible by four. The factors after division by four have bits $`1+\ell_{19}(J)`$ and $`\ell_{43}(J)`$ respectively, where $`(-1)^{\ell_q(J)}=(b_J/q)`$. This follows from $`h_{19}=28,\ h_{43}=40`$. The remaining omitted primes contribute odd units after division by two. Equation (4) of the quartic symbol note gives
```math
v(b_J)\equiv4\epsilon(b_J)(1+\ell_{19}(J))\ell_{43}(J)
                          \pmod8.                                \tag{5}
```
It also holds at the empty set. The polynomial multiplying four has degree at most three.

## 3. Inversion

For each group element the corresponding coefficient of $`\widetilde Z_M`$, divided by two, is a signed sum of (4) and (5) over $`J\in H`$. In either family the signs are a constant times a character of $`H`$. The sign multiplying (4) can realize every character of $`H`$, since a linear form on this subspace extends to $`X`$.

For the main term the sum up to sign is
```math
\sum_{J\in H}(-1)^{|J|/2}\prod_{q\in J}\eta_q
               =\Re\prod_{q\mid B}(1+i\eta_q)
                       \in\{0,2^{k/2},-2^{k/2}\},                 \tag{6}
```
where $`\eta_q`$ are signs. This follows by expansion. For $`k=2,4`$ both zero and a nonzero value occur by varying one sign from a balanced set. For $`k=0`$ the sum is one.

The remaining terms of (4) and (5) are multiples of four. Modulo eight their sum does not depend on the character. For $`k\ge6`$ it vanishes modulo eight since both polynomials have degree less than $`\dim H=k-1`$. Indeed the sum of each such monomial over a binary vector space is even after substituting linear coordinates. For $`k=4`$ the correction can add a common four to (6) modulo eight. Since both zero and four occur in (6), the minimum valuation of the corrected sums is then exactly two. For $`k=2`$ the sums have minimum valuation one. Restoring the factor two proves (2).

The finite computations in [`tor-examples.py`](../checks/tor-examples.py) check the quartic-symbol predictions against modular symbols. The additional tests in [`tor-coefficients.py`](../checks/tor-coefficients.py) check (3)–(6) using actual point counts and the residue representatives in the proof. They cover 32,738 character sums on 61 prime lists, including lengths through ten. Only the first program evaluates modular symbols. The coefficient argument itself only uses precision eight and gives no all-prime assertion about a real leading term.
