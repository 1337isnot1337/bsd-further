# A common character law for modular symbols and the height determinant

Calculation. At every large good prime we construct one probability law on finite characters of Poincaré extensions with a common even restriction to the torus. The analytic first moment gives the normalized leading coefficient after rescaling. Under the same law a character determinant converges in mean square, after rescaling, to the real regulator. Neither constant is used to form the weights. Equality with the required multiplier remains open.

## 1. Setup

Use [`symbols.md`](symbols.md) (1)–(2) and [`rational.md`](rational.md) §§1–4. Suppose that the free and analytic ranks of $`E/\mathbb Q`$ coincide at $`r\ge1`$. Write $`C_E=L^{(r)}(E,1)/r!`$, and use the full real period $`\Omega_E`$. Let $`P_1,\ldots,P_r`$ be a basis modulo torsion with Gram matrix $`B`$ for the full canonical logarithmic $`x`$-height, $`R_E=\det B`$. For the Poincaré extension $`1\to\mathbb G_m\to G_i\to E\to0`$ attached to $`P_i`$, take the lifts $`W_{ij}`$ of $`bP_j`$ with all finite local log norms zero. Their real log norms are $`-b B_{ij}`$. Use $`b`$ enlarged as in §4 of the rational note.

Take $`q\to\infty`$ through good primes outside the fixed support and put
```math
L=\tfrac14\log\log q,\quad Y=e^L,\quad
 t=L^{-1/(8r)},\quad m=\lfloor L^{1/(16r)}\rfloor,\quad
 H=\lceil Y^2\rceil,\quad J=\lceil L^2\rceil.
```
At $`X_j=mbP_j`$ choose a section from the compact cover in the rational note for each $`i`$. Put $`Z_{ij}=s_i(X_j)`$ and $`w_{ij}=[m]W_{ij}-Z_{ij}\in\mathbb Q^\times`$. We have
```math
\log |w_{ij}|=-mbB_{ij}+O_E(1),\qquad
                 \log\operatorname{ht}(w_{ij})=O_E(m^2).          \tag{1}
```
The first estimate uses the bounded real log norm of the section. The second follows from (5) of the rational note and quadratic growth of the heights of the translates. That divisor calculation needs $`X_j`$ on the connected model at finite primes, which holds by choice of $`b`$. It does not require $`X_j=O\bmod q`$. Every prime of the numerator or denominator is below $`\exp(O_E(m^2))<Y`$. The sections therefore have reduction in the extension since the normalized lifts and toric quotients do. All character arguments below use reduction at $`q`$.

## 2. Probability law

For $`a`$ in the closed unit disk put
```math
F_N(z;a)=\sum_{|j|\le N}\left(1-\frac{|j|}{N+1}\right)
                       |a|^{|j|}e^{-ij\arg a}z^j
              \qquad(|z|=1),\qquad F_N(z;0)=1.
```
These are nonnegative Fejér means of the Poisson kernel, extended to the boundary by continuity. Take $`\chi`$ uniform among even characters of $`\mathbb F_q^\times`$, and conditional on it take independent uniform extensions $`\chi_i`$ to $`G_i(\mathbb F_q)`$. Each set of extensions is a torsor for the character group of $`E(\mathbb F_q)`$ by Hilbert 90 and finite abelian duality. Independently take $`u\in\mathbb R`$ with an even nonnegative Schwartz probability density $`g`$ whose transform
```math
\widehat g(y)=\int_\mathbb R g(u)e^{-i_{\rm c}uy}\,du,\qquad i_{\rm c}=\sqrt{-1},
```
is smooth and supported in $`[-1/2,1/2]`$. The normalized square of the inverse Fourier transform of a nonzero even real smooth bump supported in $`[-1/4,1/4]`$ works. Set $`\theta=t+u/L`$. Multiply this joint law by
```math
\prod_{p\le Y}F_H(\chi(p);p^{i_{\rm c}\theta})
          \prod_{i,j} F_J(\chi_i(Z_{ij});1).                      \tag{2}
```
The weight has **exact mean one** for all large $`q`$. Write $`\mathbb E_q`$ for expectation with the new law.

Indeed, in row $`i`$ the conditional mean of $`\prod_j\chi_i(Z_{ij})^{e_j}`$ under the initial law vanishes unless $`\sum_j e_jmbP_j=O\bmod q`$. For a nonzero tuple with $`|e_j|\le J+2`$ this sum is a nonzero rational point with $`x`$-height $`O_E(m^2(J+2)^2)=o(\log q)`$. Reduction to the origin would require $`q`$ to divide the denominator. Thus each row of weights has conditional mean one, and the section values have the independent circle Fejér moments through degree two in each variable for every $`\chi`$.

Each monomial in the first product is $`\chi(c)`$ for a positive rational $`c`$ of log height $`O(HY\log(2Y))=o(\log q)`$. Its even-character mean requires $`c=\pm1\bmod q`$, hence $`c=1`$ over the rationals. Unique factorization leaves just the constant term. The conditional law of $`\chi`$ given $`u`$ uses the first product alone, and $`u`$ still has density $`g`$.

## 3. Arithmetic evaluation

The random matrix
```math
D_{ij}=\frac{1-\chi_i([m]W_{ij})}{i_{\rm c} b m t}
          \qquad(i_{\rm c}=\sqrt{-1})
```
obeys
```math
\mathbb E_q|\det D-R_E|^2=o(1).                \tag{3}
```
Here $`i_{\rm c}`$ separates the imaginary unit from a row label. For any rational $`w=w_{ij}`$ the orthogonality calculation in §2 gives
```math
\mathbb E_q\chi(w)
     = e^{i_{\rm c}t\log|w|}
        \widehat g(\log|w|/L)\prod_{p\mid w}
                       \left(1-\frac{|v_p w|}{H+1}\right).
```
The product uses every prime of the numerator or denominator. Indeed (1) puts them all below $`Y`$ with exponents smaller than $`H`$, and the extra $`w`$ leaves the log height $`o(\log q)`$. The real factor on the right is $`1+O_E((L^{-1}+H^{-1})m^2)`$ by smoothness at zero and $`\sum |v_p w|\log p\ll_E m^2`$. The section factor $`\chi_i(Z_{ij})`$ has conditional mean $`1-1/(J+1)`$. Using $`|z-1|^2=2-2\Re z`$ on the unit circle,
```math
\mathbb E_q|\chi_i([m]W_{ij})-e^{i_{\rm c}t\log|w_{ij}|}|^2
                          \ll_E(L^{-1}+H^{-1})m^2+J^{-1}.
```
The determinant on bounded matrices is Lipschitz with constant depending only on the dimension and bound. Hence we can replace the characters by these deterministic phases in (3), with squared error
```math
O_E\left(\frac{(L^{-1}+H^{-1})m^2+J^{-1}}{(mt)^{2r}}\right)
                        =O_E(L^{-1/4}).
```
For the replaced entries (1) and elementary Taylor expansion give $`B_{ij}+O_E(1/m+mt)`$. This proves (3) without any analytic prime hypothesis.

## 4. The analytic moment with Poincaré factors

Let $`S(a/q)`$ be the real modular symbol in units of $`\Omega_E`$ and $`\Theta_q=\sum_{a\in\mathbb F_q^\times}S(a/q)[a]`$. Define
```math
M_q(\chi)=\frac{\tau(\bar\chi)}q\,\chi(\Theta_q),\qquad
    \tau(\bar\chi)=\sum_{a\ne0}\bar\chi(a)e^{2\pi i_{\rm c} a/q}.
```
For nontrivial even characters this is $`L(E,\bar\chi,1)/\Omega_E`$. The trivial character gives zero by the positive rank Hecke relation. In marked contrast to a bound on the absolute moment, we can evaluate the following complex averages with exponential accuracy in $`L`$.

For an integral array $`e=(e_{ij})`$ put
```math
Z_e(\chi_\bullet)=\prod_{ij}\chi_i([m]W_{ij})^{e_{ij}},
       \qquad w_e=\prod_{ij}|w_{ij}|^{e_{ij}},\qquad
       p_e=\prod_{ij}(1-|e_{ij}|/(J+1)).
```
For all arrays with $`\max |e_{ij}|\le L^{1/2}`$, uniformly for large $`q`$,
```math
\boxed{\displaystyle
       \mathbb E_q[M_q Z_e]
         =\frac{p_e}{\Omega_E}\int_\mathbb R g(u)
                  w_e^{i_{\rm c}\theta} L(E,1+i_{\rm c}\theta)\,du
                                     +O_E(e^{-L}).}               \tag{4}
```
In particular no estimate on zeros or on prime sums is required. The same assertion without $`M_q`$ holds with $`L(E,1+i_{\rm c}\theta)/\Omega_E`$ replaced by one.

**Proof.** The section calculation in §2 works unchanged for the enlarged output frequencies since $`m^2(J+L^{1/2})^2=o(\log q)`$. Thus averaging over the extensions first replaces $`Z_e`$ by $`p_e\chi(w_e)`$. Also $`\log\operatorname{ht}(w_e)=O_E(L^{1/2}m^2)=o(L)`$ uniformly.

Under the initial uniform law for $`\chi`$, orthogonality gives the exact identity
```math
\mathbb E_{\rm unif}[\chi(c) M_q]
              =\frac2q\sum_{a\ne0} S(a/q)e^{-2\pi i_{\rm c}ca/q}
              =2 A_q(c).                                        \tag{5}
```
Indeed the Gauss variable equals either $`ca`$ or $`-ca`$, and the symbol is even. The estimate (2) of [`symbols.md`](symbols.md) states
```math
2A_q(c)=\frac{a_{|n|}}{|n|\Omega_E}
                    +O_{E,\epsilon}(q^{-1/4+\epsilon}),
                   \qquad n\equiv c\bmod q,\quad |n|\le q/2
```
for a unit, with $`a_j`$ the newform coefficients. If $`c`$ is a positive rational of log height $`o(\log q)`$ and is not an integer, $`|n|\ge q^{1-o(1)}`$ by clearing its denominator. Thus the main term is $`O_E(q^{-1/2+o(1)})`$ in that case. If $`c`$ is integral, $`n=c`$ for large $`q`$.

Expand the prime product in (2). Each monomial is indexed by $`c=w_e\prod_{p\le Y}p^{j_p}`$, $`|j_p|\le H`$, and has coefficient
```math
(c/w_e)^{-i_{\rm c}\theta}
                    \prod_{p\le Y}(1-|j_p|/(H+1)).
```
All these $`c`$ have log height $`o(\log q)`$, uniformly. There are at most $`(2H+1)^{\pi(Y)}=q^{o(1)}`$ monomials. Apply (5), discarding all noninteger main terms with the stated errors. Integrating in $`u`$ restricts the remaining $`n=c`$ to $`|\log(n/w_e)|\le L/2`$, since it inserts $`\widehat g(\log(n/w_e)/L)`$. In particular $`1\le n\le e^{L/2+o(L)}<Y`$, so **every** such $`n`$ occurs once with $`j_p=v_p(n/w_e)`$ and $`\sum_p |j_p|\ll L`$. Removing the Fejér factors costs at most
```math
O_E\left(\frac L{H+1}\sum_{n\le e^{L/2+o(L)}}
                                \frac{\mathrm d(n)}{\sqrt n}\right)
                             =O_E(e^{-L}),
```
where $`\mathrm d(n)`$ is the divisor function. We are left with $`p_e/\Omega_E`$ times
```math
\sum_{n\ge1}\frac{a_n}{n}(n/w_e)^{-i_{\rm c}t}
                           \widehat g(\log(n/w_e)/L).
```
This equals the integral in (4) exactly. In that integral shift $`u`$ to $`\Im u=-L`$ for fixed $`q`$. The compact smooth Fourier support makes $`g`$ entire and rapidly decreasing on each fixed horizontal strip. The elliptic $`L`$-function is entire and polynomially bounded on the relevant vertical strip. Now the Dirichlet series has real part 2 and is absolutely convergent. Integrate each term and move its line back, proving the identity. No Dirichlet series at real part one was used. Without $`M_q`$, only $`c=1`$ survives and the Fejér omission costs $`O_E(L/H)`$, as required.

## 5. A positive law for the unmodified symbol and the determinant

For this part take $`L\to\infty`$ as a free parameter, retaining all definitions except the equality $`L=\frac14\log\log q`$. Choose a prime $`q`$ with
```math
q\equiv1\pmod{N\prod_{p\le Y}p^H},\qquad
                                   \log q\ge e^{4L},              \tag{6}
```
where $`N`$ is the conductor. There are arbitrarily large such primes for each $`L`$ by Dirichlet. The estimates through (5) remain valid since only this lower bound on $`\log q`$ was used.

We have the exact identity under (2)
```math
\mathbb E_q\chi(\Theta_q)=0.              \tag{7}
```
For each frequency $`c=a/b'>0`$ in lowest terms from (2), the uniform even-character mean of $`\chi(c)\chi(\Theta_q)`$ is $`2 S(n/q)`$, $`n\equiv b'/a\bmod q`$. Put $`k=(1-q)/(ab')`$, an integer divisible by $`N`$ by (6). The parabolic matrix
```math
\gamma=\begin{pmatrix}1+ab'k & (b')^2 k\\
                                  -a^2k & 1-ab'k\end{pmatrix}
                       \in\Gamma_0(N)
```
takes 0 to $`(b')^2k/q`$ with numerator reducing to $`b'/a`$. The primitive $`F`$ of the cusp form has $`F(\gamma z)-F(z)`$ constant. This constant is zero by taking the limit at the fixed cusp of the parabolic, where $`F`$ extends in the cusp parameter by cuspidality. Thus $`F(\gamma0)=F(0)=0`$ by positive analytic rank. This proves (7) term by term.

Set $`B_q(\chi)=\Re\tau(\bar\chi)/q`$, bounded in absolute value by $`q^{-1/2}`$ even for the trivial character. We claim
```math
\mathbb E_q[B_q(\chi)\chi(\Theta_q)]
             =(i_{\rm c}t)^r\left(C_E/\Omega_E+o(1)\right).       \tag{8}
```
For the first half of the real part use (4) with $`e=0`$. For the conjugate half $`\overline{\tau(\bar\chi)}=\tau(\chi)`$ by evenness. The uniform mean at frequency $`c`$ is now $`2(-1)^r A_q(N/c)`$. Indeed the Gauss variable is $`\pm(ca)^{-1}`$ in the sum indexed by $`a`$. Substitute $`a'=-1/(Na)`$ in the multiplicative residue group and use $`S(a/q)=(-1)^r S(a'/q)`$ by the Fricke identity in the proof of (2) of the symbols note.

The proof of (4) now selects $`n=N/c`$ integral. The character weight is $`c^{-i_{\rm c}\theta}=N^{-i_{\rm c}\theta}n^{i_{\rm c}\theta}`$ times its Fejér factors. After integration $`n\le Ne^{L/2}`$, and all these terms are available since $`N`$ is fixed. The conjugate half therefore gives, before multiplication by $`1/2`$,
```math
\frac{(-1)^r}{\Omega_E}\int g(u)N^{-i_{\rm c}\theta}
                                L(E,1-i_{\rm c}\theta)\,du
                                      +O_E(e^{-L}).
```
Both integrals have the same leading term in (8). Taylor expand at the center using $`t\to0`$, $`Lt\to\infty`$. The part $`|u|>Lt/2`$ is negligible to arbitrary powers of $`t`$ by rapid decay and polynomial vertical growth. No hypothesis on locations of zeros is used.

For any fixed real $`\lambda`$ let $`\mathbb E_{q,\lambda}`$ use (2) tilted by
```math
\frac{1-\lambda B_q(\chi)}{1-\lambda\mathbb E_q B_q}.
```
It is a positive probability law for large $`q`$. The Radon–Nikodym derivative differs uniformly from one by $`O_\lambda(q^{-1/2})`$. By (3), (7) and (8),
```math
\boxed{\displaystyle
   \frac{\mathbb E_{q,\lambda}\chi(\Theta_q)}{(i_{\rm c}t)^r}
       \longrightarrow -\lambda C_E/\Omega_E,\qquad
   \mathbb E_{q,\lambda}|\det D-R_E|^2\longrightarrow0.}          \tag{9}
```
This also proves that the unscaled absolute first moment $`\mathbb E_q|\chi(\Theta_q)|`$ is at least $`(C_E/\Omega_E+o(1))\sqrt q\,t^r`$ when $`C_E>0`$, by (8). Very small changes in the law matter for the symbol.

## 6. A finite augmentation test under the common law

Form the finite abelian group
```math
\mathcal G_q=\left(\bigoplus_{i=1}^r G_i(\mathbb F_q)\right)
     \Big/\{(z_i)\in(\mathbb F_q^\times)^r:\prod z_i=1\}.
```
Each torus maps to the same embedded $`C_q=\mathbb F_q^\times`$. The tuples of characters in §2 are characters of this group trivial on the common $`-1`$. Let $`I_q`$ denote its group-ring augmentation ideal over $`\mathbb Z`$, and write $`h_q=\#E(\mathbb F_q)`$. Suppose Sha is finite and put $`g_E=\#\mathrm{Ш}(E)\prod_p c_p(E)/d^2`$ with $`d=\#E(\mathbb Q)_{\rm tors}`$. In $`\mathbb Q[\mathcal G_q]`$ form
```math
\mathcal B_q=q(bm)^r\Theta_q+
             g_E h_q\det\big(1-[[m]W_{ij}]\big)_{i,j=1}^r .         \tag{10}
```
The outer brackets give group elements in the ring. The common law with $`\lambda=1`$ tests precisely the desired comparison:
```math
\lim_{L\to\infty}
    \frac{\mathbb E_{q,1}\chi_\bullet(\mathcal B_q)}
                {q(i_{\rm c} bmt)^r}
        =-C_E/\Omega_E+g_E R_E,                                  \tag{11}
```
since $`h_q/q\to1`$. Importantly, the coefficients in (10) are independent of $`\lambda`$.

Let $`D_0`$ be a fixed integer clearing denominators of the symbols and $`g_E`$, and $`J_q`$ the augmentation ideal for $`C_q`$. Suppose the single-prime comparison
```math
D_0 b^r\Theta_q\in J_q^r,\qquad
 D_0 b^r\Theta_q\equiv (-1)^{r+1}D_0 g_E\mathcal R_q^\circ
                                     \pmod {J_q^{r+1}}             \tag{12}
```
holds, with tensor classes mapped by products of augmentation differences. This has the shape tested in [`finite-tests.md`](finite-tests.md). We do not assume it in (11). Then
```math
D_0\mathcal B_q\in I_q^{r+1}.             \tag{13}
```
Indeed (1)–(3) of the rational note and column multilinearity give
```math
\mathcal R_q^\circ\longmapsto
                  h_q\det([W_{ij}]-1)\quad\bmod I_q^{r+1}.
```
One uses $`WU`$ with $`U`$ a basis of relations among the original reduced points and $`[E(\mathbb F_q):\langle\overline P_j\rangle]\det U=h_q`$. Also $`[[m]W]-1\equiv m([W]-1)\bmod I_q^2`$. Multiplication by $`q`$ is the identity on the image of $`J_q^r/J_q^{r+1}`$, killed by $`q-1`$. These facts give (13) with the stated sign.

Even if (12) holds, (13) supplies no bound on the expectation of the varying element in (11). In particular, replacing 1 by $`\lambda`$ in the subscript of that expectation changes the answer to $`-\lambda C_E/\Omega_E+g_E R_E`$, with (10) and (13) unchanged. The change in the probability density is uniformly $`O_\lambda(q^{-1/2})`$. Thus positivity, concentration of the characters on the lifted points and the finite congruence do not replace an estimate specific to the real Gauss weight and the actual modular symbol.

## 7. The distribution at every large good prime

Return to §1, with no condition (6), and use only the untilted probability (2). For $`K`$ on $`\mathbb R/\mathbb Z`$ put
```math
U_q(K)=\frac1q\sum_{a\in C_q} K(a/q)[a],\qquad
 T_q(K)=\frac{\mathbb E_q\chi(U_q(K)\Theta_q)}{(i_{\rm c}t)^r}.
```
With $`dx`$ normalized Haar measure, for every $`s>3/2`$ one has
```math
\boxed{\displaystyle
 \left\| T_q-\frac{C_E}{\Omega_E}(\delta_0-dx)\right\|_{H^{-s}}
                                    \ll_{E,g,s} t.}              \tag{14}
```
In particular all fixed $`H^s`$ functions of integral one vanishing at zero give the same limit $`-C_E/\Omega_E`$. This uses neither (12) nor a choice of primes making the symbols vanish. The following stronger estimate gives the joint moments for individual modes.

Write $`e_j(x)=\exp(2\pi i_{\rm c}jx)`$. For any fixed $`0<\alpha<1/2`$, uniformly for $`1\le |j|\le e^{\alpha L}`$ and all output arrays in (4),
```math
\mathbb E_q[\chi(U_q(e_j)\Theta_q) Z_e]
   =\frac{(-1)^r p_e}{\Omega_E}\int_{\mathbb R}g(u)
       \left(\frac{w_e}{N|j|}\right)^{i_{\rm c}\theta}
               L(E,1-i_{\rm c}\theta)\,du+O_{E,g,\alpha}(e^{-L}). \tag{15}
```
For $`q\mid j`$ the left side vanishes because the sum over the torus kills the symbol of augmentation zero.

Indeed $`\chi(U_q(e_j))=\bar\chi(|j|)\tau(\chi)/q`$ for $`q\nmid j`$. After averaging the sections, each prime monomial at $`c=w_e\prod p^{j_p}`$ therefore gives $`2(-1)^r A_q(N|j|/c)`$, as in (8). The surviving integers $`n=N|j|/c`$ satisfy
```math
|\log(n w_e/(N|j|))|\le L/2,\qquad
                  n\le \exp((\alpha+1/2)L+o(L))<Y .
```
All of them occur once. Their exponents come from $`N|j|/(n w_e)`$, and the total number of prime factors with multiplicity in the numerator and denominator is $`O_E(L)`$. The Fejér omission costs $`O_E(LY^{-2}\sum_{n\le Y}\mathrm d(n)n^{-1/2})=O_E(e^{-L})`$. The contour shift of §4, in the opposite direction, proves (15).

Take the zero array. The Taylor expansion used in (8), now with the factor of absolute value one left intact, gives
```math
T_q(e_j)= \frac{C_E}{\Omega_E}(N|j|)^{-i_{\rm c}t}
         \widehat g(\log(N|j|)/L)
       +O_{E,g,\alpha}(t+(Lt)^{-1}),\qquad 1\le|j|\le e^{\alpha L}.
                                                                    \tag{16}
```
The normalized integrated error from replacing $`(t+u/L)^r`$ by $`t^r`$ is $`O((Lt)^{-1})`$ by the binomial theorem. Thus on these modes the difference from $`C_E/\Omega_E`$ is $`O_{E,g,\alpha}(t\log(2|j|))`$.

For the other modes, fix any $`\eta>0`$. Choose $`\alpha<1/2`$ sufficiently close to $`1/2`$. For $`e^{\alpha L}<|j|\le q^{1/10}`$, the height of $`N|j|/c`$ is at most $`q^{1/10+o(1)}`$ for the zero array. Noninteger arguments therefore have least signed representative of size at least $`q^{9/10-o(1)}`$. The uniform errors from (2) of the symbols note remain negligible after all $`q^{o(1)}`$ terms. For the integer contributions, each $`n\le N|j|e^{L/2}`$ occurs at most once, so
```math
|T_q(e_j)|\ll_{E,g}1+t^{-r}
                  (N|j|e^{L/2})^{1/2}\log(2N|j|e^{L/2})
                        \ll_{E,g,\eta}|j|^{1+\eta}.
```
Here $`1/2+1/(4\alpha)<1+\eta`$ by choice, allowing for logarithms. For $`|j|>q^{1/10}`$, each $`A_q`$ is bounded by (2) or vanishes, and the number of monomials times $`t^{-r}`$ is $`q^{o(1)}`$. The same polynomial bound follows. Summing the squares of the errors with weight $`(1+j^2)^{-s}`$ and $`0<\eta<s-3/2`$ proves (14), since the tail is exponentially small in $`L`$.

In (16), $`j`$ may depend on $`q`$. For example $`j=\lfloor\exp(\beta/t)\rfloor`$ for fixed $`\beta\ge0`$ gives the multiplier $`e^{-i_{\rm c}\beta}`$. One cannot drop control of the test functions even within the nonnegative family $`1-\cos(2\pi jx)`$, all of integral one and vanishing at zero.

## 8. Integral operators and a support criterion

Define a second distribution
```math
\mathscr D_q(K) =
 T_q(K)+g_E\frac{h_q}{q}\,\operatorname{aug} U_q(K)\,
                         \mathbb E_q\det D .
```
For each $`s>3/2`$, (3) and (14) give in $`H^{-s}`$
```math
\mathscr D_q \ \longrightarrow\
 \frac{C_E}{\Omega_E}\delta_0+
             \left(g_E R_E-\frac{C_E}{\Omega_E}\right)dx .          \tag{17}
```
Indeed $`q^{-1}\sum_{a\ne0}\delta_{a/q}\to dx`$ in that norm, by its Fourier coefficients. Under the rank and finiteness hypotheses in §§1,6, the strong formula is equivalent to support of this limit at zero. It suffices to show that $`\mathscr D_q(K)\to0`$ for **one** smooth probability density supported away from zero.

For $`K=1-\cos(2\pi x)`$ we have $`\operatorname{aug}U_q(K)=1`$ exactly. Also $`2q U_q(K)\in\mathbb Z[\zeta_q][C_q]`$. An integral construction over the ordinary integers gives the same comparison with no cyclotomic coefficients. Set
```math
B_q'=\lfloor(q-1)/3\rfloor,\quad x_l=1+(l\bmod B_q')
                     \quad(0\le l<q),\qquad
    V_q=\sum_{l_1,l_2,l_3=0}^{q-1}[x_{l_1}+x_{l_2}+x_{l_3}] .
```
The addition inside each bracket is ordinary addition and the displayed integer lies between 3 and $`q-1`$. Thus $`V_q\in\mathbb Z[C_q]`$ has nonnegative coefficients and augmentation $`q^3`$. Then
```math
\frac{\mathbb E_q\chi(V_q\Theta_q)}{q^3(i_{\rm c} t)^r}
                                     =-C_E/\Omega_E+O_E(t).        \tag{18}
```
To see this, interpolate $`q`$ times the discrete probability weights of $`q^{-3}V_q`$ by a trigonometric polynomial $`K_q`$ with frequencies $`|j|<q/2`$, including weight zero at $`0`$. Its coefficients are
```math
\widehat K_q(j)=\left(q^{-1}\sum_{l=0}^{q-1}
                                      e_{-j}(x_l/q)\right)^3 .
```
Each bin appears three times, with at most three extra terms in total. The geometric sum gives $`|\widehat K_q(j)|\ll(1+|j|)^{-3}`$ in the interpolation range. The $`H^2`$ norms are thus uniformly bounded. Use $`U_q(K_q)=q^{-3}V_q`$, $`K_q(0)=0`$, $`\widehat K_q(0)=1`$, and (14) with $`s=2`$.

One may even keep every coefficient of $`V_q`$ away from the additive origin. Replace $`B_q'`$ by $`\lfloor q/6\rfloor`$, and $`x_l`$ by $`\lfloor q/12\rfloor+1+(l\bmod B_q')`$. The sums divided by $`q`$ lie in $`[1/4,3/4]`$ and each bin appears six times with at most five extra terms. The same proof applies.

Form
```math
\mathcal C_q=(bm)^r V_q\Theta_q+
                 g_E q^2 h_q\det(1-[[m]W_{ij}]).
```
For either choice above we have
```math
\boxed{\displaystyle
   \frac{\mathbb E_q\chi_\bullet(\mathcal C_q)}
                             {q^3(i_{\rm c}bmt)^r}
       \longrightarrow g_E R_E-C_E/\Omega_E,\qquad
    \text{(12)}\ \Longrightarrow\ D_0\mathcal C_q\in I_q^{r+1}.}   \tag{19}
```
Indeed $`\mathcal C_q-q^2\mathcal B_q=(bm)^r(V_q-q^3[1])\Theta_q`$, and the new factor has augmentation zero. This leaves the same open comparison as (11) under an unchanged positive law at every large good prime. The implication from (12) is purely integral. It supplies no uniform estimate of the left side of (19).
