# A rational trace for the normalized leading coefficient

Work. This is a finite rational version of the quotient in [`global-characters.md`](global-characters.md) (7). There are no transcendental weights in its finite terms. The prime may be arbitrary in the indicated range. The argument assumes modularity, the additive estimate of [`symbols.md`](symbols.md) (2), and equality of the positive ranks. It does not assume a zero-free region, finiteness of Sha or a Mazur–Tate congruence.

## 1. Inputs and statement

Use the full real period $`\Omega_E`$, $`C_E=L^{(r)}(E,1)/r!`$, a basis $`P_i`$ modulo torsion and the determinant $`R_E`$ of the full logarithmic $`x`$-height pairing. Let $`k\to\infty`$ run over positive integers. Fix an integer $`A\ge1`$ specifying the accuracy and put
```math
Y=2^k,\quad M=Y^6,\quad D=k^A,\quad K_0=10(r+A+5),
                         \qquad q>Y^{40}
```
with $`q`$ a good prime. For a positive rational $`c`$, the integer $`\lfloor\log_2 c\rfloor`$ means the unique integer $`j`$ with $`2^j\le c<2^{j+1}`$. Thus every floor in the construction uses only integer comparisons. Put
```math
u(c)=\frac{\lfloor\log_2(c^M)\rfloor}{M},\qquad
   W(c)=u(c)^r\left(1-(u(c)/k)^{2A}\right)_+^{K_0}.
```
For a rational point put $`d_D(P)=D^{-2}\lfloor\log_2\operatorname{ht}(x([D]P))\rfloor`$, with height 1 at the origin. Here the multiplicative height is the maximum of the absolute coprime projective coordinates. Let
```math
B_D(i,j)=
          (d_D(P_i+P_j)-d_D(P_i-P_j))/4.
```
The bounded difference between canonical and naive logarithmic heights and polarization imply
```math
B_D=B/\log 2+O_E(D^{-2}).                       \tag{1}
```
In particular $`B_D`$ is nonsingular for large $`k`$.

In $`\mathbb Z[C_q]`$, $`C_q=\mathbb F_q^\times`$, define
```math
V_q=\sum_{a=1}^{q-1} 30a^2(q-a)^2[a]+q[1].
```
Its augmentation is exactly $`q^5`$ by summing powers. Use $`\Theta_q=\sum_a S(a/q)[a]`$ with the normalized real symbol from the symbols note. Write $`\operatorname{ct}`$ for the coefficient of the identity. Inversion of $`V_q`$ below denotes the involution $`[a]\mapsto[a^{-1}]`$ applied linearly, written $`V_q^\#`$. Define
```math
\begin{split}
 U_q(c)&= q^{-5}\operatorname{ct}\left([c]\Theta_q V_q^\#\right)
         =\frac1q\sum_{a=1}^{q-1}K(\{ca/q\}_q) S(a/q)
                      +q^{-4}S(\bar c/q),\\
 K(x)&=30x^2(1-x)^2\qquad(0\le x\le1).
 \end{split}                                                       \tag{2}
```
Here $`\{ca/q\}_q`$ denotes the representative of $`ca\bmod q`$ in $`[0,q)`$, divided by $`q`$, and $`\bar c`$ represents the inverse of $`c\bmod q`$. The fractions used in (2) have numerator and denominator prime to $`q`$.

The rational number
```math
\boxed{\displaystyle
    Q_{k,q}=\frac{2(-1)^{r+1}}{r!\det B_D}
       \sum_{\substack{c\in\mathbb Q_{>0}\\
                       \operatorname{ht}(c)\le Y^2}}
                                      W(c)\,U_q(c)
                =\frac{C_E}{\Omega_E R_E}+O_{E,r,A}(k^{-2A})}      \tag{3}
```
uses each reduced fraction once. In particular the weight $`W(c)/\det B_D`$ is the determinant of $`u(c)B_D^{-1}`$ times the indicated cutoff. It uses the same inverse pairing as (3)–(8) of the global character note. Formula (3) is intended for arithmetic comparison, not as an efficient numerical procedure with these scales.

## 2. Separating the rational frequencies

Put $`T=k\log 2`$,
```math
\phi(y)=y^r(1-y^{2A})_+^{K_0},\qquad
    W_0(c)=k^r\phi(\log c/T).
```
The Lipschitz bound gives $`W(c)=W_0(c)+O_{r,A}(k^{r-1}/M)`$. In (2) the uniform bound $`U_q(c)\ll_E1`$ follows from the absolutely convergent Fourier series of $`K`$ and the uniform additive bound (2) of the symbols note. The zero mode has symbol sum zero and the correction costs $`O_E(q^{-4}\log q)`$. Thus replacing $`W`$ and dropping the correction in (3) costs
```math
O_{E,r,A}(Y^4(k^{r-1}/M+k^r q^{-4}\log q)).
```
On the circle
```math
K(x)=1-\frac1{\zeta(4)}
                     \sum_{j\ge1}\frac{\cos(2\pi jx)}{j^4}.
```
For example four integrations by parts give the $`j^{-4}`$ coefficient, and $`K(0)=0`$ determines the constant multiplier. Write $`A_q(d)=q^{-1}\sum_{a\ne0}S(a/q)\exp(-2\pi i da/q)`$. Evenness of $`S`$ makes the cosine average exactly $`A_q(jc)`$. Frequencies $`j>Y^2`$ cost $`O_{E,r,A}(k^rY^{-2})`$ after summing over all fractions.

For $`j\le Y^2`$, $`jc`$ has numerator at most $`Y^4`$ and denominator at most $`Y^2`$. If nonintegral, its least signed representative has size at least $`(q-Y^4)/Y^2`$. If integral it is its own least signed representative. The symbols estimate and the divisor bound therefore give
```math
2A_q(jc)=
       \begin{cases}
         a_{jc}/(jc\,\Omega_E)& \text{if }jc\in\mathbb Z,\\
         0&\text{otherwise}
       \end{cases}
                  \quad +O_E(q^{-1/5}).
```
The error on summing is $`O_E(k^r Y^4 q^{-1/5})`$. For each integral contribution write $`n=jc`$. If $`j\le Y`$, the support $`Y^{-1}\le n/j\le Y`$ ensures that $`\operatorname{ht}(n/j)\le Y^2`$, so all such $`n`$ occur. The total cost of discarding $`Y<j\le Y^2`$ is bounded by
```math
\ll_{E,r,A} k^r\sum_{j>Y}j^{-4}
                  \sum_{n\le jY}\mathrm d(n)n^{-1/2}
           \ll_{E,r,A} k^{r+1} Y^{-2}.
```
This explains the use of fractions. Restricting $`c`$ to integers would instead impose $`j\mid n`$.

## 3. The central expansion

The previous section gives
```math
\sum_c W(c) U_q(c)=-\frac{1}{2\Omega_E\zeta(4)}
     \sum_{1\le j\le Y} j^{-4}
       k^r\sum_{n\ge1}\frac{a_n}{n}\phi(\log(n/j)/T)
                     +O_{E,r,A}(k^{r+1}Y^{-2}).
```
Put $`g(u)=(2\pi)^{-1}\int\phi(y)e^{iuy}\,dy`$. This entire function is $`O_{T,r,A}((1+|\Re u|)^{-K_0})`$ on $`|\Im u|\le T`$, by integration by parts on the compact support. The bound on the real line is independent of $`T`$. By shifting $`u`$ to imaginary part $`-T`$, expanding the absolutely convergent series, then moving back termwise, the expression after $`j^{-4}`$ inside the sum is
```math
k^r\int_{\mathbb R}g(u) j^{iu/T} L(E,1+iu/T)\,du .
```
The decay suffices since on the strip $`1\le\Re s\le2`$ the functional equation and convexity give $`L(E,s)\ll_E (1+|\Im s|)^2`$. Expand $`j^z L(E,1+z)`$ along the imaginary axis at zero to degree $`r+2A-1`$. On $`|u|\le T`$ Taylor's integral remainder before multiplication by $`k^r`$ is $`O_{E,r,A}((1+\log j)^{r+2A}|u/T|^{r+2A})`$, since imaginary powers of $`j`$ have modulus one. For $`|u|>T`$ the same bound for the difference follows by polynomial growth and the coefficient bounds. Thus the integrated error summed against $`j^{-4}`$ is $`O_{E,r,A}(k^{-2A})`$.

Fourier inversion gives $`\int g(u)(iu)^m\,du=(-1)^m\phi^{(m)}(0)`$. Up to this Taylor degree only $`m=r`$ contributes and its moment is $`(-1)^r r!`$. Since the analytic rank is $`r`$, the degree-$`r`$ Taylor coefficient is $`C_E`$ independently of $`j`$. Consequently
```math
\sum_c W(c)U_q(c)
       =\frac{(-1)^{r+1}r! C_E}{2\Omega_E(\log 2)^r}
                                  +O_{E,r,A}(k^{-2A}).
```
Here extending $`\sum_{j\le Y}j^{-4}`$ to $`\zeta(4)`$ costs $`O(Y^{-3})`$. Using (1) proves (3).

## 4. The remaining comparison

If Sha is finite, strong BSD in these conventions is equivalent to
```math
Q_{k,q}-\frac{\#\mathrm{Ш}(E)\prod_p c_p(E)}
          {\#E(\mathbb Q)_{\rm tors}^{\,2}}\longrightarrow0 .
```
Rationality at each finite stage does not prove rationality of the limit. The denominators grow with $`k,q`$. Even an augmentation congruence for $`\Theta_q`$ controls no individual identity coefficient in (2) without a further estimate. This derivation has not received independent review.
