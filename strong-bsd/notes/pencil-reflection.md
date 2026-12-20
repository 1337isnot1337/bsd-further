# A Poisson formula for quadratic pencils

This calculation gives an exact reflection of a two-variable series. Its residue and its termwise specialization recover the two constants in degree two. The region of the proof of the reflection does not contain their common endpoint.

## 1. A finite Fourier identity

Use the setup of [`ideal-mean.md`](ideal-mean.md) §3 with $`m=2`$. Fix one of the curves $`X_a`$, its pencil and an integral binary quartic $`F`$ giving the double cover $`Y^2=F(v)`$. Enlarge the exceptional set $`S`$ to include 2 and primes of bad reduction for these data. Outside $`S`$, for any primitive $`v\in\mathbb Z_p^2`$, the fiber algebra is
$`\mathbb Z_p[T]/(T^2-F(v))`$. Indeed the trace-zero line of the degree-two algebra on the projective line is $`\mathcal O(-2)`$ by the genus, and its square maps into the constants by the quartic. We may spread out this presentation after excluding finitely many primes. Trivializations at a primitive representative differ by units. For a global primitive $`v`$ with $`F(v)\ne0`$ and the required local splitting at $`S,\infty`$, using maximal split orders at $`S`$ gives
```math
H(D_v)=|F(v)|_\infty^{1/2}\prod_{p\in S}|F(v)|_p^{1/2}.
```

Fix $`p\notin S`$, write $`a_p=p+1-\#E(\mathbb F_p)`$, $`z=p^{-s}`$, and set
```math
R_j(v)=\#\{t\bmod p^j:t^2=F(v)\},\quad R_0=1,\quad
 b_{p^j}(v)=R_j(v)-R_{j-1}(v)\quad(j\ge1)
```
on primitive vectors. Set $`b_1=1`$ everywhere. For a reduced fiber put $`Z_{D,p}(s)=(1-z)\zeta^{\rm id}_{\mathcal O_{D,p}}(s)`$. Then on primitive vectors
```math
\Phi_{p,z}(v)=\sum_{j\ge0} b_{p^j}(v)z^j
       =(1-z)\sum_{j\ge0} R_j(v)z^j=(1-z^2)Z_{D,p}(s).             \tag{1}
```
For the last identity write every finite-index ideal uniquely as $`p^\ell I`$, with $`I`$ not contained in $`p\mathcal O_{D,p}`$. By elementary divisors the quotient by $`I`$ is cyclic additively. If its order is $`p^j`$, its identity generates it because the characteristic equals the additive exponent. The quotient map is evaluation at a root modulo $`p^j`$. Summing over $`\ell`$ accounts for the factor $`(1-z^2)^{-1}`$ in the ideal series. The coefficients themselves still make sense on branch directions.

Extend the coefficients to $`v\equiv0\bmod p`$ by
```math
b_p(v)=-a_p,\qquad b_{p^2}(v)=a_p-1,\qquad b_{p^j}(v)=0\quad(j>2).
```
On these vectors the series is the polynomial
```math
C_p(z)=(1-z)(1+(1-a_p)z).
```
The coefficient at depth two has been chosen so that $`C_p(1)=0`$. Extend to $`b_n`$ for $`n`$ prime to $`S`$ by multiplicativity. With $`e(t)=\exp(2\pi i t)`$ we have
```math
\boxed{\displaystyle
  \sum_{v\bmod n} b_n(v)e(\det(v,y)/n)=n b_n(y).}                 \tag{2}
```

At depth one the weight on each line away from zero is the quadratic character of $`F`$. Its sum over lines is $`-a_p`$ by counting the genus-one double cover over the finite field, which has the same number of points as its Jacobian. At nonzero $`y`$ the primitive contribution is $`p b_p(y)+a_p`$, and at zero it is $`-(p-1)a_p`$. Adding the origin gives (2).

At each depth $`j\ge2`$ the primitive weight has sum zero over the $`p`$ projective lifts of every direction at depth $`j-1`$. For a unit value of $`F`$ this follows from simple-root lifting. At a zero modulo $`p`$ the quartic in a primitive affine chart has unit derivative. The lifts therefore run over the $`p`$ possible quartic values lifting the old value. Each old root has $`p`$ lifts, each counted for exactly one value. This proves the mean assertion. Now on each projective line of primitive vectors with representative $`v`$, summing the character over units gives
```math
p^j\mathbf1_{p^j\mid\det(v,y)}-p^{j-1}\mathbf1_{p^{j-1}\mid\det(v,y)}.
```
The second term vanishes after weighted summation. The first singles out the line of $`y`$ for primitive $`y`$ and also vanishes after summation for imprimitive $`y`$. The extra depth-two function is a multiple of the indicator of $`p(\mathbb Z/p^2)^2`$, its own annihilator of size $`p^2`$. This proves (2) at prime powers. The unit twists in the Chinese remainder theorem preserve all the weights, proving the general formula.

## 2. Global reflection

Take a Schwartz function $`\Psi=\Psi_\infty\prod_{p\in S}\Psi_p`$ on the two-dimensional vector spaces at the indicated places. Require invariance under scalar units at each finite place, and evenness at infinity. Use the self-dual measures and the standard global additive character with determinant pairing, writing $`\widehat\Psi`$ for the transform. Put $`U=\mathbb Z[1/p:p\in S]`$, and use reduction of $`U`$ modulo $`n`$ to define
```math
\theta_{\Psi,n}(t)=\sum_{v\in U^2} b_n(v)\Psi_\infty(\sqrt t\, v)
                                   \prod_{p\in S}\Psi_p(v).
```
By (2) and Poisson summation,
```math
\theta_{\Psi,n}(t)=\frac{1}{nt}\theta_{\widehat\Psi,n}(1/(n^2t)).
                                                                    \tag{3}
```
Indeed the dual frequencies of the lattice $`nU^2`$ are $`v/n`$ with $`v\in U^2`$, with covolume factor $`n^{-2}`$. Summing translates gives $`n b_n(v)`$. The finite transforms absorb the scalar unit $`1/n`$. Applying the real scaling contributes $`1/t`$.

Initially for $`\Re w>1`$, define
```math
E_{\Psi,n}(w)=\frac12\int_0^\infty
     (\theta_{\Psi,n}(t)-b_n(0)\Psi(0))t^w\frac{dt}t,\qquad
 \mathcal Z_\Psi(w,s)=\sum_{(n,S)=1} n^{-s}E_{\Psi,n}(w).
```
Let $`I_{\Psi,n}(w)`$ denote the same integral without the half and with lower limit $`1/n`$. Splitting the integral and using (3) gives
```math
2E_{\Psi,n}(w)= I_{\Psi,n}(w)+n^{1-2w}I_{\widehat\Psi,n}(1-w)
       +b_n(0)n^{-w}\left(\frac{\widehat\Psi(0)}{w-1}
                                        -\frac{\Psi(0)}{w}\right). \tag{4}
```
Both integrals on the right are entire. The finite supports confine the lattice to a fixed bounded-denominator lattice. The elementary bound $`\|b_n\|_\infty\ll_\epsilon n^{1/2+\epsilon}`$ follows from the bound $`2p^{j/2}`$ on the number of quadratic roots modulo $`p^j`$, Hasse and multiplicativity. Thus the absolute nonzero-vector sum for either integral is $`O_{\Psi,\epsilon}(n^{1/2+\epsilon}t^{-1})`$ for $`t\le1`$ and $`O_{\Psi,\epsilon,A}(n^{1/2+\epsilon}t^{-A})`$ for $`t\ge1`$, for arbitrary $`A`$. Consequently in every bounded real $`w`$-strip the series of (4) converges normally away from the two poles for $`\Re s`$ sufficiently large depending on the strip. There we obtain the exact identity
```math
\boxed{\displaystyle
      \mathcal Z_\Psi(w,s)=\mathcal Z_{\widehat\Psi}(1-w,s+2w-1).} \tag{5}
```
More precisely both sides here use their coefficientwise continuations (4). In particular
```math
\operatorname{Res}_{w=1}\mathcal Z_\Psi(w,s)=
 \frac{\widehat\Psi(0)}2
 \prod_{p\notin S}\left(1-\frac{a_p z}p+\frac{(a_p-1)z^2}{p^2}\right). \tag{6}
```
For each good prime the factor in (6) at zero equals $`(1-1/p)L_p(E,1)^{-1}`$. Dividing it by
$`(1-z^2/p)L_p(E,1+s)^{-1}`$ gives $`1+O(p^{-3/2+4\eta})`$ on $`\Re s\ge-\eta`$ for sufficiently small $`\eta>0`$, by expanding and using Hasse. The quotient is one at zero. Thus the residue continues near zero by the elliptic and Riemann zeta functions.

## 3. Inserting the discriminant and computing both endpoints

Keep smooth even angular cutoffs $`\rho_\infty`$ and locally constant angular cutoffs $`\rho_p`$, each between zero and one, compactly supported in reduced split directions at the indicated place. Write $`\rho`$ for their product. Take $`\psi`$ smooth with compact support in $`(0,\infty)`$, of integral one, with Mellin transform $`\widetilde\psi(w)`$. In (4) use
```math
\Psi_\infty(v)=\rho_\infty([v])\psi(|F(v)|_\infty^{1/2}),\qquad
 \Psi_p(v)=\mathbf1_{\rm primitive}(v)\rho_p([v])|F(v)|_p^{-w/2}
                   \quad(p\in S).
```
Set these functions to zero at the origin. On the reflected side use the transform of this very input, including its dependence on $`w`$. The finite supports and levels can be held fixed with $`w`$ in compact sets, so (4) still applies.

First take the residue at $`w=1`$, then exhaust the split sets. The integral $`\widehat\Psi(0)`$ at $`w=1`$ tends to
```math
\frac{b}{2^{1+|S|}}\prod_{p\in S}(1-p^{-1})L_p(E,1)^{-1},
           \qquad b=\Omega_E\prod_p c_p.
```
In fact in real polar coordinates the radial integral is $`1/(2|F(v)|^{1/2})`$ on unit directions. The angular integral of $`|F|^{-1/2}`$ counts both lifts over the affine coordinate and gives the mass for $`|dx/Y|`$. At a finite place the primitive scalar contributes $`1-p^{-1}`$ and $`dx/|F(x,1)|_p^{1/2}`$ counts one of the two sheets. A local point identifies the torsor with its Jacobian and preserves the chosen invariant differential. The ratio of $`dx/Y`$ to the differential induced from a minimal differential is a nonzero rational constant, a unit away from $`S`$ after enlargement. Its absolute values therefore cancel. The local masses for that minimal differential are $`\Omega_E`$ and $`c_p/L_p(E,1)`$. It follows from (6), with $`\zeta(1+2s)^{-1}\sim2s`$, that
```math
\boxed{\displaystyle
  \lim_{s\to0}s^{r-1}\lim_{\rho\uparrow1}
            \operatorname{Res}_{w=1}\mathcal Z_\Psi(w,s)
   =\frac{b}{2^{1+|S|}C_E},\qquad C_E=L^{(r)}(E,1)/r!.}            \tag{7}
```
Here the residue is continued in $`s`$, and $`r`$ is the analytic rank.

For the other specialization, write each vector on the support as a positive integral multiple of a primitive integral vector. Its common divisor is prime to $`S`$. The real Mellin integral scales by the common divisor to power $`-2w`$. Summing over common divisors in an initial region of absolute convergence gives
```math
\mathcal Z_\Psi(w,s)=
 \frac{\widetilde\psi(w)}{\zeta(2s)\prod_{p\in S}(1+p^{-s})}
 \sum_D H(D)^{-w}\rho(D) Z_D(s)
    \prod_{p\notin S}\left(1+\frac{C_p(p^{-s})}
                      {(p^{2w}-1)\Phi_{p,p^{-s}}(v_D)}\right).    \tag{8}
```
Here $`v_D`$ is either primitive representative. Indeed $`p\nmid\gcd(v)`$ contributes (1), and the other valuations contribute $`C_p(z)/(p^{2w}-1)`$. The factor from $`S`$ removes the normalized maximal split local series. The two signs account for the half.

The correction product has a finite limit as $`s\downarrow0`$ through real values for each fixed real $`w>3/4`$, uniformly bounded in $`D`$. To see this, write $`p^k`$ for the index of the order in its normalization and let $`\chi=1,-1,0`$ for split, unramified quadratic, ramified quadratic respectively. Then
```math
\Phi_{p,z}=(1-z^2)\sum_{j=0}^{k-1}(pz^2)^j+
                         (pz^2)^k\frac{1-z^2}{1-\chi z}.           \tag{9}
```
For $`k=0`$ this is the maximal order formula. If $`p^2\mid F`$, the initial root counts are $`R_0=R_1=1`$ and $`R_{j+2}(F)=pR_j(F/p^2)`$, proving the recurrence. In particular $`\Phi_{p,z}\ge1-z`$ for $`0<z<1`$, and $`C_p(z)/\Phi_{p,z}`$ has a finite one-sided limit and absolute value $`O(\sqrt p)`$. This proves the assertion by summation over primes. On each globally split divisor the limit of every correction factor is one. On all other divisors in (8), $`Z_D(0)=0`$ by total reality. On split ones $`Z_D(0)=-H(D)/2`$ by the order formula. Consequently setting $`s=0`$ **in each summand** and exhausting the cutoffs gives
```math
\mathcal Z^{\rm term}(1+u,0)=
   2^{-|S|}\widetilde\psi(1+u)
       \sum_{D\ \rm globally\ split} H(D)^{-u},\qquad u>0.
```
This is zero for $`a\ne0`$. On the trivial torsor take the pencil $`|2O|`$. With algebraic rank $`r>0`$, torsion order $`d`$, and regulator $`R_E`$ for the full canonical $`x`$-height, the lattice estimate of [`ideal-mean.md`](ideal-mean.md) §4 yields
```math
\boxed{\displaystyle
   \lim_{u\downarrow0}u^{r/2}\mathcal Z^{\rm term}(1+u,0)
        =2^{-1-|S|}(\pi/2)^{r/2}\frac d{\sqrt{R_E}}.}             \tag{10}
```

## 4. What (5) leaves open

The completed individual order equation changes $`(w,s)`$ to $`(w+2s-1,1-s)`$ for the kernel $`H^{-w}Z_D(s)`$. The factors in (8) must also be transformed. Even at the level of the parameter changes, both transformations preserve $`u=w+s-1`$, and their composition translates $`s`$ by $`2u`$ up to sign of the translation. Iteration therefore cannot move a point of small $`u`$ into the initial domain with both real parts large. Formula (4) supplies no bound for summing the continued integrals there. In particular (7) and (10) concern different operations. A relation between them involving the full order of Sha remains necessary even on the trivial torsor. Degree two by itself only indexes the components in $`\mathrm{Ш}(E)[2]`$.
