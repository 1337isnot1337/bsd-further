# The two real endpoint factors for a moving reflection

Calculation using the Fourier and gamma conventions of [`real-quartic.md`](real-quartic.md). This is the real-place counterpart of the good-prime calculation in [`half-step.md`](half-step.md). We construct positive weights for positive real steps and compute their endpoint ratio. The construction does not give holomorphic dependence through the boundary or identify a continuation of the global series.

## 1. The two reflections and the endpoints

Let $`F`$ be a binary quartic with simple geometric roots and nonempty positive locus. Work with even functions on the circle, writing $`F(\theta)=F(\cos\theta,\sin\theta)`$. Use ordinary arc length in integrals and $`d\theta/(2\pi)`$ in means denoted by brackets. Put
```math
I_+=\int_{F>0}F^{-1/2}\,d\theta .
```
This is the real period for the discriminant quartic of the minimal Weierstrass equation.

Fix $`u=w+s-1>0`$ small. The two reflections in the ideal parameter are $`s\mapsto1-s`$ and $`s\mapsto1-s+2u`$. Write
```math
\begin{aligned}
   \gamma(s)&=\Gamma_{\mathbb R}(1-s)/\Gamma_{\mathbb R}(s),\\
   m_s&=|F|^{s-1/2}
               \big(\mathbf1_{F>0}+\tan(\pi s/2)\mathbf1_{F<0}\big),\\
   W_s&=m_s/\gamma(s).
 \end{aligned}
```
Thus $`W_s W_{1-s}=1`$ almost everywhere. These are the inverse section multipliers with both real signatures. In particular the negative sign has the gamma quotient for $`\Gamma_{\mathbb C}(s)/\Gamma_{\mathbb R}(s)`$.

We seek an angular family $`L_s`$ satisfying
```math
L_s=W_s L_{1-s},\qquad T_{1-s+u}L_s=L_{1-s+2u}.             \tag{1}
```
Here $`T_w`$ is the symplectic Fourier operator on homogeneous functions of degree $`-2w`$, with character $`e^{-2\pi i\det}`$. The first identity is used on $`0<s<1`$, the second on $`u<s<1+u`$, with the inverse transform interpreted on angular distributions when needed. Put $`g_s=L_{1-s}`$. Define
```math
H_\infty(u)=I_+^{-1}\int_{F>0}F^{-1/2}g_0\,d\theta,\qquad
      K_\infty(u)=\frac12\int_{S^1}L_u\,d\theta .                  \tag{2}
```
In (2), $`g_0=L_1`$ is the finite coefficient on the split side after removing $`|F|^{s-1/2}/\gamma(s)`$ from $`L_s`$ and taking $`s\downarrow0`$. The second factor is the radial residue at $`w=1`$. Indeed $`r_0\,dr_0`$ times $`r_0^{-2w}`$ on $`r_0\ge1`$ gives $`1/(2(w-1))`$. Equivalently $`(1-w)T_w L_u`$ tends to the constant $`\tfrac12\int L_u`$ from the left by the real cosine kernel.

For the initialization of §2,
```math
\boxed{\displaystyle
            \frac{K_\infty(u)}{H_\infty(u)}\longrightarrow\sqrt{I_+}
                                    \quad(u\downarrow0).}         \tag{3}
```
The use of the period average in $`H_\infty`$ is optional. The conclusion holds with any probability average of $`g_0`$, or its value in any direction, since its normalized shape tends uniformly to one.

## 2. Initialization and reduction to two grids

On the fundamental interval $`[1/2,1/2+u]`$, taking $`L_s=1`$ is sufficient for continuous matching in the integral norms below. For smooth matching choose once and for all a smooth $`\chi`$ with $`0\le\chi\le1`$, zero through $`1/3`$ and one from $`2/3`$ on. For instance use $`\chi(t)=a(t-1/3)/(a(t-1/3)+a(2/3-t))`$, $`a(x)=e^{-1/x}`$ for $`x>0`$ and zero otherwise. Set
```math
L_s=(1-\chi(t))W_s^{1/2}
                 +\chi(t)M_0(1-s+u)^{-1/2},\qquad
      t=(s-1/2)/u,\qquad
      M_0(w)=\pi^{2w-1}\Gamma(1-w)/\Gamma(w).
```
The first expression used near the left wall satisfies the first reflection there. The second is constant in angle and satisfies the second reflection near the right wall since $`T_w1=M_0(w)`$ and $`M_0(w)M_0(1-w)=1`$. Both square roots are positive. The choice yields exact matching on neighborhoods of both walls. All assertions below are independent of this particular interpolation. Uniformly over this interval, $`\|L_s-1\|_2=O_F(u)`$ by integrability of powers of $`\log |F|`$ and the gamma formulas.

Reflect this data by (1). Explicitly for $`1/2-u\le s\le1/2`$ the seed $`g_s`$ is given directly by $`L_{1-s}`$. For $`1/2-2u\le s\le1/2-u`$ take $`g_s=T_{1-s-u}L_{s+2u}`$. This agrees at the shared endpoint and gives
```math
\|g_s-1\|_2=O_F(u)\qquad(1/2-2u\le s\le1/2).         \tag{4}
```
Indeed the latter transform is a positive convolution of bounded mass $`1+O(u)`$, including the identity at the endpoint. Its $`L^2`$ norm is bounded by that mass. The rest of $`g_s`$ down to $`s=0`$ follows by the recurrence
```math
g_{s-2u}=\frac{Q_{s,u}g_s}{2(s-u)\gamma(s)},\qquad
             Q_{s,u}h=2(s-u)T_{1-s+u}(m_s h).                    \tag{5}
```
Apply it for $`2u\le s\le1/2`$. Defining $`L_s=W_sg_s`$ on the lower half gives the section equation. The recurrence is exactly the Fourier equation at $`s`$ there. For $`u<s<2u`$ the output of the Fourier equation defines the values above 1. The remaining identities follow by involution. For a fixed $`u`$ all the forward kernels are integrable away from the radial endpoint, since $`2(1/2-s+u)>1/2-s`$. Near a wall where a kernel degenerates to the identity the seed there is constant in angle for the smooth choice. At the other wall the powers of $`|F|`$ match in every fixed finite $`L^p`$ for $`s`$ sufficiently close to that wall. Thus the formulas are continuous in the integrals defining the endpoint values. After two steps near $`s=0`$, continuity of the output as a function of angle follows also from §3.

For $`t=0,1/2`$, let $`s_j(t)=2u(j+t)`$ and take $`N_t`$ to be the largest integer $`j`$ for which $`s_j(t)\le1/2`$. The top seed is in (4). Define
```math
Z_t=\left\langle Q_{s_1(t),u}\cdots Q_{s_{N_t}(t),u}
                                    \,g_{s_{N_t}(t)}\right\rangle .
```
Products act on the rightmost input first. The main claim for the normalized operators is
```math
Z_{1/2}/Z_0\ \longrightarrow I_+^{-1/2}.
                                                                    \tag{6}
```
We prove it by comparing changes in the length of the products with changes in the shift $`t`$. This avoids any assumption of a uniform spectral gap at the middle wall.

## 3. Estimates at the lower end

The kernel of $`Q_{s,u}`$, with respect to $`d\theta`$, is
```math
a(s-u)|\sin(\theta-\phi)|^{-2(s-u)}m_s(\theta),\qquad
        a(v)=\Gamma(1+2v)\cos(\pi v)/(2\pi)^{2v}.                \tag{7}
```
As $`s,u\to0`$ with $`s\ge 2u`$, its convolution part tends to the constant kernel one in every fixed $`L^p`$ with $`p<\infty`$, while $`m_s\to\mathbf1_{F>0}F^{-1/2}`$ in $`L^{3/2}`$. One normalized application to any nonnegative input of finite positive weighted mass gives an output tending to one in $`L^6`$, uniformly over such inputs. Indeed after division by its mean the output is a mixture of translates of the convolution kernel normalized to mean one. The next application, with parameters again tending to zero, gives an output tending uniformly to $`I_+`$ before dividing by its own mean. To see this, multiply the preceding $`L^6`$ estimate by the $`L^{3/2}`$ weight, use Hölder in $`L^{6/5}`$, and convolve against the $`L^6`$ kernel. Hence every fixed number of extra lower steps applied to a product already having two steps near zero multiplies the total mean by $`I_+`$ per step up to relative $`o(1)`$. The final normalized output tends uniformly to one.

## 4. The upper end and the roots of the quartic

Near the middle wall write $`\delta=1/2-s\ge0`$, $`v=\delta+u>0`$. Up to an overall scalar $`Q_{s,u}`$ is $`P_v m_s`$ where $`P_v`$ is convolution of mass one on the circle modulo $`\pi`$ with a kernel proportional to $`|\sin t|^{-1+2v}`$. With respect to $`dt`$ on one period its coefficient is $`v(1+O(v))`$. The omitted scalar tends to one as $`v\downarrow0`$ by the formula for $`M_0`$.

To control the top seed in the mean of a product, apply the adjoint operators to the constant one starting at the bottom, normalizing each output to have mean one. We prove that throughout a sufficiently small fixed neighborhood of the middle wall, after coming through the preceding interval, these densities satisfy
```math
0\le h(\theta)\le B d(\theta)^{-a_0},
                  \qquad a_0=1/4,                                \tag{8}
```
with $`B`$ independent of $`u`$ and the grid shift. Here $`d`$ is distance modulo $`\pi`$ to the nearest real root, capped at 1, and is identically one if there are no real roots. The simple roots imply
```math
e^{-C_F\delta}d^{-\delta}\le m_s
                              \le e^{C_F\delta}d^{-\delta}
```
for sufficiently small $`\delta`$. A normalized adjoint step is $`m_s P_v h/\langle m_s P_v h\rangle`$. Its denominator is at least $`e^{-C_F\delta}`$.

**Entering (8).** Fix a small $`\epsilon>0`$, say $`1/100`$. In the interval $`\epsilon\le\delta\le 3\epsilon/2`$, the kernels $`P_v`$ have uniformly bounded $`L^b`$ norms for $`1/b=1-2\epsilon+\epsilon/8`$ and the multipliers have bounded $`L^c`$ norms for $`1/c=3\epsilon/2+\epsilon/8`$. Young's inequality followed by Hölder reduces the reciprocal $`L^p`$ exponent of the density by $`\epsilon/4`$ at every step until convolution maps it to $`L^\infty`$. More explicitly, as long as $`1/p\ge 1-1/b`$, the new reciprocal exponent is $`1/p+1/b-1+1/c=1/p-\epsilon/4`$. Once $`1/p\le 1-1/b`$, the next convolution is uniformly bounded and multiplication yields a bound $`O_F(d^{-3\epsilon/2})`$, which also gives a uniform $`L^c`$ bound. This repeats to the end of the interval since $`1/c<1-1/b`$. Starting with a probability density in $`L^1`$, only a fixed number of steps is needed. The interval contains this many for all sufficiently small $`u`$. Thus (8) holds on entering the region $`\delta\le\epsilon`$.

**Preserving (8).** Assume (8) and take $`0\le\delta\le\epsilon,\ u\le\epsilon`$. Write $`d_0=d(\phi)>0`$. Near a root we have
```math
d_0^{a_0}\frac{m_s(\phi)P_v h(\phi)}{\langle m_s P_v h\rangle}
               \le B e^{C_F'v} d_0^{\,2v-\delta}.                 \tag{9}
```
For the proof integrate first over $`|t|\le d_0/2`$. Use
```math
d(\phi+t)^{-a_0}\le d_0^{-a_0}(1+O(|t|/d_0)),\qquad
 |\sin t|^{-1+2v}=|t|^{-1+2v}(1+O(t^2)).
```
Integration with coefficient $`v(1+O(v))`$ gives at most $`(1+O(v))d_0^{2v-a_0}`$ before the factors $`B,d_0^{a_0},m_s`$ and normalization. On dyadic shells $`h_0\le|t|\le2h_0`$ starting at $`d_0/2`$, the integral of $`d^{-a_0}`$ on that shell is $`O_F(h_0^{1-a_0})`$. Summing the shell contributions gives $`O_F(v)d_0^{2v-a_0}`$, since $`2v\le4\epsilon<a_0`$. This proves (9). As $`2v-\delta\ge v`$, (9) is at most $`B`$ for $`d_0`$ below a fixed positive threshold $`r_*`$.

For $`d_0\ge r_*`$, split the convolution at a fixed radius $`b_*<r_*/2`$. On $`|t|\le b_*`$ the same first estimate gives a bound $`B e^{C_{F,r_*}v} b_*^{2v}`$ for the left side of (9), with the constant independent of $`b_*`$. Choose $`b_*`$ small enough to make this at most $`B(1-c_*v)`$ for some $`c_*>0`$. The remaining part is $`O_{F,b_*,r_*}(v)`$ by the mean-one property. Choosing $`B`$ sufficiently large proves (8) after this step as well.

In particular the normalized adjoint densities used at the upper end are uniformly bounded in $`L^2`$. All applications defining them are finite. One may also see this starting from the lower end by applying each finite product to a bounded input. The convolution against $`m_s`$ maps bounded functions to bounded functions for $`s\le1/2`$, since the exponents of the two possible singularities add to $`2(s-u)+1/2-s<1`$. This gives finite total mass for the adjoint by positivity. The preceding proof works for all products starting below the fixed interval and ending above it, including those obtained by removing any fixed number of endpoint factors.

It follows that the top seed in (4) can be replaced by one in the mean at a relative cost $`o(1)`$, by Cauchy–Schwarz. Also appending any fixed number of extra upper steps with $`s\to1/2`$ changes that mean by a factor $`1+o(1)`$. Indeed $`Q_{s,u}1\to1`$ in $`L^2`$, by the unit-mass convolution bound, $`m_s\to1`$ in $`L^2`$, and convergence of the scalar. Apply this estimate one step at a time with the corresponding normalized adjoint density.

## 5. Comparing the shifts by interpolation

Fix an integer $`J\ge3`$, write $`N=\lfloor1/(4u)\rfloor`$, and put
```math
Z_J(t)=\left\langle
          Q_{s_{J+1}(t),u}\cdots Q_{s_{N-J}(t),u}1\right\rangle,
           \qquad -1/2\le t\le1,\qquad B_J(t)=\log Z_J(t).
```
All arguments are in the positive-kernel range for small $`u`$. Comparing $`t`$ and $`t+1`$ removes the bottom step and adds one at the top. By §§3–4, for $`t=-1/2,0`$ we have
```math
B_J(t+1)-B_J(t)=-\log I_++o(1)               \tag{10}
```
as $`u\downarrow0`$ at fixed $`J`$.

The kernel in the integral defining $`Z_J(t)`$ is a product of the positive factors (7). For almost every tuple of angles the logarithm of its integrand is affine in $`t`$ apart from the terms $`\log a(s_j(t)-u)`$ and the negative-sign contributions $`\log\tan(\pi s_j(t)/2)`$. The absolute value of the total second derivative of these terms in $`t`$ is
```math
O\left(\sum_{j=J+1}^{N-J}
                   \big(j^{-2}+(N-j)^{-2}\big)\right)=O(1/J).
```
Indeed the only singularities on the interval are logarithmic at $`s=0`$ for the tangent and at $`s-u=1/2`$ for the cosine. The factor $`(2u)^2`$ from differentiation gives the indicated distances in steps. Apply the pointwise midpoint bound and then Cauchy–Schwarz in the angular variables. For all $`x,y`$ in this interval of shifts,
```math
B_J((x+y)/2)\le \tfrac12(B_J(x)+B_J(y))+O(1/J).
```
Taking $`x=0,y=1`$ and using (10) gives an upper bound $`-\tfrac12\log I_++O(1/J)+o(1)`$ for $`B_J(1/2)-B_J(0)`$. Taking $`x=-1/2,y=1/2`$ gives the matching lower bound by (10). For $`t=0,1/2`$, restoring the omitted factors and the initial seed gives $`\log Z_t=B_J(t)+J\log I_++o(1)`$ by §§3–4. Send $`u`$ to zero and then $`J`$ to infinity to prove (6).

## 6. Restoring the scalars

The two full means of $`g_u`$ and $`g_0`$ differ from $`Z_{1/2}`$ and $`Z_0`$ by the products of $`(2(s_j-u)\gamma(s_j))^{-1}`$. At the top $`N_{1/2}=N_0`$ or $`N_0-1`$. Any unmatched factor there tends to one. Setting $`N=N_0`$, the ratio of the scalar products in this order is therefore asymptotic to
```math
\prod_{j=1}^N
                  \frac{2j-1}{2j}\,
                  \frac{\gamma(2ju)}{\gamma((2j+1)u)}.
```
Write $`\gamma(s)=s b(s)`$. Then $`b(0)=1/2,\ b(1/2)=2`$, and $`b`$ is smooth and positive on a neighborhood of this closed interval. The product of the rational factors becomes $`1/(2N+1)`$. The smooth ratios of $`b`$ have product tending to $`\sqrt{b(0)/b(1/2)}=1/2`$ by integrating the logarithmic derivative on alternate intervals. Since $`N\sim1/(4u)`$, the scalar ratio is asymptotic to $`u`$. Consequently
```math
\frac{\langle g_u\rangle}{\langle g_0\rangle}
                         \sim u/\sqrt{I_+}.
```
By §3 both normalized functions tend uniformly to one. The first quantity in (2) is asymptotic to $`\langle g_0\rangle`$ and the second to $`I_+\langle g_u\rangle/(2\gamma(u))`$, since $`L_u=W_u g_u`$ and $`m_u\to\mathbf1_{F>0}F^{-1/2}`$ in $`L^1`$. This proves (3).

The limit is unchanged for any positive seeds satisfying (4) with $`o(1)`$ in place of $`O_F(u)`$, and a common scalar cancels. The two reflection equations by themselves impose no such normalization. For example multiplication by a positive scalar function of $`s`$ even about $`1/2`$ and periodic of period $`2u`$ respects both reflections but can change the relative values on the two grids. An application to a different construction must check its initialization or independently control this freedom.
