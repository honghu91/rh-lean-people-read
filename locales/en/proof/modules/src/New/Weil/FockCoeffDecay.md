# Decay of Heisenberg coefficients for homogeneous Fock vectors

### L13 norm_realInner_realHeisOp_le

Let $v=v_P$ be given by a homogeneous polynomial of degree $d$ in $D=\#\iota>0$ variables. Assume $A\ge d+D$ and $A>0$. For $n\ge0$, a unitary group element $\sigma$, and a nonzero displacement $y$, the bound to prove is

$$
|\langle v,\rho(y)\omega(\sigma)v\rangle|
\le \|\sigma\|^{D+2n}\bigl(4(A+n)\bigr)^n
 \|y\|^{-2n}\|v\|_2^2 .
$$

Here $\|\sigma\|$ is the Euclidean operator norm. In the integral model for the Weil action the modulus of the coefficient is bounded by $\|\sigma\|^D\int |v(x)v(\sigma x+y)|\,dx$. The multiplier norm contributes $\|\sigma\|^D$ and the Heisenberg phase has modulus $1$. The linear action of $\sigma$ and the displacement preserve measure. [Lean source · Integral model and the multiplier bound](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=26#L17) · [The linear action preserves Haar measure](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean#l25-unitary_smul_eq_mulvec "Starts at the first subsection for these definitions or lemmas")

Set $c=\sqrt{1+n/A}$, $z=\sigma x+y$, and $Q=\|x\|^2+\|z\|^2$. By homogeneity of the polynomial and the Gaussian formula for the vacuum, we have

$$
|v(x)v(z)|
=c^{2d}|v(c^{-1}x)v(c^{-1}z)|
\exp\left(-\frac{nQ}{2(A+n)}\right).
$$

Apply $2ab\le a^2+b^2$ to the two scaled values. Then use $(1+n/A)^{d+D}\le e^n$ and $e^{u-1}\ge u$ for $u=Q/[2(A+n)]$. This gives the pointwise upper bound

$$
\frac{|v(c^{-1}x)|^2+|v(c^{-1}z)|^2}{2c^{2D}}
\left(\frac{2(A+n)}{Q}\right)^n .
$$

[Lean source · Homogeneity, Gaussian scaling, and the exponential bound](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=33#L27)

Since $\|\sigma\|\ge1$, the triangle inequality gives $\|y\|^2\le2\|\sigma\|^2Q$. Thus the last factor is bounded uniformly by $\bigl(4(A+n)\|\sigma\|^2/\|y\|^2\bigr)^n$. By measure preservation and scaling in complex dimension $D$, each of the two squares in the numerator integrates to $c^{2D}\|v\|_2^2$. Cancel the common scaling factor and restore the multiplier bound $\|\sigma\|^D$ to get the desired estimate. [Lean source · Triangle inequality gives decay in the displacement](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=35#L34) · [Lean source · Change variables to cancel the scaling](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=26#L23)

[Lean source](/?file=src%2FNew%2FWeil%2FFockCoeffDecay.lean&view=source&end=35#L13)
