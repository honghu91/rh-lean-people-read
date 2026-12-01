# Heisenberg bicharacters, vacuum norms, and pullback of actions

Let $W$ be a topological abelian group written additively and let $\beta$ be a Heisenberg bicharacter. It sends addition to multiplication in each variable, satisfies $\beta(x,x)=1$, and takes values on the unit circle.

### L20 Heisenberg.β_ne_zero

Since $|\beta(x,y)|=1$, the value $\beta(x,y)$ is nonzero. [Lean source · Nonvanishing from unit modulus](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=20#L20)

### L22 Heisenberg.β_zero_left

Multiplicativity in the first variable gives $\beta(0,y)=\beta(0+0,y)=\beta(0,y)^2$. Cancel the nonzero factor to get $\beta(0,y)=1$. [Lean source · Expand $0+0$ in the first variable](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=22#L22)

### L24 Heisenberg.β_mul_β

Expanding $1=\beta(x+y,x+y)$ produces four factors. Use $\beta(x,x)=\beta(y,y)=1$ to remove the diagonal factors, leaving $\beta(x,y)\beta(y,x)=1$. [Lean source · Expand the value on the diagonal of a sum](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=24#L24)

### L26 Heisenberg.β_zero_right

In the second variable expand $\beta(y,0+0)=\beta(y,0)^2$. The left side is $\beta(y,0)\ne0$, so cancellation gives $\beta(y,0)=1$. [Lean source · Expand $0+0$ in the second variable](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=26#L26)

### L28 Heisenberg.β_neg_left

The equality $\beta(x-x,y)=1$ gives $\beta(-x,y)=\beta(x,y)^{-1}$. L24 identifies this inverse with $\beta(y,x)$. [Lean source · Identify the inverse value](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=28#L28)

### L30 Heisenberg.β_neg_right

Use the negative-first-variable identity with $-x,y$. Since $-(-x)=x$, it gives $\beta(y,-x)=\beta(x,y)$. [Lean source · Negation in the second variable](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=30#L30)

### L32 Heisenberg.conj_β

The conjugate of a complex number of unit modulus is its inverse. By L24 the inverse is $\beta(y,x)$, hence $\overline{\beta(x,y)}=\beta(y,x)$. [Lean source · Conjugation swaps the variables](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=32#L32)

### L34 Heisenberg.Rep.rho_zero_apply

Heisenberg multiplication and $\beta(0,0)=1$ give $\rho(0)^2=\rho(0)$. Applying $\rho(0)$ to $w-\rho(0)w$ gives zero. Since $\rho(0)$ preserves norms, $w-\rho(0)w=0$, or $\rho(0)w=w$. [Lean source · The idempotent isometry at zero is the identity](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=34#L34)

### L36 Heisenberg.IsVacuum.integral_norm_sq_eq_one

Set both parameters to zero in the vacuum's twisted convolution identity. Both bicharacter factors are $1$, leaving the integrand $e(z)e(-z)$. The vacuum is real and even, so this equals $|e(z)|^2$. The right side is $e(0)^2=1$. [Lean source · Read the squared norm from the convolution at zero](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=38#L36)

### L40 Heisenberg.IsVacuum.norm_le_one

Set both parameters to $x$. The right side of the convolution identity is $e(x)^2$. The two bicharacter factors have unit modulus, so the absolute value of the integrand on the left is $|e(z)e(-z)|=|e(z)|^2$. The integral triangle inequality and the vacuum's squared integral identity give $|e(x)|^2\le1$, and hence $|e(x)|\le1$. [Squared integral of the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean#l36-heisenbergisvacuumintegral_norm_sq_eq_one) · [Lean source · Bound the vacuum pointwise by the integral triangle inequality](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=41#L40)

### L51 Heisenberg.Rep.moveBy

Suppose $g$ acts continuously and additively on $W$ and preserves $\beta$. Define $\rho_g(x)=\rho(gx)$. Applying the original multiplication law gives

$$
\rho_g(x)\rho_g(y)=\beta(gx,gy)\rho(gx+gy)
=\beta(x,y)\rho_g(x+y).
$$

The original operators are isometries. Joint continuity is preserved by composition with the action on the displacement variable. [Lean source · Pull back the representation through a bicharacter-preserving action](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=52#L49)

### L54 Heisenberg.Rep.moveBy_one

The identity group element satisfies $1x=x$, so the pulled-back operator is $\rho(x)$ at every point. [Lean source · Pullback by the identity gives the original representation](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=54#L54)

### L56 Normed structure on a complex linear subspace

A complex linear subspace of a complex normed space is a complex normed space with the restricted norm and inherited scalar multiplication. Use this structure on the submodule. [Lean source · Use the submodule's induced norm and complex scalar multiplication](/?file=src%2FLib%2FWeil%2FConstruction%2FSubmoduleNormedSpace.lean&view=source&end=57#L56)
