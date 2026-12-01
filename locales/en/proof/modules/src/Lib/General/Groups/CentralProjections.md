# Central idempotents and pure tensors in group algebras

### L12 IsClassFunction.commute

Compare the coefficient at $s$ of $xe$ and $ex$. In the two expansions, index the coefficient of $x$ by $g$. The coefficient of $e$ is then evaluated at $g^{-1}s$ and $sg^{-1}$, respectively. These two group elements are conjugate, so the class function assumption gives the same value. The two products thus agree coefficient by coefficient. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=13#L12)

### L15 asAlgebraHom_eq_sum

The group algebra action extends $[s]\mapsto\sigma(s)$ linearly. For a finite group the sum over the support can be taken over the whole group, since the other coefficients vanish. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=16#L15)

### L22 IsCentralProj

The condition `IsCentralProj` requires $e^2=e$ and requires the coefficients of $e$ to be constant on conjugacy classes. By L12, the latter condition makes this element commute with every element of the group algebra. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source#L22)

### L26 piTensorElem

Send $(x_i)_i$ to the group algebra element with coefficient $\prod_i(x_i)_{s_i}$ at $(s_i)_i$. In the finite product group, convolution sums independently in each factor. Distributing the finite sums proves multiplicativity. The identity in each factor has coefficient $1$ only at $1$, so the map also preserves the identity. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=27#L26)

### L32 asAlgebraHom_piTensorElem_mulSingle

When every factor with $j\ne i$ is the group algebra identity, a coefficient of the pure tensor can be nonzero only when $s_j=1$ for every $j\ne i$. In that case it is the coefficient of $x$ at $s_i$. Reindexing the group sum in L15 along the inclusion of the single factor gives the action for the restricted representation. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=35#L32)

### L37 piTensorElem_apply_eq_zero

Factor the tuple as the product of the tuple with entry $i$ replaced by $1$ and the tuple whose only nonidentity entry can be $x_i$ in position $i$. L26 preserves products, so the right factor acts first. By L32 and the hypothesis it sends $v$ to zero. The whole pure tensor therefore sends $v$ to zero. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=39#L37)

### L41 piTensorElem_mul_eq_zero

By multiplicativity in L26 the product is the pure tensor of the componentwise products. Its coefficients are products of the component coefficients. The factor in position $i$ is zero, so every coefficient vanishes. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=42#L41)

### L46 IsCentralProj.one_sub

Expanding using $e^2=e$ gives $(1-e)^2=1-e$. The coefficients of the group algebra identity are the indicator of the group identity and form a class function. Subtracting the coefficients of $e$ preserves that property. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source#L46)

### L48 IsCentralProj.map

Applying the coefficient ring homomorphism preserves the idempotent identity. Coefficients at conjugate elements were equal and their images are still equal. Thus the class function condition also persists. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source#L48)

### L50 IsCentralProj.piTensorElem

Each component is idempotent, so multiplicativity in L26 makes the pure tensor idempotent as well. Conjugation in the product group is componentwise. The coefficient in each factor stays fixed, and so does their product. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralProjections.lean&view=source&end=51#L50)
