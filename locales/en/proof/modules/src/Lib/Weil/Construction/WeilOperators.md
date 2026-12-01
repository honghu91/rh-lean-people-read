# Cocycle, inner product, and continuity of the Weil operators

Let $e$ be the vacuum and $\varrho$ the Heisenberg action in the vacuum model. The group action by $g$ preserves the bicharacter $\beta$ and Haar measure. Write $\Delta(g)$ for the multiplier and $c(g,h)$ for the cocycle. [Axioms for the action and multiplier](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l332-heisenbergmultiplieraction)

### L23 Heisenberg.IsVacuum.weilOp

Write

$$
I_g(v,f)=\int v(y)\varrho(gy)f\,d\mu(y).
$$

Because $g$ preserves $\beta$, the map $y\mapsto\varrho(gy)$ is a representation of the same Heisenberg data. The integrated action is bounded, so $\omega_g v=\Delta(g)I_g(v,e)$ defines a bounded linear operator. [Lean source · Integrating the transformed representation and applying the multiplier](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=23#L21)

### L25 Heisenberg.IsVacuum.integrated_moveBy_integrated

Equivariance of the integrated Heisenberg action gives $I_g(\varrho(ky)v,f)=\varrho(gky)I_g(v,f)$. Expand $I_k(w,v)$ as the integral of these translates with coefficients $w(y)$ and pass $I_g(\,\cdot\,,f)$ inside that integral to obtain

$$
I_g(I_k(w,v),f)=I_{gk}(w,I_g(v,f)).
$$

[Equivariance of the integrated action under Heisenberg translations](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l185-heisenbergrepintegrated_heisop) · [Lean source · Moving the outer equivariant operator into the integral](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=27#L25)

### L29 Heisenberg.IsVacuum.map_integrated_moveBy

Pass the continuous functional $T$ inside the integral $I_g(w,v)$. Change variables by the measure-preserving map $y\mapsto gy$. The translation becomes $\varrho(y)$ and the weight becomes $w(g^{-1}y)$. The result is $\int w(g^{-1}y)T(\varrho(y)v)\,d\mu(y)$. [Lean source · Changing variables by the group action](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=31#L29)

### L33 Heisenberg.IsVacuum.weilOp_triple

Let $\ell=(gh)^{-1}$. Expanding the three Weil operators and using the integrated composition identity twice gives

$$
\omega_\ell\omega_g\omega_h v
=\Delta(\ell)\Delta(g)\Delta(h)
I_1\!\bigl(v,I_\ell(I_g(e,e),e)\bigr).
$$

By the model's rank-one identity, the outer $I_1$ multiplies $v$ by the value of its second argument at zero. From the definitions this value is

$$
\iint e(x)\beta(gx,y)e(y-gx)e(\ell y)\,d\mu(x)d\mu(y).
$$

Here we used evenness of the vacuum. Substitute $x=ha$ and $y=gh(a+b)$. The first substitution preserves measure by the group action. For fixed $a$ the second preserves measure by group action and translation. The bicharacter becomes $\beta(a,a+b)=\beta(a,b)$. Thus the integral is

$$
\iint e(ha)e(ghb)\beta(a,b)e(a+b)\,d\mu(a)d\mu(b).
$$

Multiplying by the three multipliers gives $c(g,h)$ by the cocycle axiom. The triple operator is therefore $c(g,h)$ times the identity. [Rank-one integration in the model](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l213-heisenbergisvacuumintegrated_eq_smul) · [Lean source · Reducing the triple operator to the vacuum integral for the cocycle](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=36#L33)

### L39 Heisenberg.IsVacuum.norm_integrated_flip_le

With the second argument $v$ fixed, $\|I_R(w,v)\|\le\int |w(y)|\|\varrho_R(y)v\|\,d\mu(y)=\|w\|\|v\|$. The integrated operator for fixed $v$ therefore has norm at most $\|v\|$. [Lean source · Bounding the operator norm for a fixed argument](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=40#L38)

### L42 Heisenberg.IsVacuum.modelInner_vacElem

Take $x=0$ in $\langle\varrho(x)e,v\rangle=v(x)$. Since $\varrho(0)$ is the identity, $\langle e,v\rangle=v(0)$. [Lean source · Evaluating the reproducing inner product at the zero shift](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=43#L42)

### L45 Heisenberg.IsVacuum.weilOp_one

The multiplier at the identity is $1$, so $\omega_1 v=I_1(v,e)$. Vacuum reproduction makes this integral equal to $v$. [Lean source · The unit multiplier and vacuum reproduction](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source#L45)

### L49 Heisenberg.IsVacuum.weilOp_mul

Assume $c(s,1)=1$ for every $s$. Apply the triple identity to $(s,1)$ and $(s^{-1},1)$ and substitute $\omega_1=1$. Thus $\omega_s$ and $\omega_{s^{-1}}$ are mutual inverses. Multiply the general triple identity on the left by $\omega_{gh}$ to obtain $\omega_g\omega_h=c(g,h)\omega_{gh}$. [Lean source · Obtaining inverses and then the multiplication law](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=50#L47)

### L52 Heisenberg.IsVacuum.modelInner_weilOp

The reproducing inner product gives

$$
\langle\omega_g v,w\rangle
=\overline{\Delta(g)}\int\overline{v(y)}\,w(gy)\,d\mu(y).
$$

For $\langle v,\omega_{g^{-1}}w\rangle$, substitute $z=gy$ and use $\Delta(g^{-1})=\overline{\Delta(g)}$ to get the same expression. Thus $\omega_{g^{-1}}$ is the inner-product adjoint of $\omega_g$. The triple identity with $c(g,1)=1$ gives $\omega_{g^{-1}}\omega_g=1$. Applying $\omega_g$ to both arguments therefore preserves the inner product. [Lean source · Finding the adjoint by change of variables and applying the triple identity](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=57#L52)

### L61 Heisenberg.IsVacuum.cocycleRadical

Apply the multiplication law and associativity, then cancel the invertible operator $\omega_{ghk}$ to obtain

$$
c(g,h)c(gh,k)=c(h,k)c(g,hk).
$$

Set $R=\{s:\forall g,\ c(g,s)=1\}$. The identity belongs to $R$ by $c(g,1)=1$. For $s,t\in R$, apply the cocycle identity to $(g,s,t)$ to get $c(g,st)=1$. For $s\in R$, apply it to $(g,s^{-1},s)$ to get $c(g,s^{-1})=1$. Thus $R$ is a subgroup. [Lean source · Deriving the cocycle identity from associativity and checking the subgroup conditions](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=64#L59)

### L68 Heisenberg.IsVacuum.weilRep

If the cocycle is identically $1$, the multiplication identity is $\omega_g\omega_h=\omega_{gh}$. Together with the identity action this gives a group representation by bounded linear operators. [Lean source · Constructing the Weil representation for the trivial cocycle](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=68#L66)

### L70 Heisenberg.IsVacuum.modelInner_weilRep

The Weil representation uses the Weil operators with trivial cocycle. In particular $c(g,1)=1$ for every $g$, so the inner-product identity for the operators applies. [Lean source · Applying the inner-product identity with the trivial cocycle](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=71#L70)

### L75 Heisenberg.IsVacuum.weilRep_heisOp

The Heisenberg representation used in $I_g$ is $y\mapsto\varrho(gy)$. Its integrated equivariance gives $I_g(\varrho(x)v,e)=\varrho(gx)I_g(v,e)$. Multiply by $\Delta(g)$ to get $\omega_g\varrho(x)=\varrho(gx)\omega_g$. [Lean source · Equivariance for the transformed Heisenberg representation](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=76#L75)

### L78 Heisenberg.IsVacuum.weilRep_eq_integral

Start with $\Delta(g)\int v(y)\varrho(gy)e\,d\mu(y)$. By measure preservation of $g$, set the new variable to $gy$ to get $\Delta(g)\int v(g^{-1}y)\varrho(y)e\,d\mu(y)$. [Lean source · Passing the action from the translation to the integral coefficient](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=79#L78)

### L81 Heisenberg.IsVacuum.conj_delta_mul_weilRep_vacElem

Expand the two operators in $\omega_g\omega_{g^{-1}}e=e$. The integrated composition identity makes the left side $\Delta(g)\Delta(g^{-1})I_1(e,I_g(e,e))$. By the rank-one identity this vector is $\Delta(g^{-1})(\omega_g e)(0)e$. The vacuum is nonzero and $\Delta(g^{-1})=\overline{\Delta(g)}$, so cancel the vacuum to obtain

$$
\overline{\Delta(g)}\,(\omega_g e)(0)=1.
$$

[Lean source · Applying the operator identity to inverse group elements and evaluating at zero](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=82#L81)

### L84 Heisenberg.IsVacuum.continuous_weilRep

Assume the group topology is first countable. For fixed $v$ the integrand of $I_g(v,e)$ is continuous in $g$ and bounded in norm by the integrable function $|v(y)|\|e\|$. Dominated convergence gives continuity in $g$. For fixed $g$ the Lipschitz constant in $v$ is at most $\|e\|$, uniformly in $g$. The triangle inequality gives joint continuity in $(g,v)$. Multiplication by the continuous multiplier $\Delta(g)$ gives joint continuity of the Weil action. [Lean source · Combining dominated convergence and a uniform operator bound](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=87#L84)
