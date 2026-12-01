# Fixed periods and local operators for crystalline representations

### L16 OverGp

For a prime $p$ and a group $\Gamma$, this class records a group homomorphism $j:\Gamma\to G_p$ and a proof that its image is an open subgroup of $G_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=17#L16)

### L21 GroupOverGp

Bundle the underlying type $G$, its group structure, and an `OverGp` structure on $G$. The bundle gives both the open-image homomorphism and its domain. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L21)

### L32 The underlying type of a group over the local Galois group

To view a bundled `GroupOverGp` object as a type, take its underlying group type $G$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L32)

### L36 tensorAction

Let $m$ act on $B$ and let $f$ act on $T$. The first action commutes with $\mathbb Z_p$ scalars, and the second is $\mathbb Z_p$-linear by restriction of scalars. They therefore induce the tensor-product endomorphism given on pure tensors by $b\otimes x\mapsto (m\cdot b)\otimes f(x)$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=37#L36)

### L41 fixedPeriods

Take those $x$ in $B\otimes_{\mathbb Z_p}T$ for which $(j(g)\otimes\rho(g))x=x$ holds eventually in $g$ along the filter $F$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=42#L41)

### L46 IsAdmissible

Use $B_{\mathrm{cris}}$ as the period ring and require the vectors in `fixedPeriods` to span $B_{\mathrm{cris}}\otimes_{\mathbb Z_p}T$ over $B_{\mathrm{cris}}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L46)

### L49 IsCrystalline

Use the top filter in the admissibility condition. A predicate holds eventually along this filter exactly when it holds for each $g\in\Gamma$, so the fixed vectors for the full group must span. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L49)

### L53 crysCocycles

Take the functions $c:\Gamma\to T$ satisfying $1\otimes c(g)=(j(g)\otimes\rho(g))y-y$ for a single $y\in B_{\mathrm{cris}}\otimes_{\mathbb Z_p}T$ and every $g$. The zero function has witness $y=0$. For a sum of two functions, use the witness $y+y'$, since the tensor inclusion and the group action are additive. For $a\in R$, let $M_a$ multiply the $T$ factor by $a$. The action $\rho(g)$ is $R$-linear, so $M_a$ commutes with the diagonal action. Apply $M_a$ to the defining equality to see that $M_a y$ is a witness for $ac$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=56#L53)

### L60 IsWeilPair

Require $s^{-1}$ to induce $x\mapsto x^{p^m}$ on the residue field of the valuation ring of $\overline{\mathbb Q}_p$. This fixes the inverse Frobenius convention for a Weil pair. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L60)

### L64 isWeilPair_zero_iff

For $m=0$ we have $p^m=1$, so the condition means that $s^{-1}$ is in inertia. A subgroup is closed under inversion, so this is equivalent to $s$ being in inertia. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=65#L64)

### L68 χ

Set $\chi(g)=\chi_p(j(g))$ by composing the $p$-adic cyclotomic character of $G_p$ with $j$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L68)

### L70 nearOne

Write $j=\operatorname{toGp}:\Gamma\to G_p$. Pull back the neighbourhood filter of the identity in $G_p$ along $j$ to obtain the filter `nearOne` on $\Gamma$. Its basis consists of $j^{-1}(U)$ as $U$ ranges through the identity neighbourhoods of $G_p$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L70)

### L72 eventually_nearOne_apply_eq

For fixed $c\in\overline{\mathbb Q}_p$, `isLocallyConstant_smul` makes its orbit map on $G_p$ locally constant. The elements fixing $c$ therefore form a neighbourhood of the identity. Pull back this neighbourhood along $j$ to obtain $j(g)c=c$ eventually in `nearOne`. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=73#L72)

### L77 Dpcris

Use $B=B_{\mathrm{cris}}$ in `fixedPeriods` and take the pullback along $j$ of the identity neighbourhood filter. A vector is in the resulting set if some identity neighbourhood has the property that every $g$ mapping into it fixes that vector. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L77)

### L81 IsPotCrys

Use `IsAdmissible` with the pullback of the identity neighbourhood filter. This requires $D_{\mathrm{pcris}}(T)$ to span the full period tensor product over $B_{\mathrm{cris}}$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L81)

### L85 HasHodgeTateWeight

In the tensor product using $\mathbb C_p$ as period ring, a vector $y$ has weight $u$ if for every $g$ it satisfies $(j(g)\otimes\rho(g))y=\chi_p(j(g))^{-u}y$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=86#L85)

### L90 hodgeTateMaps

Among $\gamma$-semilinear maps $f:T\to\mathbb C_p$, take those for which each $x$ satisfies $f(\rho(g)x)=\chi(g)^{-u}j(g)(f(x))$ eventually along `nearOne`. The zero map satisfies the equality. To add two maps, intersect the neighbourhoods on which each equality holds and add. For a scalar $a$ in $\overline{\mathbb Q}_p$, `eventually_nearOne_apply_eq` gives that $j(g)$ eventually fixes $a$. Intersect this condition with the one for $f$ at the given $x$ to get the equality for $af$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=93#L90)

### L97 jump

Take the `finrank` over $\overline{\mathbb Q}_p$ of the subspace of semilinear maps of weight $u$ as the jump multiplicity. By definition, `finrank` is zero for an infinite-dimensional space. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L97)

### L101 HasJumps

For every integer $u$, require the jump multiplicity at $\gamma$ to equal the number of occurrences of $u$ in the integer multiset $J$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L101)

### L105 linearFrob

Use classical choice among $B_{\mathrm{cris}}$-linear endomorphisms to pick a $\beta$ agreeing with $(\varphi^m j(s))\otimes\rho(s)$ on $D_{\mathrm{pcris}}(T)$. If such an endomorphism exists, the chosen one has this property. If the condition is unsatisfiable, the choice gives an arbitrary value. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=106#L105)

### L108 coefEnd

Let $r$ in $R$ act on $T$ by scalar multiplication, then extend this $\mathbb Z_p$-linear operator to $B_{\mathrm{cris}}$. The resulting $B_{\mathrm{cris}}$-linear operator is $b\otimes t\mapsto b\otimes rt$ on pure tensors. The scalar action and `End.baseChangeHom` both preserve addition, multiplication, and the unit, so their composite is a ring homomorphism. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source&end=109#L108)

### L113 IsKilledBy

Require potential crystallinity and that evaluating $P$ at $\beta_{s,m}$ gives the zero endomorphism. A polynomial coefficient $a\in R$ acts by multiplying the $T$ factor of the tensor product by $a$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L113)

### L117 matrixRep

Each value of the group homomorphism $r$ is an invertible matrix. Its underlying matrix acts by left multiplication on column vectors in $R^n$. The identity matrix and matrix multiplication give the identity and composition laws. [Lean source](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean&view=source#L117)
