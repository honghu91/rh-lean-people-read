# Local components of determinant characters

### L13 upsilonU1_det_of_mem_Kf

Use the trivial tame part supplied by `upsilonU1_hasWeight` in `AutChar.HasWeight.apply_det_eq_one`. The character therefore takes the value $1$ on the finite determinant of an element of the integral compact subgroup. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=14#L13)

### L16 spaceChar_rankTwist

Write $\#n=2r$. The rank twist is $\nu\upsilon_{U(1)}^r$. Base change is a group homomorphism, and `baseChange_upsilonU1` says that the base change of $\upsilon_{U(1)}$ is $\upsilon^2$. Expanding `spaceChar` now gives $\nu_{\mathrm{BC}}(\upsilon^2)^r\upsilon^{-2r}=\nu_{\mathrm{BC}}$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=18#L16) · [Base-change formula](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l62-weildatabasechange_upsilonu1)

### L20 atPlaces_of_mem_trivialOn

The condition $k\in\mathrm{trivialOn}(n,P)$ requires $k_w=1$ at every $w\in P$. The homomorphism `atPlaces` takes those local components of a finite adelic matrix. Comparing the components gives $\mathrm{atPlaces}(P,k)=1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=21#L20)

### L25 localChar_det

Expand `localChar` at the determinant of the invertible matrix. The resulting factors at each $w\in P$ are the local character value and the $k$-th power of the square root of the local absolute value. Taking determinants commutes with projection to the places, so their local inputs are $\det(g_w)$. By `detOn_eq_prod`, the product of the corresponding one-place idèles is $d=\operatorname{detOn}(P,g)$. Multiplying the local values of $\xi$ gives $\xi(d)$, and multiplying the local absolute values gives $\mathrm{ideleAbs}(d)$. Those absolute values are positive, so their square roots multiply to the square root of their product. Integer powers also commute with products, giving the claimed identity. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=30#L25)

### L32 SplitTameChar.exists_atPlaces_eq

Project the local matrix $g$ to the places in $\mathfrak c.S$. This finite set is disjoint from its conjugate. By `atSplits_mem_supportedOn`, the components extend to a finite adelic unitary matrix $k$ with the required support. By `atPlace_atSplits` the components of $k$ at the specified places are precisely the original components. Comparing them gives $\mathrm{atPlaces}(\mathfrak c.S,k)=g$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=34#L32)

### L36 SplitTameChar.nu_det_of_mem_Kf

The condition $k\in K_f$ makes the finite determinant integral, so apply `nu_apply_of_integral` to $\operatorname{detFin}(s,k)$. The infinite components are $1$, leaving the components of $\mathfrak c.\chi$ at the selected places. Taking determinants commutes with the ring homomorphisms that project to these places, so the resulting input is the determinant of $\mathrm{atPlaces}(\mathfrak c.S,k)$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=38#L36)
