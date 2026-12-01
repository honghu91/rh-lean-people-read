# Residue characters of determinants of integral adelic points

### L17 AutChar.HasWeight.apply_det_eq_prod

Because $k\in K_f$, its matrix entries are integral finite adeles, so its finite determinant is integral as well. In `detFin`, the infinite components are set to the identity, so the infinite factor in the character formula is $1$. The finite factor is the product of the reduced characters at the finite places. The character $\psi$ is trivial away from the places $w_i$, so `finprod_tame_eq_prod_reduceU1` restricts the product to these distinct places $w_i$. Reduction is a ring homomorphism and commutes with determinants. Reducing the determinant therefore gives the determinant of the reduced matrix, which yields the right-hand side. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharOfDet.lean&view=source&end=22#L17)

### L24 AutChar.HasWeight.apply_det_eq_one

Since $k\in K_f$, its finite determinant is integral. The calculation in L17 gives $1$ for the infinite factor. The tame part is trivial at every finite place, so the product can be taken over the empty set and equals $1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharOfDet.lean&view=source&end=25#L24)
