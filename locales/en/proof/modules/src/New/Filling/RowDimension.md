# Dimension of the row space and mass

## Order of the parameters

### L10 Data.decrPosition_paramW

The function `decrPosition` counts the coordinates whose parameters strictly exceed the given one. The parameter `paramW` is strictly decreasing in `basisNumber`, so the parameters larger than the $i$th are exactly those numbered below $\mathrm{basisNumber}(i)$. The numbering is a bijection with $\{0,\ldots,r-1\}$, so their count is $\mathrm{basisNumber}(i)$. [Strict ordering of the parameters](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l42-datacard_filter_basisnumber "Starts at the first subsection for these definitions or lemmas") · [Lean source · Counting by the numbering](/?file=src%2FNew%2FFilling%2FRowDimension.lean&view=source&end=11#L10)

## Bounding dimension by mass

### L15 Data.finrank_rows_le_mass

**Proposition.** Write $D_0=\dim_{\mathbb C}\mathcal R$, let $\deg_{\rm B}$ be the product of the Bessel degrees, and let $\mathrm{mass}_r$ be the mass of the genus of $\mathcal O_E^r$. Then $D_0\le|\mathcal G|\deg_{\rm B}\,\mathrm{mass}_r$.

**Proof.** The trace identity for exchanging good forms identifies the dimension of $\mathcal R$ with that of the good forms on a step $W_j$. This space lies in the full space of forms at that level, so it suffices to bound the dimension of the full space. The gap condition on the parameter gives the corresponding Harish–Chandra weight. The equivalence for forms in the standard model then identifies the full space with the algebraic forms of this weight. [Transfer of dimension for good forms](/proof/notes?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean#l116-datafinrank_rows_eq_finrank_goodforms) · [Lean source · The parameter gives the equivalence with algebraic forms](/?file=src%2FNew%2FFilling%2FRowDimension.lean&view=source&end=21#L17)

At the chosen level the stabilizers are trivial, so the dimension is the number of double cosets times the dimension of the weight representation on each double coset. The double-coset count is the weighted class sum of the constant $1$ at that level. The level-index formula makes this $|\mathcal G|$ times the class sum at the maximal compact level, which is $\mathrm{mass}_r$. The dimension of the weight representation is the product of the formal degrees at the infinite places. Matching parameters identifies this product with $\deg_{\rm B}$. Multiplying the three factors gives the bound. [Dimension formula for the level space](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l134-finrank_levelspace_smoothformrep) · [Weighted class sum for trivial stabilizers](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l108-card_classes_eq_classsum) · [Mass formula for the standard lattice](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l182-classsum_stdratpoints_eq_mass) · [Lean source · Double-coset count, mass and formal degrees](/?file=src%2FNew%2FFilling%2FRowDimension.lean&view=source&end=25#L21)

[Lean source](/?file=src%2FNew%2FFilling%2FRowDimension.lean&view=source&end=25#L15)
