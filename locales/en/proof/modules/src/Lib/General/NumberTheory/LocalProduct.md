# A finite product of local completions

Let $P$ be a finite set of finite places and write $E_w$ and $\mathcal O_w$ for the completion and ring of integers at each place. The semilocal structure combines the local data coordinatewise. [Ring of integers, uniformizer and Haar measure in a semilocal field](/proof/notes?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean#l47-semilocalfield)

### L13 LocProd

Define $E_P=\prod_{w\in P}E_w$ with the ring operations and topology of the finite product. [Lean source · Finite product of completions](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FLocalProduct.lean&view=source&end=13#L12)

### L17 Semilocal structure of the product

Take the ring of integers $\mathcal O_P=\prod_{w\in P}\mathcal O_w$. Each factor is compact and open with local Haar volume one, so the finite product is compact and open and has volume one. Put $\varpi=(\pi_w)_w$, with each $\pi_w$ a uniformizer. This element is invertible in the ambient ring and integral in each coordinate. Each $\pi_w$ has valuation strictly less than one, so $\varpi^j$ tends to zero coordinatewise and hence in the product topology. For two elements of the ambient ring, use the valuation-pair condition in each factor to choose an idempotent and coefficients. The tuples of those idempotents and coefficients give the required data for the product. [A valuation subring gives a valuation pair](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l384-isvaluationpair_valuationsubring) · [Lean source · Combining the compact open subrings, uniformizers and valuation pairs](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FLocalProduct.lean&view=source&end=23#L17)

### L25 mem_O_locProd

By the definition of the product ring of integers, $x\in\mathcal O_P$ holds exactly when each $x_w$ lies in $\mathcal O_w$, or equivalently $v_w(x_w)\le1$. [Lean source · Membership in the product subring](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FLocalProduct.lean&view=source#L25)
