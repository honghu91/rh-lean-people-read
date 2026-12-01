# Subgroup indices in a finite direct product

### L9 index_pi_univ

Put $G=\prod_iG_i$ and $H=\prod_i H_i$. Two elements of $G$ lie in the same left coset precisely when their coordinates lie in the same left coset of each $H_i$, by `QuotientGroup.leftRel_pi`. The componentwise map on cosets gives $G/H\simeq\prod_i(G_i/H_i)$ by `Setoid.piQuotientEquiv`. Natural-number cardinalities multiply for products over a finite index type, by `Nat.card_pi`. This gives the index formula, using Lean's convention that the natural-number cardinality of an infinite factor is zero. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FIndexOfProduct.lean&view=source&end=11#L9)
