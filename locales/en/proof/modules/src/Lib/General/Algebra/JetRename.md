# The jet pairing under variable renaming

### L10 jet_rename

With $Q=\operatorname{rename}_e(P)$, prove the formula by induction on $P$. For a monomial $P=aX^\alpha$, renaming along the injection $e$ gives exponent $e_*\alpha$, with zero exponents outside the image. The corresponding power-series coefficient remains $[X^\alpha]F$. By `jet_monomial` the jet pairing is that coefficient multiplied by $a\prod_i\alpha_i!$. The extra zero exponents contribute factors $0!=1$, and $e$ identifies the remaining factors bijectively. The two sides agree for monomials, and additivity in the polynomial extends the identity to $P$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FJetRename.lean&view=source&end=12#L10)
