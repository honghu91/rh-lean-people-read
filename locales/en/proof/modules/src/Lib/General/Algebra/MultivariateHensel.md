# Hensel's lemma in several variables

### L11 IsAICLocal.multivariate_hensel

Let $C=A[X_i]/(X_i-p_i(X))_i$ for the absolutely integrally closed local domain of the theorem. All coefficients of each $p_i$ lie in the maximal ideal. Thus the zero tuple defines $C\to k=A/\mathfrak m_A$. At this point the Jacobian is the identity matrix because the partial derivatives of the $p_i$ vanish after reduction as well. Localize at the Jacobian determinant. The zero tuple still defines a $k$-point, and the resulting presentation is standard smooth of relative dimension zero.

Apply `IsEtaleAt.exists_isStandardEtale` at the $k$-point. After localizing at a further element nonzero at the point, we get a standard étale presentation. The $k$-point specifies a root of a monic polynomial and nonvanishing of the element inverted in that presentation. By `IsAIC.exists_root_map_eq`, the polynomial has a root lifting the specified residue root. At the lifted root, the localized element has nonzero residue, so it is a unit of the local ring $A$. The standard étale presentation therefore gives an algebra map to $A$. Restrict to the initial presentation and take the images $x_i$ of its variables. The map respects the relations, so $x_i=p_i(x)$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FMultivariateHensel.lean&view=source&end=24#L11)
