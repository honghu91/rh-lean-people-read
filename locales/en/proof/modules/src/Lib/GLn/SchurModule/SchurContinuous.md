# Continuity of Schur matrices

### L10 continuous_schur

Over a commutative topological ring $R$, take the generic family $X$ of square matrices whose entries are independent variables. Every entry of $S_\kappa(X)$ is a polynomial. For a family $g$ of actual matrices, the base-change formula gives $S_\kappa(g)=\operatorname{ev}_g(S_\kappa(X))$. Evaluating polynomials uses finitely many continuous additions and multiplications. Hence every entry depends continuously on $g$, and the matrix-valued map is continuous. [Lean source · Evaluate polynomial entries of the generic Schur matrix](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurContinuous.lean&view=source&end=13#L8) · [Base change for Schur matrices](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l155-schur_map)
