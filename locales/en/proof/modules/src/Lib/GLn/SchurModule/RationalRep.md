# Determinant twists of Weyl representations

### L11 weylRep

Let $R$ be a commutative ring and let $g_\tau$ be invertible matrices at the respective places. Fix integers $e_\tau$. The Weyl action for the weight is given by

$$
\rho_{\kappa,e}(g)=
\left(\prod_\tau\det(g_\tau)^{e_\tau}\right)S_\kappa(g).
$$

The determinants are units, so negative integer powers are defined. The equal-rank Schur multiplication formula gives $S_\kappa(gh)=S_\kappa(g)S_\kappa(h)$. The determinant twist is a multiplicative scalar character and commutes with matrix multiplication, so the matrix-valued map preserves identity and multiplication. [Lean source · Multiply the Schur action by integer powers of unit determinants](/?file=src%2FLib%2FGLn%2FSchurModule%2FRationalRep.lean&view=source&end=13#L9) · [Multiplication formula for Schur matrices](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l163-schur_mul_left)
