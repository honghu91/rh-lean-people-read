# Weyl weights and norm bounds for products of polynomials

### L11 HasWeightNormLe

The condition $\mathrm{HasWeightNormLe}(p,\kappa,F,b)$ means that there is a Weyl vector $\xi$ of weight $\kappa$ representing the polynomial $F$, with $\|\xi\|_{\mathrm{Weyl}}^2\le b$ whenever $p$ holds. [Lean source · Definition](/?file=src%2FNew%2FRows%2FSemiInvariantNorm.lean&view=source&end=11#L9)

### L13 HasWeightNormLe.prod

The empty product is represented by the constant vector of weight zero and squared norm one. In the induction step, take the vector representing the product of the factors already included and add the factor of weight $\kappa_i$. Graded multiplication of Weyl polynomials gives a representative in the sum of the weights, with polynomial equal to the product. The Cartan product norm inequality bounds the squared norm of this vector by the product of the two squared norms. If $p$ holds, substitute the bounds for the factors to obtain weight $\sum_i\kappa_i$ and squared norm bound $\prod_i b_i$. [Lean source · Empty product, graded multiplication, and induction on the norm bound](/?file=src%2FNew%2FRows%2FSemiInvariantNorm.lean&view=source&end=20#L13)
