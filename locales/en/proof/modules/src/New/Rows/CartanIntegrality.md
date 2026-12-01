# Loss of integrality for the Cartan product at a glued lattice

### L19 DividedSplitting.loss

At each infinite place, multiply the sum of the positive weight's column counts by the number $|a|$ of divided columns, and multiply the sum of the negative weight's column counts by the rank $|m|$ of the negative block. Add the two terms over the infinite places. This is the exponent of the denominator to clear for the Cartan product. [Lean source · Definition of the exponent](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=20#L17)

### L29 DividedSplitting.norm_schur_inv_cols_le_weylGauge

Let $\varpi$ be the finite generator of the base modulus $M_0$, and let $M$ be a nonzero integer in its ideal. The lattice datum $L$ ensures that $\varpi\gamma_L^{-1}$ is integral. Let $T$ be the $f$-columns of $\gamma_L^{-1}$. Use the column vanishing hypothesis to choose an invertible matrix $K$ modulo $M_0^2$ and a compact-group lift $k$. The columns of $\varpi^2 Tk$ outside $S$ lie in $(\varpi^2)$. Cancelling the square of the generator shows that these columns of $Tk$ are integral. Inside $S$, multiplication by $M$ gives integral columns because $M/\varpi$ is integral. Let $D_S$ be diagonal with entries $M$ on $S$ and $1$ elsewhere. Then $B=TkD_S$ is integral everywhere. [Lean source · Reduction and clearing denominators column by column](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=46#L24)

By $g^{-1}\operatorname{inc}(f)=\operatorname{inc}(f)h^{-1}$, the desired $f$-columns of the inverse are $Th^{-1}=BD_S^{-1}k^{-1}h^{-1}$. The bounds on the column heights allow the Schur action to be factored along this product. The Schur matrix of the integral matrix $B$ preserves the unit lattice. The factor $k^{-1}h^{-1}$ gives the Weyl gauge at $hk$, equal to that at $h$. Each diagonal weight exponent of $D_S^{-1}$ counts occurrences of the letters from $S$ in the corresponding tableau. Each letter occurs at most once per column, so the exponent is at most $|S|\sum_{i<|l|}\kappa_\tau(i)$. Summing over the infinite places gives the factor $|M|_p^{-\nu}$, with $\nu=\sum_\tau |S|\sum_{i<|l|}\kappa_\tau(i)$. [Schur matrix product under the column height condition](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean#l42-hascolumnsbelowschur_mul_schur) · [Bound on the total occurrences of the tableau letters](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l31-sum_tableauweight_le) · [Lean source · Composing Schur matrices and estimating the tableau weights](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=51#L37)

[Lean source](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=51#L29)

### L56 DividedSplitting.weylGauge_cartanProduct_le

Let $g=\operatorname{diag}(h_1,h_2)$ in block order and consider the Cartan product at $g\gamma_L$. Moving the Weyl action inside the Cartan product applies the Schur action of the corresponding inverse columns to each input. For the positive block, the vanishing condition of the glued datum lets us apply L29 with $S=V.\mathrm{dividedEmb}(a)$. In the negative block, unitarity turns the transpose into a conjugate inverse. Apply L29 with the conjugate embedding and $\bar\eta$, allowing all negative block columns in $S$. The two exponents sum to the $\mathrm{loss}$ of L19. The maximum coordinate norm of a tensor product equals the product of the norms, and the integral Cartan matrix has operator norm at most one for the $p$-adic coordinate norm. Thus the Weyl gauge of the product at $g\gamma_L$ is at most

$$
|M|_p^{-\mathrm{loss}}\,
\operatorname{gauge}_{\iota_p}(h_1,y)\,
\operatorname{gauge}_{\iota_p\circ\operatorname{conj}}(h_2,\bar\eta).
$$

[Lean source · Cartan equivariance, the two bounds, and conjugation](/?file=src%2FNew%2FRows%2FCartanIntegrality.lean&view=source&end=69#L53)
