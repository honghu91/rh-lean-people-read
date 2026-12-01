# A Hecke trace formula by weighted coset sums

### L15 trace_eq_weighted_sum

For each $i$, define $J_i:W\to M$ by requiring its image in the function space to satisfy
$$
(\iota J_i v)(g)=\sum_{\gamma\in S_i(g)}\rho(\gamma)v .
$$
The sum is finite. When $g$ is multiplied on the left by $e(\delta)$, the coset condition gives $S_i(e(\delta)g)=\delta S_i(g)$, so the function transforms by $\rho(\delta)$. The coset condition is unchanged under right multiplication of $g$ by an element of $K$. If $g\in D$, the set is empty and the function vanishes. The characterization of the image of $\iota$ and its injectivity make this a well-defined linear map to $M$.

Let $E_i$ be evaluation at $r_i$ after applying $\iota$. For $\psi\in M$ and $\gamma\in S_i(g)$, the elements $e(\gamma)r_i$ and $g$ differ by right multiplication by an element of $K$. Hence $\rho(\gamma)(E_i\psi)=(\iota\psi)(g)$. When $g\notin D$, the normalization of the weights gives $\sum_i w_i\,(\iota J_i E_i\psi)(g)=(\iota\psi)(g)$. When $g\in D$, both sides vanish. Thus $\sum_i w_iJ_iE_i=1$. In particular the sum map from the finite product $W^I$ given by the $J_i$ is surjective. This shows $M$ is finite-dimensional.

Cyclicity of trace now gives $\operatorname{tr}(T)=\sum_i w_i\operatorname{tr}_W(E_iTJ_i)$. Expand $T$ as right translations over the finite support of the group-algebra element. In the summand for the translation by $g$, evaluation of $E_iTJ_i$ uses $S_i(\sigma^{-1}(r_i g))$, whose member $\gamma$ contributes $a_gs\rho(\gamma)$. Since $\sigma$ preserves $K$, membership in this set is equivalent to the following condition.
$$
gK=\bigl(r_i^{-1}\sigma(e(\gamma))\sigma(r_i)\bigr)K.
$$
For each element of the finite support, only finitely many $\gamma$ meet the condition. We may thus regroup by $\gamma$. For a fixed one, collecting the corresponding coefficients $a_g$ gives $\operatorname{cosetFn}(K,a)$ at the displayed coset. Taking the trace and summing with the weights indexed by $i$ gives the formula. [Lean source](/?file=src%2FLib%2FShimura%2FTraceFormula%2FTraceFormula.lean&view=source&end=35#L15)
