# Integrality away from the level and local norms of determinant characters

A number $c\in\mathbb C$ is integral away from $q$ if $|\iota(c)|_\ell\le1$ for every prime $\ell$ coprime to $q$ and every field embedding $\iota:\mathbb C\hookrightarrow\mathbb C_\ell$. For a finite adelic unitary matrix, $\operatorname{integralAbove}(n,\ell)$ requires the local component to be integral and invertible at every place above $\ell$. [Definition of integrality away from the level](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l30-integralaway) · [Integral level above a specified prime](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l88-integralabove)

## Passing the conditions away from the level to coefficients

### L21 div_mem_integralAway

Suppose the natural number $c$ divides $d q^k$. If $c=0$, division in Lean gives $d/c=0$, which is integral away from the level. If $c\ne0$, write $d q^k=c a$ for a natural number $a$. Fix a prime $\ell$ coprime to $q$ and an embedding $\iota$. Then $q$ is an $\ell$-adic unit, giving

$$
|\iota(d/c)|_\ell=|a/q^k|_\ell=|a|_\ell\le1.
$$

The same estimate holds for every relevant $\ell$ and $\iota$, so $d/c$ is integral away from $q$. [Lean source · using the divisibility identity and the fact that $q$ has local norm $1$](/?file=src%2FNew%2FSeesaw%2FIntegralAway.lean&view=source&end=23#L21)

### L26 localLevel_le_integralAbove_of_coprime

Assume $\gcd(\ell,q)=1$ and let $w$ be a prime ideal of $E$ above $\ell$. If $q$ also belonged to $w$, Bézout's identity would put $1$ in $w$, a contradiction. Hence $w$ is among the places away from $q$. A unitary matrix that is integrally invertible away from $q$ is therefore integrally invertible at each place above $\ell$. [Lean source · using coprimality to compare the two integral levels](/?file=src%2FNew%2FSeesaw%2FIntegralAway.lean&view=source&end=27#L25)

### L29 Parameters.norm_finMultiplier_eq_one

Let $g$ be integrally invertible at all places above $\ell$ and let $u$ be its saturating matrix. At $w\mid\ell$ the matrix $g_w$ is integral, so the identity can serve as the local saturating matrix. The determinant of the chosen $u_w$ then also has multiplicative valuation $1$. Now $\Delta_f(g)=\chi_f(\det u)$, and the product formula for $|\iota(\chi_f(\det u))|_\ell$ uses only places induced by $\iota\circ\Phi_v\circ\mathrm{conj}$. All are above $\ell$, so every factor has norm $1$. This gives $|\iota(\Delta_f(g))|_\ell=1$. [Local determinant comparison for saturating bases](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l89-satv_det_saturatingelem) · [Local norms of the normalized character](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l79-weildatanorm_map_chifin) · [Lean source · checking norm $1$ at every factor above $\ell$](/?file=src%2FNew%2FSeesaw%2FIntegralAway.lean&view=source&end=32#L29)

### L34 AutChar.HasWeight.norm_padic_det

For a weighted automorphic character $a$, regard the determinant of the finite matrix $g$ as a norm-one idele with infinite components $1$. The $\ell$-adic norm of $a$ on this idele is a product of powers of local norms. Each place is induced by $\iota\circ\Phi_v$ and thus lies above $\ell$. Since $g_w$ is integrally invertible, $\det g_w$ is a local unit with norm $1$, which remains $1$ after raising it to a weight. Thus $|\iota(a(\det g))|_\ell=1$. [Local norm formula for a weighted automorphic character](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l127-autcharhasweightnorm_padic_eq_prod) · [Lean source · substituting the fact that the local determinants are units](/?file=src%2FNew%2FSeesaw%2FIntegralAway.lean&view=source&end=36#L34)
