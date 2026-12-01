# Vanishing of descents after adding hyperbolic planes

### L17 eq_zero_of_heckePolyOp_eq_zero

Let $F$ be bounded and spherical at the split place $w$, and assume $H_w(X)F=0$. Put $q=q_w$ and let $m$ be the rank of the group carrying the representation. Expand the Hecke operator as a sum of right translations indexed by subspaces over the residue field. The coefficient of the zero subspace is $1$. Isolate that translation, take absolute values, and bound the remaining terms by $\|F\|_\infty$. As the isolated translation is bijective, every point satisfies

$$
|F(g)|\le \|F\|_\infty
\left(\prod_{i=0}^{m-1}(1+q^i|X|)-1\right),
$$

The product comes from the $q$-binomial formula over the residue field. [Lean source · Spherical expansion and the uniform supremum bound](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=28#L14) · [Subspace expansion of the spherical Hecke operator](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l32-heckepolyop_eq_sum)

From $q^{m+1}|X|\le1$ we obtain

$$
|X|\sum_{i<m}q^i\le \frac{1}{q(q-1)}\le \frac12<\log2.
$$

By $1+t\le e^t$ for nonnegative $t$, the product is less than $2$, so the bracket is strictly less than $1$. Taking the supremum gives $\|F\|_\infty=0$. [Lean source · Geometric-series bound below $1$](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=28#L24)

### L35 DescentsVanish.integral_sourceTerm_eq_zero

Assume all allowed descents to the smaller space $W$ vanish. Apply Iwasawa decomposition with respect to the adapted parabolic to the point $g$ of the larger space, obtaining a unipotent radical factor, a Levi factor and a compact factor. The radical acts trivially on the source zero term, since the selected coordinates are evaluated at zero. The Levi formula leaves the Weil action for the smaller group and a scalar. The compact factor changes the test datum. [Lean source · Iwasawa decomposition and the zero term](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=44#L35) · [Zero-term formulas for the Levi and the unipotent radical](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l325-spacesplittingsourceterm_levi "Starts at the first subsection for these definitions or lemmas")

The compact action preserves the prescribed vacuum projection, and evaluating the mixed model at the zero coordinates preserves the required projection condition. Thus the integral is a scalar multiple of an allowed descent to the smaller space. It vanishes by hypothesis. [Lean source · Preserve the projection and use vanishing on the smaller space](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=44#L42)

### L49 descentsVanish_add_planes

Let $V$ be definite of rank $n$ and let the original source $W$ have rank $r$. Add $p$ hyperbolic planes in an adapted splitting to obtain $W'$ of rank $m=r+2p$. Assume $n>2r+2p+3$, the vacuum condition at the conjugate $\bar w$ of the split place $w$, and that the base change of $a$ is unramified there. Let $Y$ be an automorphic function spherical at $w$ with $H_w(X)Y=0$, where $|X|=q^{(r+2-2n)/2}$. The allowed descents to the smaller source with character $a$ vanish by hypothesis. We seek the corresponding vanishing for the larger source with $a\upsilon^p$. Induct on $p$. When $p=0$ the source zero term is the original source datum and the preceding result applies. For $p>0$, continuity and the spanning property of the allowed data reduce the calculation to one real polynomial vector tensored with a finite vacuum translate. Write $F$ for its descent. [Definition of the allowed descents](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FDescentsVanishDef.lean#l11-descentsvanish) · [Lean source · Induction and reduction of the test datum](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=63#L46)

**Transfer the Hecke annihilation from $Y$ to $F$.** Use spherical Hecke transfer at the vacuum place $\bar w$. The adjoint pairing formula moves $H_w(X)$ from $Y$ to the kernel. Set $k=n-m$. Transfer expresses the kernel-side operator as the product of $k$ Tate factors times the source-side Hecke operator at $X'$ with $|X'|=q^{k/2}|X|$. The $i$th Tate factor is $1-\alpha_i$, with $|\alpha_i|=q^{i+m/2}|X|$ for $0\le i<k$, since the unramified automorphic character contributes a local value of modulus $1$. We have

$$
q^{i+m/2}|X|\le q^{k-1+m/2+(r+2-2n)/2}=q^{-p}<1
$$

Every Tate factor is therefore invertible. Thus $F$ is spherical and $H_w(X')F=0$. Also $q^{m+1}|X'|=q^{r+p+2-n/2}\le1$ by the strict integer rank inequality. Boundedness of $F$ will now imply $F=0$ by the maximum principle above. [Lean source · Hecke transfer, adjointness and exponent comparison](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=79#L64) · [Hecke transfer for vacuum data](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l86-hecke_transfer_of_equivariant) · [Annihilation of bounded functions](#l17-eq_zero_of_heckepolyop_eq_zero)

**Bound the kernel with its zero term removed.** Split off one hyperbolic plane using the adapted splitting. On applying theta evaluation, the zero term is the average over a quotient of adelic vectors by rational vectors, along translations associated with that plane. Thus for a test vector $\Phi$, the functional

$$
\ell(\Phi)=\theta(\Phi)-\theta(\operatorname{zeroTerm}(\Phi))
$$

is bounded by any common bound for the differences $\theta(\Phi)-\theta(\rho(b)\Phi)$ over translations $b$. Write $H$ for the source height. If $H>2$, choose a short nonzero rational isotropic vector and use Witt extension to carry the isotropic direction of the adapted plane to this vector. The definite target has a short basis with uniformly bounded lengths. Rational invariance keeps the descent value fixed under the resulting change of source point. After this move, the short vector and short basis give the length product bound needed for the kernel estimate. Moderate growth of the kernel and its zero term supplies the growth bound for their difference. With the averaging condition just proved, the kernel estimate at decay exponent $0$ gives a bound uniform in the source point for the fixed test datum. [Lean source · Averaged difference, short isotropic vector and kernel bound](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=104#L80) · [Conditions and proof of the kernel estimate](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l80-exists_norm_name_le)

**Recover the full descent.** The integral of the removed term is a source zero-term integral for the adapted splitting with $p-1$ planes already added. The induction hypothesis and zero-term vanishing show that it is zero. Thus $F$ is the integral of the remaining kernel times $Y$. On the definite target, boundedness of $Y$ and finite volume turn the kernel bound into a uniform bound for $F$. The Hecke annihilation and the bound on $X'$ now force $F$ to vanish at every point, completing the induction. [Lean source · Remove the vanishing zero term and bound the remaining integral](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=109#L105)

[Lean source](/?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean&view=source&end=109#L49)
