# Full-rank residue data and rapid decay of theta kernels

A residue matrix with a left inverse modulo $\mathfrak m$ lifts to an adelic matrix with an integral local left inverse at each place dividing $\mathfrak m$. This local condition gives decay of the theta kernel as the source height grows. [Lifting the residue matrix to data at the modulus](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l66-moddatum)

The general decay estimate reduces an adelic shift difference to a small neighbourhood at infinity and then uses a weighted Fock moment. [General decay estimate from short vectors and finite data](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l80-exists_norm_name_le)

### L12 norm_fromBlocks

The block diagonal operator $\operatorname{diag}(x,b)$ acts on the two components of the Euclidean direct sum separately. The squared norm of an image is bounded above by $\max(\|x\|,\|b\|)^2$ times the squared norm of the original vector. Restricting to either summand gives the norm of its block as a lower bound. Thus the operator norm is the maximum of the two block norms. [Lean source · Operator norm under a block-diagonal embedding](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=14#L12)

### L16 isProperMap_inl

Send a unitary element $g$ to $\operatorname{diag}(g,I)$. Recovering the first block is continuous, so the first-block projection of a compact set $C$ in the target is compact. The source unitary group is closed in matrix space, hence its intersection with that projection is compact. The preimage of the original compact set is closed in this intersection by continuity of the block embedding and the Hausdorff property of the target. Thus the preimage is compact and the map is proper. [Lean source · Properness by projection to a block and closedness of the unitary group](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=18#L16)

### L25 modulusResidue

For $w$ dividing $\mathfrak m$, we have $\mathfrak m\subseteq w$. The map from the ring of integers to the residue field at $w$ therefore kills $\mathfrak m$ and factors uniquely through $\mathcal O_E/\mathfrak m$. The resulting map is $\operatorname{modulusResidue}$. [Lean source · The residue map induced by inclusion of ideals](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=26#L24)

### L28 modulusResidue_reduction

On global integers, reduction modulo $\mathfrak m$ followed by passage to the residue field at $w$ equals direct reduction modulo $w$. The two reductions on integral finite adeles are determined by this equality on global integers, so the equality holds on all integral finite adeles. [Extending equality from global integers to integral finite adeles](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l127-modulusapply_reduction_eq_of_algebramap) · [Lean source · Composing reduction modulo the modulus with local reduction](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=29#L28)

### L39 isPrimitiveMatrix_of_liftFn_ne_zero

Suppose the lifted finite function is nonzero at $x$. The relevant matrix entries are then integral at the support of the modulus, and the residue matrix has a left inverse. Fix $w\mid\mathfrak m$. By L28 reduce to its residue field, obtaining the reduction $\bar X_w$ of the local integral matrix $X_w$ and a left inverse satisfying $\bar L\bar X_w=I$. Lift the entries of $\bar L$ to an integral matrix $L$.

The determinant of $LX_w$ is $1$ modulo $w$, and so is a unit in the local ring of integers. Thus $LX_w$ has an integral inverse and $(LX_w)^{-1}L$ is an integral left inverse of $X_w$. Together with integrality of the entries, this is local primitivity. [Lean source · Lifting a residue left inverse and correcting it by an invertible product](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=47#L36)

### L49 Space.height_sum_le

A nonzero lattice vector in the direct sum has at least one nonzero component, and its Euclidean norm is at least that of the component. Thus the truncated first minimum satisfies $\lambda_1(S\oplus T)\ge\min(\lambda_1(S),\lambda_1(T))$. Taking positive reciprocals bounds the height of the sum by the maximum of the two heights. Both are at least $1$, so the maximum is at most their product. [First minimum of a lattice direct sum](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l13-inf_le_firstminimum_sum) · [Lean source · Comparing first minima to bound the height of the sum](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=50#L49)

### L52 modDatum_eq_sum

A function on the finite residue-matrix space satisfies $\Psi=\sum_r\Psi(r)1_r$. Lifting, finite Schrödinger substitution, and integration at infinity are all linear in $\Psi$. Hence

$$
\operatorname{modDatum}(\Psi,v)=\sum_r\Psi(r)\operatorname{modDatum}(1_r,v).
$$

[Lean source · Passing the singleton expansion through the construction of the residue data](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=54#L52)

### L59 pairTheta_modDatum_decay

Suppose the modulus has nonempty support and each nonzero point of $\Psi$ is a matrix with a left inverse modulo the modulus. For the prescribed decay exponent $M$, write $\rho=\operatorname{ht}_T(h)$ and $H=\operatorname{ht}_S(g)$ for the target and source heights. Moderate growth of the theta kernel gives an $A$ such that the norm of the evaluation functional at $(g,h)$ is at most a constant times $(\rho H)^A$ for all data. The finite vacuum lies in the finite part, and the lifted $\Psi$ is Schwartz–Bruhat on the support disjoint from its conjugate. [Moderate growth of the theta kernel](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l49-thetakernelisautomorphic "Starts at the first subsection for these definitions or lemmas") · [Lean source · Fixing the growth exponent and the conditions on finite data](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=64#L56)

When $H>2$, choose a nonzero rational isotropic vector $c$ in the source lattice whose norm at infinity is at most $2/H$. Choose a rational basis $d$ of the target lattice with each column norm bounded by a fixed constant times $\rho$. These are the short-vector product bounds for the decay lemma. The theta functional is invariant under rational Heisenberg translations, hence under the rational directions given by the two matrices.

To verify the finite nonvanishing condition, choose a $w$ in the support of the modulus. Every matrix where the lifted function is nonzero has an integral left inverse at $w$ by L39. In the coordinate product at $w$, the basis matrices and frames on either side stay invertible. A zero product would let the left inverse cancel the finite matrix and force the rational vector $c$ to vanish, a contradiction. The decay lemma therefore yields $B,N,C$ with

$$
|\theta_{a,b}(\operatorname{modDatum}(\Psi,v))(g,h)|\,\operatorname{ht}_S(g)^M
\le C\,M_N(v)\operatorname{ht}_T(h)^B
$$

whenever the required moment of order $N$ is finite. [Short isotropic vector at large height](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l41-spaceexists_short_isotropic) · [Decay from short vectors and finite nonvanishing](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean#l80-exists_norm_name_le) · [Lean source · Verifying the general decay criterion using a local integral left inverse](/?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean&view=source&end=67#L59)
