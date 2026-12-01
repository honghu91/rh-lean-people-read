# The lattice chart for the column level

Write $p=\mathrm{piBar}$ and $o=k_0$, where $o$ marks a coordinate of $X_0$. The lattice basis replaces the original standard vector at that coordinate by $e_o/\bar p+z/(p\bar p)$. This change of basis determines when a standard unitary matrix preserves the full lattice and how it reduces at the auxiliary places. [Special column of the lattice basis](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l29-middlebasechange "Starts at the first subsection for these definitions or lemmas")

## Continuity and norms in the Bessel integral

### L14 continuous_besselFn

For fixed coordinate $i$, the global Bessel function is the finite product of the continuous local functions $W_v(y_v)_{i_v}$ at the infinite places. The coordinate projections are continuous, hence so is the product. [Lean source · Express the global coordinate as a finite product](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source#L14)

### L16 continuous_besselKernel

Every kernel coordinate is a coordinate of $W(y)$ times the conjugate of a coordinate of $W(\gamma_\infty^{-1}y)$. Translation and conjugation are continuous, so every coordinate is continuous. The index set is finite, giving continuity of the Euclidean-vector-valued kernel. [Lean source · Derive kernel continuity from the two factors](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=17#L16)

### L19 enorm_besselKernel

The norm of the tensor product of two finite Euclidean vectors is the product of their norms. Indeed, the squared norm $\sum_{i,j}|a_i|^2|b_j|^2$ factors into the product of their squared norms. The global Bessel vector is itself a tensor over the infinite places, so

$$
\|K_\gamma(y)\|
=\prod_v\|W_v(y_v)\|\prod_v\|W_v((\gamma_\infty^{-1}y)_v)\|.
$$

Conjugation preserves the norm, so the same formula applies to the second factor of the kernel. [Lean source · Factor the finite sums of squared coordinates](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=22#L19)

### L24 enorm_amplitude_le

The norm of the amplitude integral is bounded by the integral of the norm of its integrand. Extract the scalar cutoff weight. Its real-valued version is bounded by the original nonnegative extended real weight, so the norm integral is at most $\mathrm{amplitudeAbs}$. [Lean source · Bound the norm integral by the extended-real weight](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=25#L24)

## Integrality and reduction in the lattice basis

### L34 isIntMatrix_middleBaseChange_mul

Let $C$ express the original $X_0$ coordinates in the intermediate lattice basis. For a matrix $L$, the ordinary rows of $CL$ equal those of $L$, the marked row is $\bar p L_o$, and the added $z$ row is $-p^{-1}L_o$. Thus $CL$ is integral if the marked row of $L$ divided by $p$ is integral and the remaining rows are integral. Conversely, integrality of $CL$ gives integrality of the ordinary rows and of $p^{-1}L_o$. Since $p$ is integral, $L_o$ is integral and divisible by $p$. This gives the criterion. [Lean source · Read the ordinary and the two special rows after the basis change](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=38#L34)

### L40 forall_inclHFin_sub_one_iff

In the original basis the embedded difference has only the block $k-I$ on $X_0$. In the lattice basis, first divide the marked column by $\bar p$. The special lattice vector projects to $e_o/\bar p$ on $X_0$, and the difference kills its $z$ component. Then apply $C$ to express the result in the intermediate lattice basis. Every other matrix entry is zero. Any entrywise predicate with $P(0)$ can therefore be checked on this remaining matrix. [Lean source · Express $\mathrm{inclHFin}(k)-I$ in the lattice basis](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=43#L40)

### L49 isIntMatrix_scaleAt_sub_one

Assume row $o$ of the integral unitary matrix $k$ agrees with that of the identity modulo $(p)$. This condition defines a subgroup, so it holds for $k^{-1}$ as well. Since $k^{-1}=k^*$, column $o$ of $k-I$ is divisible by $\bar p$. At each finite place at least one of $p,\bar p$ is a unit. Divide the marked row by $p$ and the marked column by $\bar p$. Other entries stay integral. Entries in the marked row or column are controlled by the corresponding divisibility, and their intersection needs only the divisibility by the factor that can fail to be a unit. Thus the entire adjusted matrix is integral. [Lean source · Use inversion and check both scalings at each place](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=55#L46)

### L57 inclHFin_mem_latStabilizer

If the embedding preserves the full lattice, its difference from the identity is integral in the lattice basis. The entrywise formula gives integrality of $C(k-I)D_{\bar p}^{-1}$, where $D_{\bar p}$ replaces the identity entry at the marked coordinate by $\bar p$. Multiplying by the integral matrix $D_{\bar p}$ on the right gives integral $C(k-I)$. The criterion for $C$ shows that $k-I$ is integral and its marked row is divisible by $p$. For the standard unitary matrix $k$, integrality of $k$ implies integrality of $k^{-1}=k^*$. Thus $k$ belongs to the row congruence subgroup. [Lean source · Deduce standard-lattice integrality and the row congruence](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=64#L57)

Conversely, suppose the integral standard matrix satisfies the row congruence. Since at least one of $p,\bar p$ is a unit at each place, the preceding result gives integrality of $(k-I)D_{\bar p}^{-1}$ after dividing its marked row by $p$, with the remaining rows integral already. Thus multiplication by $C$ on the left gives an integral matrix. The embedded difference is therefore integral. The full lattice has a unimodular Gram matrix and the embedded matrix is unitary, so its inverse is integral as well. Hence the embedding preserves the full lattice. [Lean source · Use the row congruence to get integrality of the matrix and its inverse](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=65#L60)

[Lean source](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=65#L57)

### L67 reduction_inclHFin_eq_one_iff

The auxiliary place $w$ does not lie above $N$, so $p,\bar p$ are units. The column scaling on the right is invertible over the residue field, and the $X_0$ row block of $C$ is an invertible diagonal matrix there. Thus $C(k-I)D_{\bar p}^{-1}$ reduces to zero exactly when $k-I$ does. By the definitions of reduction in the two lattices, the two tests for reduction to the identity are equivalent. [Lean source · Cancel the unit scalings at an auxiliary place](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=72#L67)

### L74 classSum_eq_sum

Each column class has trivial stabilizer, so its reciprocal stabilizer weight is $1$. Sum over the finite class set to obtain the ordinary finite sum of values at the class representatives. [Lean source · Trivial stabilizers remove the weights](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=75#L74)

### L77 card_resField_eq_levelPrime

The residue field has cardinality $q_w$. The condition on the chosen places gives $q_w=\mathrm{levelPrime}(i)$ at each $w$ in group $i$. Combining the two identities gives the result. [Lean source · Read the residue cardinality from the chosen place condition](/?file=src%2FNew%2FFilling%2FLatticeChart.lean&view=source&end=78#L77)
