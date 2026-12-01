# Products of Weil data, Taylor coefficients, and block actions

### L22 Space.IsStd

A standard space has positive signs at every archimedean place and has the identity matrix as its adelic frame. [Lean source · The two standard-space conditions](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=24#L21)

### L26 Standardness of the standard unitary space

The standard unitary space has all positive signs and the identity frame by definition, so both conditions for standardness hold. [Lean source · Standardness from the definition](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source#L26)

### L28 The Hom space between standard spaces

The Hom signs of two standard spaces are products of positive signs, so all are positive. The Hom frame is the corresponding Kronecker product of the two identity frames and is again the identity. [Lean source · The signs and frame of Hom](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source#L28)

### L32 Space.jetSeries

For datum $f$ and complex scale $a$, define the formal Taylor series $T_a f$. The coefficient at a multi-index $\alpha$ is

$$
[z^\alpha]T_a f=\frac{a^{|\alpha|}}{\alpha!}\theta(v_\alpha\otimes f),
$$

Here $v_\alpha$ is the Fock vector of the monomial. The coefficients are linear in $f$, so the series is linear in $f$ as well. [Lean source · Scaled Taylor coefficients at each multi-index](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=34#L30)

### L36 Space.jet_jetSeries_eq_theta

First take the monomial $P=z^\alpha$. Its jet extracts the Taylor coefficient and multiplies it by $\alpha!$, giving $a^{|\alpha|}\theta(v_\alpha\otimes f)$. Substituting $az_i$ for each variable of $P$ also multiplies by $a^{|\alpha|}$. Thus the jet equals the theta functional applied after integration against the Fock vector of the scaled polynomial. For general $P$, use linearity of both sides in $P$ and sum the monomial identities. [Lean source · Computing the jet and scaling on monomials](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=39#L36)

### L43 boxes

At each archimedean place $\tau$, if there are $\kappa_\tau(h)$ columns of height $h$, they contain $h\kappa_\tau(h)$ boxes. Sum over $h<N$ and all places $\tau$ to get the total number of boxes at these heights. [Lean source · Counting by place and column height](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=43#L41)

### L47 schurJet

Construct the Schur matrix at the matrix of formal variables. Each entry is a polynomial and determines a jet. Applying these jets to a power series entry by entry gives a matrix, and the map from the series to the matrix is linear. [Lean source · Linear jets from the individual Schur matrix entries](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=48#L45)

### L57 G.blockEmb

Take the block diagonal sum of two unitary elements and place the blocks in the target space by a sign-compatible coordinate bijection. Block multiplication respects the two factors, and reindexing preserves multiplication and the standard form. This gives a homomorphism of the unitary groups. [Lean source · Composing block sum and sign-compatible reindexing](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=60#L55)

### L62 blockEmb_mem_Gamma_iff

In a standard space, membership in the rational subgroup means that the matrix comes from a rational unitary matrix. If both blocks are rational, their block embedding is rational. Conversely undo the reindexing on the rational matrix and take the diagonal blocks. Each is rational and preserves its standard form. Thus the block embedding is in the rational subgroup exactly when both factors are in their respective rational subgroups. [Entrywise criterion for the rational subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l51-spacemem_%CE%B3_iff_range) · [Lean source · Testing rationality by the block coordinates](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=64#L62)

### L66 G.isClosedEmbedding_blockEmb

The block diagonal direct sum is a closed embedding. Its image is given by vanishing of the two off-diagonal blocks, and taking the two diagonal blocks recovers the inputs continuously. Sign-compatible reindexing and its inverse are continuous, making reindexing a homeomorphism. The composition is still a closed embedding. [Closed embedding of the direct-sum group map](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l32-gisclosedembedding_sum) · [Lean source · Composing the closed block embedding with the coordinate homeomorphism](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=68#L66)

### L71 realSigns_comp_split

A real coordinate consists of an archimedean place and a vector index. Its sign depends only on the vector index. A sign-compatible reindexing of the original coordinate split therefore still gives the two factor sign functions at each place. [Lean source · Applying the sign identity to each index pair](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=73#L70)

### L77 Space.boxProd

Join the two coordinate blocks by a sign-compatible bijection. The adelic Heisenberg pairing and vacuum function factor over the disjoint blocks, so the data give an orthogonal sum with vacuum. Its tensor product construction gives the bounded bilinear product $f_1\boxtimes f_2$. [Bounded tensor product on an orthogonal sum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l73-heisenbergorthogonalsumtmul) · [Lean source · Heisenberg character and vacuum under the coordinate split](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=80#L75)

### L85 Space.rho_boxProd

Split the translation $x$ into its coordinate blocks. Equivariance for the Heisenberg action on the orthogonal sum identifies translation of the product with the product after the corresponding translations of its factors. [Factorization of the Heisenberg action on an orthogonal sum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l120-heisenbergorthogonalsumheisop_tmul) · [Lean source · Applying the translation formula to the joined coordinates](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=86#L85)

### L90 Space.boxProd_rho

Join the parameters $y_1,y_2$ to form $y$ using the coordinate bijection. The preceding formula splits the action of $\varrho(y)$ on the data product into the product of the two translated data. [Lean source · Joining the two block translations into one parameter](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=91#L88)

### L95 Space.boxProd_vacElem

The original vacuum function is the product of the two vacuum functions on the joined coordinates. The tensor product formula for the vacuum then gives $v_1\boxtimes v_2=v$. [Lean source · The product formula for the vacuum](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=96#L93)

### L98 Space.boxProd_integrated

Bounded bilinearity expresses the product of the integrated data as the double integral of the pointwise products. By L85 the two real Heisenberg translations on their respective coordinate blocks combine into the translation on the original space. The scalar in the product integral is the product of the Fock evaluations, which is the evaluation of the real Fock product. Thus the combined integral uses the real Fock product with the product of the original data. [Tensor product formula for integration on an orthogonal sum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l109-heisenbergrepintegrated_tmul) · [Lean source · Moving the bounded bilinear map through the product integral](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=102#L98)

### L109 weilMultiplier_fromBlocks

Let $g$ have blocks $g_1,g_2$ under a sign-compatible coordinate split. The archimedean multiplier is the conjugate determinant of the principal block on negative coordinates. That block is the direct sum of the two negative-coordinate blocks, giving the product of their multipliers. The finite multiplier factors by its direct-sum formula as well. Multiplying the finite and archimedean parts gives $\Delta(g)=\Delta(g_1)\Delta(g_2)$. [Lean source · Decomposing the finite multiplier and archimedean principal minors](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=113#L106)

### L117 Space.omega_boxProd

The block matrix acts on the joined vector by the actions of $g_1,g_2$ on their respective blocks. The preceding result gives multiplicativity of the Weil multiplier on the blocks. The Weil tensor product formula on an orthogonal sum yields

$$
\omega(g)(f_1\boxtimes f_2)
=\omega(g_1)f_1\boxtimes\omega(g_2)f_2.
$$

[Weil action on the tensor product for an orthogonal sum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l101-heisenbergorthogonalsumweilrep_tmul) · [Lean source · Checking the block action and multiplier in the tensor product formula](/?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean&view=source&end=120#L115)
