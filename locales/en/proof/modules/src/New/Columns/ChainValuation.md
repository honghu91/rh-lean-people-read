# Spanning by short integral columns and local bounds for the lift chain

## Class sums for determinant theta kernels

### L24 detKernel

Pair the standard positive definite Hermitian space of rank $n$ with itself, using the same automorphic character $\alpha$ on both sides. For a matrix function $\Psi$ modulo $\mathfrak m$, the determinant kernel at the finite point $h$ is
$\theta_{\alpha,\alpha}[\Psi,\prod_\tau\det(Z_\tau)^{c_\tau}](1,h)$. [Lean source · Finite datum, infinite polynomial, and the two finite arguments](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=25#L22)

### L29 detPeriod

The tame components $\psi_w$ induce a character $\chi$ modulo $\mathfrak m$. Take the determinant kernel with matrix function $\Psi(X)=\chi(\det X)$ and sum over classes at standard maximal compact level to obtain the determinant period. [Lean source · Assemble the matrix function and take its class sum](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=29#L27)

### L35 detKernel_embFin_mul

Suppose $\alpha$ has infinite weights $-c_\tau$. The infinite polynomial is $P(Z)=\prod_\tau\det(Z_\tau)^{c_\tau}$. Left multiplication of $g$ by a rational point $\gamma$ multiplies the general kernel by $\prod_\tau \Phi_\tau(\det\gamma)^{c_\tau}$ and replaces $Z_\tau$ by $\Phi_\tau(\gamma)^{-1}Z_\tau$. This substitution multiplies $P$ by the reciprocal of the first factor. The factors cancel and the determinant kernel is unchanged. [Lemma · Transformation of the kernel under rational points](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l118-modkernel_embfin_mul) · [Lean source · Cancel the determinant factors](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=39#L33)

### L44 detPeriod_eq_stdClassSum_sum

Assume the infinite weights of $\alpha$ are $-c_\tau$ and its tame part $\psi$ is trivial off the support of $\mathfrak m$. Let $\chi$ be the induced tame character modulo $\mathfrak m$, extended by zero on nonunits. The function $X\mapsto\chi(\det X)$ vanishes on noninvertible residue matrices and therefore has the expansion

$$
\chi(\det X)=\sum_{y\in\mathrm{GL}_n(\mathcal O_E/\mathfrak m)}
\chi(\det y)\mathbf1_{X=y}.
$$

Let $\widetilde y$ lift $y$ to the standard maximal compact subgroup. The right translation formula for the kernel turns the indicator of the identity matrix into $\mathbf1_{y^{-1}X=1}=\mathbf1_{X=y}$ and multiplies it by the determinant character at $\widetilde y$, namely $\chi(\det y)$. Thus each term of the expansion equals the identity-indicator kernel evaluated at $g\widetilde y$ in place of $g$. Sum over $y$ and then take the class sum. [Lemma · Right translation of the kernel](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l78-modkernel_mul_kf_right) · [Lean source · Expand the character using matrix indicators](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=49#L41)

### L55 detPeriod_insert

Assume $\alpha$ has infinite weights $-c_\tau$ and tame part trivial away from $\mathfrak m$. Let the support of $\mathfrak m'$ be obtained from that of $\mathfrak m$ by adjoining the new place $v$. The original tame character is trivial at $v$. Put $X=\alpha.\mathrm{frobValue}(n,v)^{-1}$. The new period is the old period times $\prod_{\ell=0}^{n-1}(1-q_v^\ell X)$.

The support of the modulus is disjoint from its conjugate, so the split-place Hecke formula applies at the new place $v$. The original datum at $v$ is the vacuum and $\alpha$ is unramified there. Apply the Hecke sum with parameter $X$. On a residue matrix $A$ the local formula gives multiplier $\operatorname{trivialHecke}(q_v,n-\operatorname{rk}A,1)$, since $X\cdot\mathrm{frobValue}=1$. In full rank the product is empty and equals $1$. Otherwise it contains $1-1$. It is therefore the indicator of invertible matrices, which is exactly the new datum at $v$. [Lemma · The local Hecke sum](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l61-sum_heckepolycoeff_smul_pairweil) · [Lean source · Identify the local coefficient with the invertibility indicator](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=74#L55)

Both kernels are left invariant by the rational group and right invariant by the level, so their class sums agree with class integrals. Integrate the Hecke sum term by term. Right invariance of the measure leaves the old period times the sum of the Hecke coefficients. The $q$-binomial identity for subspaces over the residue field evaluates that sum as $\prod_{\ell=0}^{n-1}(1-q_v^\ell X)$. [Lean source · Pass to class integrals and sum the Hecke coefficients](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=83#L75)

[Lean source](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=83#L55)

## Generating the column space by short integral forms

### L91 IsShort

A form $\phi$ is $B$-short if for every rational prime $p$ and every $p$-adic embedding, its value at each finite point $g$ lies in the corresponding Weyl lattice, with gauge at most $1$. It must also have Weyl squared norm at most $B$ at every $g$ after applying each complex automorphism $\sigma$ to get $\sigma(\phi(g))$. [Lean source · Finite-place integrality and complex squared norm](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=92#L89)

### L94 IsShort.sub_translate

Assume $\phi$ is integral at all finite places and its conjugate squared norms are bounded by $B$. Take $k$ in the maximal compact level. Right translation replaces $g$ by $gk$. Membership of $k$ in the integral level preserves the Weyl lattice condition, so the difference of the two forms is still integral. The inequality $\|x-y\|^2\le2\|x\|^2+2\|y\|^2$ bounds its squared norm by $4B$. [Lean source · Preserve the lattice condition and bound the squared norm of the difference](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=99#L89)

### L105 span_isShort_eq_top

Let $K$ be compact open with trivial double-coset stabilizers, let the index set $n$ be nonempty, and let the positive integer $N$ belong to the different. Put $R=6N(f\dim n)^2$. Assume $M\ge f\dim n+\mathrm{boxes}(\kappa,\dim n)$ and $B\ge R^{6M}$. We show that forms integral everywhere with complex squared norms at most $B$ span the level space.

**Generators supported on a single double coset.** The evaluation isomorphism for a level with trivial stabilizers decomposes the form space over double cosets. In the lattice corresponding to representative $g$, choose a short basis matrix $Y_g$. Its columns belong to the lattice and its entries at every complex embedding have absolute value at most $R$. Write $\Phi_\tau^\vee(z)=\Phi_\tau(\bar z)$ and let $e_\tau$ denote the determinant weight. At the representative use the linear transformation

$$
A_g=\left(\prod_\tau\det\Phi_\tau^\vee(Y_{g^{e_\tau}})\right)
\mathrm{WeylRep}_\kappa\bigl((\Phi_\tau^\vee(Y_g))_\tau\bigr).
$$

The basis matrices are invertible, so $A_g$ is invertible. Apply $A_g$ to Weyl evaluation vectors at arrays of roots of unity and extend by forms supported on the single double coset. The evaluation vectors span the weight space because a coefficient polynomial that vanishes on the Cartesian product of the sets of roots of unity is zero. These forms therefore span the double-coset component. Taking all double cosets spans the full level space. [Lean source · Short bases and Weyl evaluations generate the double-coset component](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=120#L101) · [Lemma · A short basis in the lattice](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l101-spaceexists_short_basis_stdspace)

**Finite places.** Roots of unity have absolute value $1$ at every finite place, so Weyl evaluations with integer coefficients are integral. The columns of $Y_g$ lie in the lattice for $g$, hence the entries of $g^{-1}Y_g$ are integral at finite places. The determinant part uses the determinant of $g^{-e_\tau}Y_{g^{e_\tau}}$, which is integral as well. The Weyl representation of integral matrices preserves the integrality of the evaluations. Each local factor has norm at most $1$, giving integrality at every embedding. [Lean source · Use the lattice condition and integral evaluations](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=130#L121)

**Complex embeddings.** Under any complex automorphism the entries of each short basis matrix are still bounded by $R$. Put $n_0=\dim n\le R$. The operator norm is at most $n_0R\le R^2$, so the determinant's squared absolute value is at most $R^{4n_0}$. The product over infinite places is at most $R^{6fn_0}$. Express the evaluation at roots of unity by applying the corresponding Schur action to the evaluation of the permutation array, which has Weyl squared norm $1$. After applying the short basis, each resulting array entry is bounded by $n_0R\le R^2$. The sum of their squared absolute values is at most $n_0^2 R^4\le R^6$. Apply the degree bound for the Schur Weyl norm to get squared norm at most $R^{6\,\mathrm{boxes}(\kappa,n_0)}$ for the weight-representation factor. The two factors give at most $R^{6M}\le B$, and the single-class extension preserves the bound. [Lemma · Norm of the evaluation on a permutation array](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l62-polyrepweylnormsq_weyleval_permarray) · [Lemma · Schur norm bound for the weight representation](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l46-weylnormsq_schur_le) · [Lean source · Use the degree to bound the norm factors](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=147#L131)

[Lean source](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=147#L105)

## The space of ramified columns

### L151 algFormCentralRep

A norm-one finite adelic element $z$ acts on algebraic forms by right translation by $zI$. Scalar matrices commute with every element of the level $J$, so translation preserves the subspace transforming under the level character $\chi$. Restrict the representation to that subspace to obtain the central action. [Lean source · Restrict scalar translations to the level space using commutativity](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=153#L149)

### L157 Data.not_isChosen_of_N_mem

If $w$ is above the level prime $N$, the congruence for $N$ gives residue fields of size $N$ at $w$ and $\bar w$. The chosen places have residue field sizes $g_0$ or $g_1$. The scales give $g_i\ne N$, so both $w$ and $\bar w$ are unchosen. [Lean source · The congruence and the residue field sizes exclude chosen places](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=159#L157)

### L161 Data.mem_columnLevel

The column level is the intersection of the chosen level with the subgroup whose last row reduces to that of the identity modulo $\pi$. For $k$ in the chosen level this requires every coefficient of the last row of $k-I$ to belong to the integral ideal generated by $\pi$. Since that ideal has order one at each $w\mid\pi$, the condition is equivalent to every such coefficient having normalized local absolute value at most $e^{-1}$ at those places. [Definition of the column level](/proof/notes?file=src%2FNew%2FColumns%2FColumnDefs.lean#l42-datacolumnlevel) · [Lean source · Express ideal membership as local bounds](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=164#L161)

### L166 Data.mem_chosenLevel_of_supportedOn

If the support $S$ consists of places above $N$, both $S$ and its conjugate avoid the chosen places. An element of the maximal compact level supported on $S$ is the identity at the required chosen places, so it belongs to the corresponding principal congruence subgroup. That subgroup is contained in the chosen level. [Lean source · Use the support to place the element in the chosen level](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=168#L166)

### L173 Data.exists_centralGen

Take $w\mid\pi$. Its residue field has $N$ elements and $w$ and $\bar w$ are distinct. Lift a generator of the residue field's multiplicative group to a local unit $u_w$, and make a finite idèle $u$ by setting the other components to $1$. Put $\nu=u/\bar u$. Then $\nu\bar\nu=1$, each component is a unit, and only $w,\bar w$ can have nontrivial components. Since the $w$-component of $\bar u$ is $1$, the residue of $\nu$ at $w$ has order $N-1$. If $|\nu_w^i-1|_w<1$, the $i$th power of this residue is $1$, so $N-1\mid i$. [Lean source · Lift a residue field generator and divide by the conjugate](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=181#L170)

### L185 Data.centralGen

At each $w\mid\pi$ fix an integral norm-one element $\nu_w$ given by the preceding result. Its support is contained in $w,\bar w$, and its residue at $w$ generates the residue field's multiplicative group. [Lean source · Choose a central element from the existence lemma](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=185#L183)

### L187 Data.scalarFin_centralGen_mem

Every component of $\nu$ is a local unit, so the scalar matrix is in the maximal compact level. It is supported on $w$ and its conjugate $\bar w$, paired by the unitary condition. Thus it belongs to the local maximal compact subgroup at $w$. [Lean source · Local maximal compact membership from units and support](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=189#L183)

### L193 Data.centralRep

Use the central action on the stage-zero column space. A norm-one finite adelic element $z$ sends $\phi(g)$ to $\phi(gzI)$ by translation. [Lean source · Apply the central representation to columns](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=193#L191)

### L197 Data.ramifyingOp

Let $z_w$ denote translation by the central scalar $\nu_w I$. For a set of places $S\subset\mathcal P_N$, the ramifying operator is $T_S=\prod_{w\in S}(1-z_w)$. The factors commute, so the product is independent of order. [Lean source · Act on the column space by the group algebra product](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=198#L195)

### L202 Data.ramifiedColumns

The ramified column space is the image $\mathcal C_{\rm ram}=\operatorname{im}T_{\mathcal P_N}$ of the operator for the full set of places. We may place any factor $1-z_w$ on the outside of the product, expressing each form in the image as a difference under the corresponding translation. [Lean source · Definition of ramified columns as an image](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=202#L200) · [Writing the form as a difference at one place](#l207-dataexists_eq_sub_centralgen)

### L207 Data.exists_eq_sub_centralGen

The scalar translations $z_v$ commute. Place $1-z_w$ on the outside of $\prod_{v\mid\pi}(1-z_v)$. For a form $\phi$ in its image write $\phi=(\prod_v(1-z_v))f$. Set $\psi=(\prod_{v\ne w}(1-z_v))f$. Then $\phi=\psi-z_w\psi$. [Lean source · Separate one factor from the product](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=209#L195)

### L211 Data.sum_height_mul_kappa_le

The column rank at stage zero is $k$, so the indices in the sum satisfy $0\le h<k$. Only $h=1$ can give nonzero $\kappa_\tau(h)$ in this range, with value $A$ at top places and zero elsewhere. The separate branch $h=k$ lies outside the summation range. Hence the weighted sum is at most $1\cdot A$. [Definition of the weight function](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l77-data%CE%BA) · [Lean source · Reduce the sum to the one possible nonzero term](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=212#L211)

### L214 Data.finrank_ker_one_sub_centralGen_le

Let $K_0$ be the column level and let $K$ be generated by $K_0$ and the cyclic group of scalar translations. The translation is supported above $N$, so this group lies in the chosen level. The translation is central, making $K_0$ normal in $K$ and generating the quotient. Because $K$ contains the open group $K_0$, it is closed in the chosen level and is compact, so the quotient is finite. If its order is $j$, the $j$th power of the translation belongs to $K_0$. The condition on the last row modulo $\pi$ makes the $j$th power of its scalar residue at $w$ equal to $1$. Thus $N-1\mid j$. [Lean source · Enlarge the level and bound the relative index](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=229#L214)

A form in $\ker(1-z_w)$ is fixed by $K_0$ and by the translation, so it is fixed by $K$. Each fiber from double cosets for $K_0$ to double cosets for $K$ is parametrized by $K/K_0$, since the larger-level double-coset stabilizers are trivial. Each fiber therefore has $j$ elements. At both levels the stabilizers are trivial, so each double coset contributes the dimension of the same weight representation. Multiplying the dimension at the larger level by $j$ gives the dimension at the smaller one. Hence $\dim\ker(1-z_w)\le\dim\mathcal C/j\le\dim\mathcal C/(N-1)$. [Lean source · Include the fixed space and compare dimensions using the class sum](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=232#L223)

[Lean source](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=232#L214)

### L236 Data.ramifyingOp_finrank_comap_and_short

Let $T_S=\prod_{w\in S}(1-z_w)$. For a linear map $f$ and a subspace $P$, the restriction from $f^{-1}(P)$ to $P\cap\mathrm{im}f$ is surjective with kernel $\ker f$. Thus $\dim f^{-1}(P)\le\dim P+\dim\ker f$. Apply this to $f=1-z_w$ in succession and use the kernel bound above to get

$$
\dim T_S^{-1}(P)\le\dim P+|S|\dim\mathcal C/(N-1).
$$

Each factor $1-z_w$ preserves integrality and multiplies the squared norm bound by at most $4$ by the difference estimate. After all factors, a $B$-short form becomes $4^{|S|}B$-short under $T_S$. The empty set gives the identity for both estimates. [Lean source · Induct on the finite set of places](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=246#L234)

### L251 Data.span_short_ramifiedColumns

Take cutoff $B=e^{\mathcal B}/4^f$ for the entire column space. The column level has trivial stabilizers and the cyclotomic conductor $N_1d$ lies in the different. Put $M=f(k+a)$. The lemma `sum_height_mul_kappa_le` bounds the number of boxes by $fa$, giving $fk+\mathrm{boxes}(\kappa,k)\le M$. The scale bounds give $R=6(N_1d)(fk)^2\le x^{50}$ and $M\le2fa$. Thus $\log(4^fR^{6M})\le f\log4+600fa\log x\le\mathcal B$. Hence $B$ meets the threshold in the short integral spanning lemma, and $B$-short columns span $\mathcal C$. Apply the surjection $T_{\{w\mid\pi\}}:\mathcal C\to\mathcal C_{\rm ram}$ to these generators. The images span the ramified column space, and there are $f$ places, so the images are $4^f B=e^{\mathcal B}$-short. [Proof that the cyclotomic conductor belongs to the different](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l330-parameterscycloconductor_mem_different) · [Lean source · Verify the short-column threshold and take the ramified image](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=257#L248)

## Twisted data and the lift chain

### L264 Data.pairTranslates

For a family $(v_j)_j$ of finite local components, the $i$th pairing starts from $v_{2i}\otimes v_{2i+1}$. Sum over the translation parameters modulo $N$ at $w\mid\pi$. Each term translates the final column in the first factor by $-y/N$ and the final row in the second factor by $-\overline{y/N}$. [Lean source · Feed adjacent stages into the paired translation sum](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=265#L262)

### L269 Data.admissibleTranslations

For a translation tuple $x$ to be admissible away from modulus $q$, the entries of $\pi_Gx_j$ must be integral at every place $w$ not above $q$, at every stage $j$. Thus $x_j$ is integral at such places where $\pi_G$ is a unit. [Lean source · Impose integrality on every component](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=269#L267)

### L275 Data.IsGoodDatum

Let $Q$ be the additional set of places of a twist $\vartheta$, and let $q_\vartheta$ be the level norm. A good coefficient family $\Psi$ has finite support, translations admissible away from $Nq_\vartheta$, and coefficients integral away from $q_\vartheta$. If $Q$ is empty, the sum of the absolute values of the coefficients after any complex automorphism is at most $e^{x^{60}}$. The weighted tensor of data is jointly invariant under the stages' levels, allowing a class-sum expansion. The full combined lift also equals the chain obtained by projecting at $w\mid\pi$, pairing the translations at adjacent stages, and summing with coefficients $\Psi$. This equality is used in the estimate at $N$. [Lean source · Admissible coefficients, joint invariance, and the paired-chain identity](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=279#L271)

### L281 Data.notMem_piPlaces_of_ne

Suppose $w$ lies above $p$ and $p\ne N$. The prime ideal $w$ contracts to $(p)$ in $\mathbb Z$, so $N\notin w$. Conjugation fixes rational numbers, hence $\bar w$ also lies away from $N$ and cannot belong to the prime divisors of $\pi$. [Lean source · Contract to the rational prime and use conjugation](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=283#L281)

### L288 Data.mem_integralAfter

Let $x$ be admissible away from $q$. By definition, $\pi_G x_j$ has integral coordinates at each $w\nmid q$. When $\delta=\pi_G$, this directly gives integrality of $\delta x_j$. If $\bar w$ is not chosen, then $\pi_G$ is a unit at $w$, so $x_j$ itself is integral at $w$. Multiplying by the algebraic integer $\delta$ preserves integrality. Apply these alternatives at each $w$ of the specified set $S$ to get the `integralAfter` condition. [Definition of an admissible translation](#l269-dataadmissibletranslations) · [Lean source · Use a local unit to remove the scale factor](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=292#L285)

### L294 Data.projOn_translateDatum

The datum `translateDatum` is a finite translation of the integral vacuum. If the translation is integral on $S$ and on its conjugate places, it preserves the vacuum components there. The projection onto the vacuum factors at $S$ therefore fixes the datum. [Lean source · Integral translations preserve the vacuum projection](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=297#L294)

### L302 Data.exists_chain_eq_sum

Suppose the tensor product of the local data with its coefficients is jointly invariant at the given levels. The class-sum expansion writes the $m$ lifts as a sum over tuples of double-coset representatives for the stages. Each tuple gives a linear map $\beta_i$ on the tensor of data. The stabilizers are trivial, so each class has weight $1$ and the number of tuples is the product of the class counts.

Fix a tuple and a datum $x$ in the support. The initial size is bounded by $B$, and by hypothesis the local kernel at stage $j$ multiplies size by at most $r_j\ge0$. Induction on $j$ bounds the final size for the tuple by $B\prod_{j<m}r_j$. Apply each $\beta_i$ to the pure tensors, multiply by $\Psi(x)$, and sum to recover the original combined chain. [Lean source · Expand into an unweighted class sum and pass the bounds through the chain](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=312#L299)

### L314 Data.IsGoodDatum.translateDatum_mem_standardData

Each $x$ in the support of the good datum is admissible away from $N\,\mathrm{levelNorm}(\vartheta)$. If $p\ne N$ and is coprime to the twist level norm, every place $w$ above $p$ avoids that modulus. For $\delta=\pi_G$ the integrality lemma applies directly. If $p\nmid g_{\rm Prod}$, the conjugate of any $w$ above $p$ is not chosen, so the same lemma gives integrality of $\delta x_j$ at those places. The module `standardData` is spanned by vacuum translates with this integrality property, so it contains the vacuum translated by $x_j$. [Lean source · Rule out the denominators above $p$ and apply the span definition](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=319#L314) · [Definition of the span for standard data](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean#l59-parametersstandarddata)

### L324 Data.IsGoodDatum.gaugeLe_chain

Modify the datum at each stage by $t_j$. Since $t_j$ commutes with the two adjacent level actions, joint invariance is preserved. Expand by the unweighted class-sum lemma and use the Weyl gauge at shift $d_j$ as the size at stage $j$. The initial gauge is at most $1$ at shift $d_0$, and the $j$th step multiplies the gauge from $d_j$ to $d_{j+1}$ by at most $p^{r_j}$. Each tuple and each datum therefore gives final gauge at most $p^{\sum_{j<m}r_j}$ at shift $d_m$. Since $p$ is coprime to the twist level norm, $\Psi(x)$ is integral there and cannot increase the gauge. The nonarchimedean triangle inequality preserves the bound across both finite sums. [Lean source · Preserve invariance and apply the gauge factor at each step](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=335#L321)

### L337 Data.norm_star_piG_le_one

The element $\pi_G$ is an algebraic integer, and its conjugate is integral as well. Every $p$-adic embedding sends an algebraic integer to an integral element of $p$-adic norm at most $1$. Thus $|\iota_p(\bar\pi_G)|_p\le1$. [Lean source · Apply the norm bound for integral elements through the conjugate embedding](/?file=src%2FNew%2FColumns%2FChainValuation.lean&view=source&end=338#L337)
