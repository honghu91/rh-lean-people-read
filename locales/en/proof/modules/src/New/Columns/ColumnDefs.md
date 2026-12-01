# Column levels, final branching, and restriction

The column space consists of algebraic forms on the positive-definite space $X_0$ of the specified weight and finite level. The stage $X_j$ has rank $n_j=k+j(t+1)$. At the final stage the weight on $X_m$ is restricted to the space $Y_m$ of one smaller dimension. This uses a group embedding, a weight branching map, and a nonzero scalar. [Column space and stage forms (`Data.card_X`)](#l64-datacard_x) · [Column space and stage forms (`Data.classAut_columnLevel_eq_bot`)](#l66-dataclassaut_columnlevel_eq_bot) · [Column space and stage forms (`Data.Column`)](#l71-datacolumn) · [Column space and stage forms (`Data.Stage`)](#l74-datastage) · [Column space and stage forms (`Data.branchExp`)](#l78-databranchexp)

The integral matrix for the final branching is constructed using the permutation kernel. Its Gram-norm bound uses the total number of boxes in the taller columns of the target diagram. [Construction and norm bound](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [Tall columns bound the denominator](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l168-polyrepexists_smul_weylkernel_mul_eq_topoly)

## Level prime and the column levels

### L22 Data.π_ne_zero

The chosen integer of the number field satisfies $\pi\bar\pi=N$. The rational prime $N$ is nonzero, so $\pi\ne0$. [Construction of $\pi$ and its product with its conjugate](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l182-dataπ_mul_star) · [Lean source · Nonvanishing from the product with the conjugate](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source#L22)

### L25 Data.piPlaces

Let $\mathcal P_N$ be the finite set of prime ideal factors of the nonzero principal ideal $(\pi)$. The relation $\pi\bar\pi=N\ne0$ makes the ideal nonzero. [Lean source · Finite prime factors of the principal ideal](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=26#L24)

### L28 Data.mem_piPlaces

By definition, $\mathcal P_N$ is the finite set of prime ideal factors of $(\pi)$. A finite place $w$ is in this set exactly when $(\pi)\subseteq w$, or equivalently $\pi\in w$. [Lean source · Factoring the principal ideal and testing membership](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=28#L24)

### L30 Data.isSplitLevel_piPlaces

If $w\in\mathcal P_N$, then $\pi\in w$, so $N=\pi\bar\pi\in w$. The congruence $N\equiv1\bmod N_1d$ gives residue-field size $N$ at $w$ and additive valuation $1$ for $N$ at $w$. If both $\pi,\bar\pi$ belonged to $w$, their product would have valuation at least $2$, a contradiction. Thus $w,\bar w$ cannot both belong to $\mathcal P_N$. Conversely, if $N\in w$, primality gives that $\pi$ or $\bar\pi$ belongs to $w$, equivalently $w\in\mathcal P_N$ or $\bar w\in\mathcal P_N$. This verifies the four split-level conditions. [Local valuation of the level prime](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l26-datav_n_eq_exp_neg_one) · [Residue-field size under the conductor congruence](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l158-parametersq_eq_of_modeq_one) · [Four conditions of a split level](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l25-issplitlevel) · [Lean source · Verifying the conditions from $\pi\bar\pi=N$](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=32#L30)

### L35 Data.card_piPlaces

The prime $N$ and integer $\pi$ satisfy $N\equiv1\bmod N_1d$ and $\pi\bar\pi=N\cdot1$. The place bijection identifies the infinite places with the finite places containing both $N,\pi$. Every place containing $\pi$ automatically contains $N$, so the latter set is $\mathcal P_N$. Hence $|\mathcal P_N|=f$. [Place bijection from complete splitting and conjugate pairs](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l178-parametersnonempty_infiniteplace_equiv_finplace) · [Lean source · Apply the bijection to $\pi$ and $N$](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=38#L34)

### L42 Data.columnLevel

The stage-$j$ column level is the intersection of the chosen level on $X_j$ with the congruence subgroup imposing that the last row modulo $\pi$ is $(0,\ldots,0,1)$. The chosen level imposes congruence modulo $\bar\pi_G$. [Lean source · Intersecting the chosen level with a last-row congruence](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=43#L40)

### L45 Data.principalLevel_le_columnLevel

The column level includes a principal congruence condition at the selected places of $\bar\pi_G$ and requires the last row modulo $\pi$ to agree with the last row of the identity. If the full matrix is congruent to the identity modulo $\bar\pi_G\pi$, reduce to $\bar\pi_G$ and $\pi$ to get both conditions. Thus the principal subgroup of modulus $\bar\pi_G\pi$ lies in the column level. [Lean source · Reducing the congruences to both factors](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=47#L40)

### L49 Data.isLevel_columnLevel

The column level contains the open principal subgroup of nonzero modulus $\bar\pi_G\pi$, so is open as a union of cosets of that subgroup. It lies in the stabilizer of the standard lattice because the chosen level does. These are the required properties of a level. [Lean source · A level from the principal subgroup's openness](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=50#L49)

### L64 Data.card_X

The index set of $X_j$ consists of $n_j-1$ initial indices and one final index. Since $n_j\ge k>0$, its cardinality is $|X_j|=(n_j-1)+1=n_j$. [Lean source · Cardinality of the initial indices and the final singleton](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source#L64)

### L66 Data.classAut_columnLevel_eq_bot

The column level at stage zero lies in the chosen integral level, and its rank is $n_0=k\le n_m$. In this rank range the rational stabilizer of any finite adelic point at the chosen level is trivial. The stabilizer at the smaller column level is a subgroup of it and is therefore trivial. [Trivial stabilizers for the chosen level](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l67-dataclassaut_eq_bot_of_le_chosenlevel) · [Lean source · Passing from the larger level to the column level](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=67#L66)

### L71 Data.Column

The column space $\mathcal C$ consists of algebraic forms on $X_0$ of weight $(\kappa,0)$ fixed by the right action of the stage-zero column level. [Lean source · Fixed subspace at the specified weight](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=71#L69)

### L74 Data.Stage

The stage-$j$ space consists of smooth algebraic forms on $X_j$ of weight $(\kappa,e_j)$, where $e_j(\tau)=\operatorname{lastEntry}(j,\tau)$ is the determinant exponent. [Lean source · Algebraic forms at each stage](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=74#L73) · [Determinant exponent](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l85-datalastentry)

## Restriction at the final stage and branching of weights

### L54 Data.lastIndexEquiv

The index set of $Y_m$ has cardinality $r+mt$. The identity $k+m=r+1$ gives $n_m-1=k-1+m(t+1)=r+mt$. Equal cardinalities give a bijection from the indices of $Y_m$ to those of $X_m$ other than the last. [Lean source · A bijection from equal finite cardinalities](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=54#L52)

### L58 Data.branching

Let $c(h)$ count the columns retaining their height and let $\gamma_\tau(h)=\kappa_\tau(h)-c(h)$ count those lowered by one. To apply the branching-matrix lemma, verify $c(h)\le\kappa_\tau(h)$. At $h=k$ we have $\kappa_\tau(k)=w_1(\tau)-\lfloor(k+t+1)/2\rfloor$. The bounds $w_1\ge3h_2$ and $k+t+1\le h_2$ make this at least $c(k)=h_2-(t+1)/2$. For $h>k$ with $h\equiv k\bmod(t+1)$, the formula is $\kappa_\tau(h)=2h_2-(t+1)=2c(h)$, since $t+1$ is even. At other heights $c(h)=0$. Thus $\kappa=\gamma+c$. [Columns at each height and the retention rule](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l77-data%CE%BA "Starts at the first subsection for these definitions or lemmas") · [Comparison of rank and weight gap](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l210-datak_add_t_add_one_le_h₂)

Adding lowered columns arriving at height and columns retained there gives target weight $c(h)+\gamma_\tau(h+1)$. For $h<k$ we have $c(h)=0$. The target rank is $n_m-1$, and $n_m-1-k=m(t+1)-1$ is indivisible by $t+1$. Hence $c(n_m-1)=0$ and the determinant exponent takes no additional contribution in branching. The numerical hypotheses of the branching-matrix lemma now hold, so choose its integral matrix $\mathrm{br}$. [Integral branching matrix and its intertwining relation](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l230-exists_branching_matrix) · [Lean source · Retained columns, lowered columns, and the determinant exponent](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=62#L56)

### L78 Data.branchExp

Each column lowered by one contributes one power to the last scalar block. Adding the count of these columns to the original determinant exponent gives the exponent at place $\tau$
$\operatorname{branchExp}(\tau)=e_m(\tau)+\sum_{1\le h<n_m}(\kappa_\tau(h)-c(h))$. [Lean source · First-row length of the lowered weight and the determinant exponent](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=79#L76)

### L83 Data.le_branchExp

The branching exponent is $\sum_{1\le h<n_m}\gamma_\tau(h)+e_m(\tau)$, where $e_m(\tau)=\lfloor n_{m-1}/2\rfloor-w_m(\tau)$. Since $k>1$, no height-one columns are retained, so $\gamma_\tau(1)=\kappa_\tau(1)$. All other $\gamma_\tau(h)$ are nonnegative. The bound $w_m(\tau)\le2b$ then gives a branching exponent at least $\kappa_\tau(1)-2b$. [The upper bound $2b$ for the weight integers](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l40-dataw_le_two_mul_b) · [Lean source · Bounding the height-one and determinant contributions](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=84#L76)

### L88 Data.borderU

Use $\mathrm{lastIndexEquiv}$ to identify the indices of $Y_m$ with the initial indices of $X_m$. The embedding of the finite adelic unitary groups sends $g$ to $\operatorname{diag}(g,1)$. The identity on the last coordinate preserves the Hermitian direct sum. [Lean source · Block diagonal group homomorphism](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=88#L86)

[Lean source](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=90#L88)

### L93 Data.restrictToY

Use the chosen index bijection to embed a point $g$ of $Y_m$ as the block diagonal point $\operatorname{diag}(g,1)$ of $X_m$. Restrict the form $\phi$ on $X_m$ to these points, apply the branching matrix $\mathrm{br}$, and multiply by the fixed scalar

$$
s_\pi=\prod_\tau\Phi_\tau(\bar\pi)^{-\operatorname{branchExp}(\tau)}.
$$

This gives a linear map. The original open right stabilizer pulls back under the continuous block embedding to an open subgroup that fixes the restricted form. For rational points acting on the left, the intertwining formula for the branching matrix takes the $X_m$ weight to the $Y_m$ weight. The last block is the scalar $1$, whose branching-exponent factor is $1$. Thus the resulting form is an algebraic form on $Y_m$ with the required weight. [Lean source · Block embedding, scaling, smoothness, and the weight relation](/?file=src%2FNew%2FColumns%2FColumnDefs.lean&view=source&end=101#L86)
