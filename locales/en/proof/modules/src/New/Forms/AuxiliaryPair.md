# Auxiliary theta pairs, joint harmonics, and descent

## Test data at the finite places

### L15 LevelPlaces.TwistGL

For the twist places $Q$, let $\mathrm{TwistGL}$ be the product of the finite groups $\mathrm{GL}_n(k_w)$ at those places. The indices here are the $Q$ side of the level data. [Lean source · Finite groups at the twist places](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=16#L13)

### L20 Finiteness of the product over the twist places

The index set $Q$ is finite, and each factor is a finite-rank matrix group over a finite field. The product is finite, so finite sums over the entire group are defined. [Lean source · Finiteness instance](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=20#L20)

### L24 LevelPlaces.twistLift

For $A=(A_w)_{w\in Q}$ prescribe the reduction $A_w^{-1}$ at $Q$ and the identity at the chosen level $M$. Lift the family to a maximal compact element $k_A$ with these reductions. [Lean source · Lifting the inverses in the residual groups](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=25#L22)

### L29 AuxPair.levelIndicator

Reduce $y$ at $M$ and $Q$. The indicator takes value $1$ if every reduction at $M$ is the specified inclusion matrix, and every reduction at $Q$ is the identity after taking the rows indexed by the inclusion. It takes value zero if either condition fails. [Lean source · The two residual matrix conditions](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=32#L27)

### L39 AuxPair.upsilon_eq_sum

The finite datum $\Upsilon$ selects the inclusion matrix at $M$ and weights the included row block by its determinant character at $Q$. Apply the source action of $k_A$ to the indicator datum. The finite Weil formula multiplies the matrix variable on the right by its reduction. This is the identity at $M$. At place $w$ of $Q$ it is $A_w^{-1}$, so the indicator is nonzero precisely when the included row block equals $A_w$. The source determinant character is inverted, producing the multiplier $\psi_w(\det A_w)$. [Lean source · Expanding the translated finite data](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=47#L36) · [Residual matrix formula for the auxiliary datum](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l80-auxpairresdetdatum)

If all row blocks at $Q$ are invertible, only the $A$ whose components match those blocks contributes, and its coefficient is exactly the determinant weight of $\Upsilon$. If any block is singular, every translated indicator vanishes and the original determinant character of that block is zero. Thus $\Upsilon$ equals the sum pointwise. [Lean source · The unique match and vanishing on a singular block](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=50#L48)

[Lean source](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=50#L39)

### L55 AuxPair.pairWeil_upsilon

Let $k$ be the source compact element and $k'$ the target one. The reduction of $k'$ is the embedded first block from the source multiplied by an auxiliary-level element $j$. At $M$, the left and right substitutions in the Weil formula cancel on the inclusion matrix because $j$ fixes the included columns. Thus the inclusion indicator persists and the scalar at these places is the product of $\psi_w(\det k_w)^{-1}$. [Lean source · The finite Weil action and the inclusion condition](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=67#L52)

At $Q$, the auxiliary element $j$ preserves the specified parabolic blocks. After substitution the included rows are multiplied on the left by $j_{00}^{-1}$ and on the right by $k_w$. The determinant weight from the right multiplication cancels the inverse source character of the Weil action, leaving $\psi_w(\det j_{00})^{-1}$. This gives $\operatorname{auxLevelChar}(j)$. The action on $\Upsilon$ is the product of the two scalar factors. [Lean source · The parabolic block and the determinant character](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=67#L60) · [Change of variables in the finite Weil action](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l67-pairweil_moddatum_kf)

## Infinite types and joint harmonics

### L74 AuxPair.paramV

Use the standard numbering of the target basis to read the doubled Harish–Chandra parameter of the weight $\kappa$ and the determinant exponent at each infinite place. Its entries are those of $2(\lambda+\rho)$. [Lean source · Definition of the target parameter](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=74#L72)

### L79 AuxPair.isHCParam_paramV

The standard numbering bijects the target index set with $\{0,\ldots,\#n-1\}$. Reading the standard parameter in that numbering thus gives the same family of entries. The standard parameter lemma gives distinctness and identifies the weight. [Standard Harish–Chandra parameter lemma](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l19-ishcparam_hcparameter) · [Lean source · Applying the parameter lemma to the auxiliary pair](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=79#L76)

### L85 AuxPair.FitsParams

The source parameter $l$ must match the target parameter under the Weil correspondence for weights $r_-$ and $\lfloor n/2\rfloor+\operatorname{wt}_w(\mu)$, with $r_-$ the number of negative signs and $n$ the target rank. Within each sign the source indices are numbered by decreasing signed parameter. The number at a basis vector counts those of the same sign with larger signed parameter. Each column-count function is zero above the rank of its sign block. [Lean source · Parameter matching, ordering, and column heights](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=90#L81)

### L97 realPairWeil_fockLetters

Set the first source weight equal to the number of negative signs. Apply the real Weil element $(1,y)$ to the Fock letters of sign $c$. Expanding the variables shows that composing substitutions multiplies their matrices. In the positive letters this gives $y^{\mathsf T}$ and in the negative letters $y^{-1}$. Thus first apply the corresponding row substitution to the polynomial, then form the Fock letters of the same sign. [Lean source · Composing the Fock action with the substitution](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=101#L94)

### L106 AuxPair.realPairWeil_harmonicPoly

The polynomial $P_\xi$ is defined by the mixed Cartan embedding followed by the tensor of positive and negative Fock letter maps. The Cartan embedding intertwines the Weyl action. Expand that action and apply the substitution formula in the two signs. Linearity gives that $(1,y)$ takes $P_{\bar\xi}$ to $P_{\overline{\rho(y)\xi}}$, with $\rho$ the conjugate Weyl representation. [Lean source · Cartan equivariance and the letter substitutions](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=115#L103) · [Linear construction of the harmonic polynomial](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l131-auxpairharmonicpoly)

### L120 AuxPair.FitsParams.exists_isJointHarmonic

Fix an infinite place $w$. Order the matrix rows using the distinct target parameters and the source columns of each sign using the fit conditions. For each sign $\eta$ and height $j$, take the size-$j$ staircase minor raised to the required column count. Nonzero heights are at most the rank of their sign block, so the sum of a positive and negative height is at most the source rank and hence the target rank. The highest target weight is given by $\kappa$ and its determinant exponent, as in the staircase weight formula. The staircase lemma gives a nonzero joint highest harmonic, with its source weight given by that formula. [Lean source · Using the fit conditions in the staircase lemma](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=138#L125) · [A staircase product is joint highest harmonic](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l191-staircase_harmonic_highest)

Parameter matching supplies a standard joint harmonic. Apply uniqueness among highest harmonics for the same target weight to compare it with the staircase product up to a nonzero scalar. The diagonal action then identifies the staircase weight with the lowest compact type of $-l_w$. Finally expand the Cartan image of the highest target vector and the Fock letters. Grouping the same minors by place and sign gives $P_{v^+}=\prod_w\Phi_w$, in disjoint sets of variables for the places. [Lean source · Lowest compact type by uniqueness and expansion of the highest vector](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=138#L125)

[Lean source](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=138#L120)

### L145 AuxPair.FitsParams.isEdge

The source is nonzero, and inclusion makes the target nonzero. The preceding result writes $P_{v^+}$ as a product of the joint harmonics at the infinite places. Apply the correspondence theorem for this product to get a lift edge from $\operatorname{typeKernel}(l)$ to $\operatorname{typeKernel}(O.\mathrm{paramV})$. [Lean source · The lift edge from the joint harmonics](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=148#L142) · [Lift theorem for a product of joint harmonics](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FEdge.lean#l118-isedge_of_isjointharmonic)

## Combining finite and infinite actions

### L153 AuxPair.pairWeil_fockDatum

The infinite part of $J(\bar\xi)$ is the Fock vector of $P_{\bar\xi}$ and the finite part is $\Upsilon$. The real element $x$ uses harmonic equivariance to send the vector to $\overline{\rho(x)\xi}$. On the finite part, the level element $k$ with identity source acts by the scalar $\operatorname{levelChar}(k)$. Applying both transformations gives $\omega(1,x,k)J(\bar\xi)=\operatorname{levelChar}(k)J(\overline{\rho(x)\xi})$. [Lean source · Composing the two transformation identities](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=155#L150)

### L160 AuxPair.conjKernel_equivariant

First move right translation by the finite level element $k$ from the argument of the theta kernel to the datum. The inverse level character from the preceding formula cancels the character inserted in the vector after conjugation. Then move the real weight action of the rational $\gamma$ back to the kernel using harmonic equivariance. It combines with the finite action of $\gamma$ to give rational group action, under which the kernel is invariant. Thus replacing $x$ by $\gamma xk$ and $v$ by $\chi(k)\rho(\gamma)v$ preserves the value of the conjugate kernel. [Lean source · Finite level translation and rational group invariance](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=164#L157)

### L169 AuxPair.theta_eq_smul_star_lift_swap

For an algebraic form $\Xi$, express theta descent with the pair swapped as an integral over the automorphic quotient, and bring complex conjugation into the integral. The transformation of $J(\bar\xi)$ makes the real variable enter through the Weyl orbit of the fixed highest vector. The algebraic-form integration formula now replaces the real matrix-coefficient integral by evaluation of the conjugate kernel on the finite component of $\Xi$, with normalization $(\dim\rho\,[K_0:K'])^{-1}$. [Lean source · Using the highest vector in the class integral formula](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=178#L166) · [Matrix-coefficient integral as a class integral](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean#l58-spaceintegral_mul_eq_classintegral)

Equivariance gives the invariance of this finite evaluation within each class. Expand the class integral as the sum over classes weighted by their stabilizers. This is the definition of $\theta\Xi$. Moving the normalization across gives $\theta\Xi$ equal to the complex conjugate of the swapped descent times $\dim\rho\,[K_0:K']$. [Lean source · The class integral gives the defining class sum](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=179#L172)

[Lean source](/?file=src%2FNew%2FForms%2FAuxiliaryPair.lean&view=source&end=179#L169)
