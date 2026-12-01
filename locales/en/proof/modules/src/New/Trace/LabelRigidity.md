# Label rigidity for the auxiliary and terminal lifts

Both lifts send the source forms injectively into algebraic forms on definite groups. Apply the spherical relation to eigensystems away from the level, and use the block-parabolic action at chosen places. Local–global compatibility then rules out a second primitive label. [Uniqueness of the primitive label](/proof/notes?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean#l23-dataoccurringlabels_subsingleton)

### L15 Data.hasParahoricType_chosenGLRep

At a chosen place $w$ take an integral matrix $k$ whose reduction is block triangular and whose base block along $\iota$ is $x$. The indices of block zero are exactly the image of $\iota$. The group element in the definition of $\mathrm{chosenGLRep}$ has component $x$ at the chosen place and component $1$ at the other chosen and twisting places.

The block triangular condition makes the rows of $k\iota$ outside the image zero and gives $\iota x$ on the image. The finite action formula for the auxiliary pair therefore gives the scalar $\psi_w(\det x)^{-1}$ from the base block, with every other factor $1$. Use the hypothesis to replace the action of $\pi(k)$ on the algebraic form by the right translation of $f$. The result is the formula required for $\mathrm{HasParahoricType}$. [Finite action formula for the auxiliary lift](/proof/notes?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean#l37-auxpairsmul_chosenglrep_eq) · [Lean source · proof](/?file=src%2FNew%2FTrace%2FLabelRigidity.lean&view=source&end=25#L12)

### L29 Data.HasRigidLabels

For each Hecke eigensystem $p$ on the space $V$ and each chosen place $w$, require the set of primitive labels occurring on that eigensystem component to have at most one element. A label occurs if its local projection is nonzero on some vector of that component. [Lean source · definition](/?file=src%2FNew%2FTrace%2FLabelRigidity.lean&view=source&end=30#L27)

### L34 Data.hasRigidLabels_spaceW

For $W_j$ of rank $r$, use the auxiliary lift with trivial twist. It is injective on forms at the principal level and sends a given eigensystem to forms with common spherical Hecke polynomials at split places away from the level. At the chosen places, equivariance of the auxiliary lift and L15 give the action. There is only one complementary block character, so its character family is injective. The tame character of the base block has order dividing $M_\omega$ by the order condition on $\omega$. The label uniqueness theorem now gives at most one primitive label for each pair $p,w$. [Injectivity of the auxiliary lift](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l147-dataauxlift_injective) · [Lean source · application](/?file=src%2FNew%2FTrace%2FLabelRigidity.lean&view=source&end=38#L32)

### L42 Data.hasRigidLabels_spaceY_zero

For $Y_0$, use the chain of lifts with trivial twist to $Y_m$ and the level map $\mathrm{iotaAtLevel}$. This map is injective and produces common spherical Hecke polynomials determined by the original eigensystem at the split places away from the level. [Injectivity of the terminal lift](/proof/notes?file=src%2FNew%2FExchange%2FChainNorms.lean#l53-dataiotaatlevel_injective) · [Spherical polynomials for the terminal lift](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l91-dataexists_issphericalwith_iota)

At a chosen place, decompose the residue matrix into blocks according to the chain. The indices of block zero are precisely the original rows. The block triangular action formula for the lift identifies the zeroth block action with the source form's $\mathrm{principalRep}$ and assigns $\omega_w^l\circ\det$ to each added block. The base-block twist is trivial. Every added character has order dividing $M_\omega$. If two added characters agree and their exponents differ, their difference gives a trivial power of $\omega_w$ with nonzero absolute exponent at most $8m$. This contradicts the nonvanishing condition for those powers at a chosen place. The character family is therefore injective, and primitive-label uniqueness applies. [Nontriviality of powers at the chosen places](/proof/notes?file=src%2FNew%2FData%2FChosenPlaceLevels.lean#l86-dataomega_zpow_ne_one) · [Block triangular action for the chain of lifts](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l111-dataalgformrep_iota) · [Lean source · application](/?file=src%2FNew%2FTrace%2FLabelRigidity.lean&view=source&end=53#L40)
