# Combining two Weil representations into a single dual pair

We first describe the Weil and Heisenberg actions on $\operatorname{Hom}(U,U_0)$ in rational coordinates and compute the determinant factor for a parabolic element acting on the zero term along the positive grades. For the chain $V\to V'\to V''$, taking the adjoint flips the first arrow to $V'\to V^-$. Combining it with the second arrow gives data on $V'\to V^-\oplus V''$. [Weil action in flipped coordinates](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l45-flipcoords_map_omega)

## Rational coordinates and the parabolic zero term

### L15 x_inv_mulVec_matToVec

The frame for the Hom space is formed by a Kronecker product using the frames of the two spaces. Applying its inverse to a vectorized matrix $W$ corresponds to multiplying the matrix on the left by the inverse target frame and on the right by the source frame. This gives $\operatorname{homAtPoint}(W)$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=17#L15) · [Definition of the Hom-frame coordinates](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l20-spacehomatpoint)

### L29 ratCoordMatrix_onHom

Write $A_g$ and $B_h$ for the matrices of the source and target elements in rational coordinates. The action on $W$ is $B_hWA_g^{-1}$. Upon vectorization, right multiplication by $A_g^{-1}$ acts on the column index by its transpose and left multiplication by $B_h$ acts on the row index. The resulting matrix is $B_h\otimes(A_g^{-1})^{\mathsf T}$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=30#L29)

### L32 pairWeil_homHeisOp

The Weil action conjugates a Heisenberg operator to the translation by the transformed vector. In rational matrix coordinates, L29 gives $W\mapsto B_hWA_g^{-1}$. The twist is a scalar character and commutes with Heisenberg operators, so the same identity holds for the twisted Weil action. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=34#L32)

### L36 det_ratCoordMatrix

Changing to rational coordinates conjugates by the frame, which preserves determinants, so $\det A_g=\det g$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source#L36)

### L38 det_eq_one_of_hasDegreeGe_one

If $A_g-I$ has entries only where the weight strictly increases, ordering the weight blocks in decreasing order makes $A_g$ block upper unitriangular. Its determinant is $1$. By L36 the determinant in the original coordinates is also $1$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=40#L38)

### L42 det_inclX

The definite-block inclusion has matrix $\operatorname{diag}(A_g,I)$ up to simultaneous permutation of rows and columns in rational coordinates. Its determinant is therefore $\det g$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=43#L42)

### L47 kAdelic_mul_submatrix

Suppose the isotropic frame $k$ is the inclusion of the positive-weight coordinates and each column of $B$ is supported in those coordinates. Taking the positive rows and multiplying by $k$ recovers $B$. In frame coordinates this gives $k_{\mathbb A}B_{\mathrm{pos}}=x^{-1}B$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=49#L47)

### L51 kAdelic_mulVec

View the vector $y$ supported in positive weights as a one-column matrix and apply L47. This gives $k_{\mathbb A}y_{\mathrm{pos}}=x^{-1}y$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=52#L51)

### L54 actsOnFrame_submatrix_ratCoordMatrix

If the positive-weight columns of $A_g$ vanish in nonpositive-weight rows, it preserves the positive-weight subspace. Restrict those columns to the positive rows to get the action matrix $A_+$. By L47 its expression in frame coordinates is $gk_{\mathbb A}=k_{\mathbb A}A_+$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=56#L54)

### L58 zeroTerm_omega_of_inclMatrix

Suppose $A_g-C$ vanishes in the positive-weight columns, $C-I$ strictly raises the degree from source weights $\min(0,\mathrm{wt})$ to target weights $\mathrm{wt}$, and $\det C=u$ is a norm-one idèle. In the positive-weight columns of $C$, the nonpositive-weight entries vanish. Thus $A_g$ preserves the frame $k$, and its action matrix $A_+$ equals the positive-weight diagonal block of $C$. The nonpositive-weight diagonal block of $C$ is block upper unitriangular in decreasing weight order and has determinant $1$. Taking the determinant of this two-block triangular matrix gives $\det A_+=\det C=u$.

Also suppose that every column of $A_g i-iA_{g_0}$ is supported in positive weights, with $i$ the frame of the residual space. By L47 this difference lies along $k$ in frame coordinates. The induced action of $g$ on the residual space is therefore $g_0$. The parabolic zero-term formula gives the factor $\upsilon(u)^{-1}|u|_{\mathbb A}^{1/2}$. Since the norm-one idèle $u$ has $|u|_{\mathbb A}=1$, we obtain

$$
D.\operatorname{zeroTerm}(\omega(g)f)
=\upsilon(u)^{-1}\,\omega_0(g_0)D.\operatorname{zeroTerm}(f).
$$

[Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=68#L58) · [Action of a parabolic element on the zero term](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTermLaw.lean#l100-spacesplittingzeroterm_omega)

## Combining the two arrows

### L83 flipSum

Take the space $V^-$ with the form on $V$ negated, and form its orthogonal direct sum with $V''$. The negated space uses the negative Gram matrix and a correspondingly rescaled frame. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=83#L81) · [The space with negated form and its frame](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l60-flipspace)

### L87 arrowProduct

First transport $f$ by the coordinate flip to a datum on $V'\to V^-$. Then take its external product with the datum $f'$ on $V'\to V''$, yielding a datum on $V'\to V^-\oplus V''$. The coordinate flip is bounded linear and the external product is bounded bilinear, so the combined map is bounded bilinear. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=88#L85)

### L93 tripleWeil

Let $\dim V=n_1,\dim V'=n_2,\dim V''=n_3$, $a_n=a\upsilon^{\lfloor n/2\rfloor}$, and $b_n=b\upsilon^{\lfloor n/2\rfloor}$. For a triple $(g_1,g_2,g_3)$, apply the Weil action of $g_2$ on the source and $g_1^-\oplus g_3$ on the target of the combined Hom space. Then multiply by the character value

$$
\frac{a_{n_1}(\det g_2)}{a_{n_2}(\det g_1)}
\frac{b_{n_2}(\det g_3)}{b_{n_3}(\det g_2)}
\frac{\upsilon(\det g_1)^{n_2}}{\upsilon(\det g_2)^{n_1}}.
$$

The first two ratios are the twists on the two original arrows. The last ratio comes from flipping the first arrow. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=95#L90)

### L99 arrowTensor

Restrict L87 to the two finite data spaces. The universal property of the tensor product gives a linear map from their algebraic tensor product to the combined data space. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=100#L97)

### L104 liftWeilFin

Use the Weil action of the pair of finite-adelic unitary groups on the finite data and twist it using the characters $a_n$ of the two respective ranks. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=104#L102)

### L108 ratCoordMatrix_flipSpace

The isomorphism $g\mapsto g^-$ preserves the underlying adelic matrix. The frame of $V^-$ is obtained from $x$ by multiplying by a scalar. The two scalar factors cancel in conjugation, so its matrix in the rational coordinates of the negated space remains $xgx^{-1}$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=109#L108)

### L112 theta_arrowProduct

The frame of the combined space comes from the direct sum of the two target frames. Taking $\theta$ of the external product in L87 splits, by the direct-sum formula, into the product of two $\theta$ values. On the first factor use the theta flip identity for the negated form at identity group elements. This gives a nonzero constant $z$ independent of the inputs. Hence

$$
\theta(\operatorname{arrowProduct}(f,f'))
=z\,\theta_{V,V'}(f)\,\theta_{V',V''}(f').
$$

[Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=115#L111) · [The nonzero proportionality constant in the theta flip identity](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean#l68-exists_pairtheta_flip)

### L117 homHeisOp_arrowProduct

For translation matrices $W,W'$ of the two original arrows, the translation matrix of the combined space stacks $W^\sharp,W'$ by rows. The second block uses the ordinary frame change. For the first block, write $u$ for the idèle in the flip. Then $x_-=\bar u x$ and the new first block in frame coordinates is $x_-^{-1}W^\sharp x'$. In the scaled adjoint with respect to the standard forms, the factor $u$ cancels the scalar in $x_-^*$. The two frame identities now give the original matrix $(x')^{-1}Wx$. The Heisenberg action on the combined space thus acts on the two factors with their respective translation parameters. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=121#L117)

### L123 finHeisOp_arrowProduct

Split the combined finite translation parameter into two blocks. Transpose the first to restore the index order of the original first arrow and denote it by $z$. Denote the second by $z'$. In finite coordinates the flip changes the first block to $c\bar z$ with $\bar c c=-1$. It leaves $z'$ fixed. The unnormalized Heisenberg translation therefore factors into the translations with these parameters.

Write $\operatorname{sc}$ for the semicharacter used to normalize finite translations. Its value on the combined parameter factors as $\operatorname{sc}(z)\operatorname{sc}(z')$. Since $(c\bar z)^*(c\bar z)=-z^*z$, we have $\operatorname{sc}(c\bar z)=\operatorname{sc}(z)^{-1}$. Relative to the individually normalized translations, the combined action therefore acquires the factor $\operatorname{sc}(z)^2$. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=128#L123) · [Definition of the finite semicharacter](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l70-semichar)

### L130 arrowProduct_vacElem

The coordinate flip preserves the vacuum, and the external product of the two vacua is the vacuum of the direct sum. Hence applying L87 to the two vacua gives the vacuum in the combined space. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=131#L130)

### L133 arrowProduct_twistedPairWeil

Apply the rank-twisted Weil operators to the two data. Flipping the first factor switches its two group elements and introduces the last character ratio in L93. The external product combines the two actions into the Weil operator of $g_2$ on the source and $g_1^-\oplus g_3$ on the target. The two original twists multiply to give all the factors of L93. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=135#L133)

### L137 leftInverse_arrowTensor

Let $t=\sum_i f_i\otimes f_i'$ and assume that its combined datum is zero. Translate independently along the two blocks by Heisenberg operators and apply $\theta$. The first-block coordinate flip is bijective. Thus evaluation after translation gives arbitrary points $x$ and $y$ for the original first and second data, respectively. By L112 the combined evaluation is

$$
z\sum_i f_i(x)f_i'(y).
$$

Since the combined datum is zero and $z\ne0$, the sum vanishes for all $x,y$. Fix $x$ and use separation by evaluations of the second factor to get $\sum_i f_i(x)f_i'=0$. Reexpand the tensor in a basis of the finite-dimensional span of its second factors. The first-factor coefficient of each basis vector vanishes at every $x$. All coefficients are zero, so $t=0$. Thus the tensor map is injective and the chosen left inverse composed with it is the identity. [A separating family detects the zero tensor](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean#l11-tensor_eq_zero_of_separating) · [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=143#L137)

### L145 range_arrowTensor

Each finite data space is spanned by the finite Heisenberg translates of its vacuum. By L123 and L130, combining two such generators yields a finite translate of the combined vacuum multiplied by a nonzero scalar. Conversely, any combined translation parameter splits into two blocks. Transposition, conjugation, and multiplication by the unit $c$ on the first block are invertible, so every combined generator is obtained this way. Taking the linear spans gives the entire finite data space as the range of the tensor map. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=149#L145) · [Spanning definition of the finite data space](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l18-spacefinitepart)

### L151 arrowTensor_map_liftWeilFin

For a pure tensor, acting on the two finite data and then combining gives L133 with identity archimedean parts of the three group elements. Both maps are linear in the tensor, so equality holds on the full finite-data tensor product. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=153#L151)

### L155 theta_tripleWeil_rat_mul

Left multiply the first and second group coordinates by rational points $\gamma$ and $\delta$, respectively. By L108, $\gamma^-$ still has entrywise rational coordinates in the negated space. Thus $\gamma^-\oplus1$ is rational on the direct-sum target, and $\delta$ is rational on the combined Hom source. The twisting characters of L93 take value $1$ on these rational determinants. The two-sided rational invariance of the dual-pair theta kernel gives $\theta(\operatorname{tripleWeil}(\gamma g_1,\delta g_2,g_3)f)$ equal to its original value. [Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean&view=source&end=158#L155)
