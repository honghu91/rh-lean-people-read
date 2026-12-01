# Translations and nonzero support of finite constant terms

A splitting $D$ decomposes $V$ into a retained space $V_0$ and hyperbolic planes. Let $I,K$ be the finite frames of the retained space and of the isotropic space used for the constant term. The operation $\operatorname{zeroTermFin}$ tensors with a fixed archimedean vector and takes the constant term along $K$. The finite Heisenberg operator $\rho_f$ uses Lean's phase normalization. [Definition of the finite constant term](#l24-zerotermfin)

## How translations pass through the constant term

### L24 zeroTermFin

Choose a real isometry adapted to the splitting $D$ and use it to move the Fock vacuum into the adapted frame. Combine this fixed archimedean vector with the finite datum $f$ and take the constant term for $D$. This is a linear finite constant-term operation. [Lean source · Pair with the translated Fock vacuum and take the constant term](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=25#L22)

[Lean source](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=27#L24)

### L28 zeroTermFin_spec

Finite Heisenberg translates of the vacuum span the finite part, which is preserved by the finite adapted Weil operator. Write $f$ using the inverse finite operator and compute on these generators. At each frequency the adapted vacuum in the mixed model factors as a Gaussian scalar times the vacuum of the retained space. Heisenberg covariance converts a source translation to a finite translation on that space. Hence each generator maps to the finite part and linearity gives $\operatorname{zeroTermFin}(f)\in V_0^{\rm fin}$. [Adapted vacuum in the mixed model](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l615-spacesplittingisadaptedmixedterm_omega_vacelem) · [Lean source · Check that the finite generators map to the finite part](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=35#L28)

For an archimedean vector $v$ and adelic translate $y$, split the Heisenberg action into an archimedean transform and the finite translation $\rho_f(\operatorname{finCoord}y)$. Use the real factorization of the constant term in the adapted frame to send the transformed archimedean vector linearly into the Fock space on $V_0$. The resulting vector $v_0$ depends only on $D,y,v$, so for every $f$,
$\operatorname{zeroTerm}_D(\rho(y)(v\otimes f))=v_0\otimes\operatorname{zeroTermFin}_D(\rho_f(\operatorname{finCoord}y)f)$. [Archimedean and finite Heisenberg factors](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l49-spacerho_integrated_realcoord "Starts at the first subsection for these definitions or lemmas") · [Fock factor of the constant term](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l364-spacesplittingisadaptedomega_projreal_of_ismixedlaw "Starts at the first subsection for these definitions or lemmas") · [Lean source · Apply the two factorizations](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=37#L36)

[Lean source](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=37#L28)

### L39 zeroTermFin_finHeisOp_finFrameVector

If $z$ has splitting-frame coordinates $(0,b,w)$, its translation vector is $K b+I w$ and has zero coordinate in the frame dual to $K$. Translation by $K b$ changes only the integration variable in the averaging, leaving the constant term fixed. Translation by $I w$ becomes the corresponding translation in the retained space. The frame pairing identity gives no cross terms with zero dual coordinate, so the normalized phase is the phase for retained coordinate $w$. Hence

$$
\operatorname{zeroTermFin}\bigl(\rho_f(z)f\bigr)
=\rho_{0,f}(w)\operatorname{zeroTermFin}(f).
$$

[Inner products in the splitting frame](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l452-spacesplittingstar_dot_finframevector) · [Constant terms and the two frame translations](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l560-spacesplittingzeroterm_apply "Starts at the first subsection for these definitions or lemmas") · [Lean source · Translation formula with the finite phase](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=41#L39)

### L46 zeroTermFin_support

Suppose $M(M')^*=1$ and $f$ is fixed by all $\rho_f(Mx)$ for $x$ in the standard integral lattice $\Lambda$. Assume $\operatorname{zeroTermFin}(\rho_f(y)f)\ne0$. The frame $K$ has a left inverse, and composing a left inverse of $K$ with $M$ on its right gives a left inverse of $(M')^*K$. The primitive integral matrix theorem gives an invertible matrix $t$ making

$$
A=(M')^*K t
$$

integral with an integral left inverse $L$. For every integral vector $z$, one has $Az\in\Lambda$ and $MAz=Kt z$. Thus $\rho_f(Kt z)$ fixes $f$. [Make a left-invertible matrix integral and primitive by right multiplication](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean source · Construct the integral matrix $A$ and left inverse $L$](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=50#L43)

Commute $\rho_f(Kt z)$ through $\rho_f(y)$. The commutator phase is given by the local pairing of $Kt z$ and $y$. Translation along $K$ disappears under the constant term. Since the constant term is nonzero, comparing the two orders forces the phase to be $1$ for every integral $z$. The standard lattice is self-dual for the additive character, so $t^*K^*y$ is integral. Take

$$
l=L^*t^*K^*y\in\Lambda .
$$

Because $LA=1$, we have $t^*K^*M'l=A^*l=t^*K^*y$. Invertibility of $t^*$ gives $K^*(y-M'l)=0$. Thus $y$ lies in the sum of $M'\Lambda$ and the orthogonal complement of $K$. [Heisenberg commutator phase](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l111-spacefinheisop_comm) · [Self-duality of the standard lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80) · [Lean source · Use nonvanishing and self-duality to obtain an integral $l$](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=54#L50)

[Lean source](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=54#L46)

### L58 zeroTermFin_finHeisOp_vacElem

Let $B=Ig+Kc$ be integral, with $g$ unitary on the finite retained space. For every integral vector $x$ of that space, $Bx$ is integral. Thus the original vacuum is fixed by $\rho_f(Bx)$. The translation formula makes its constant term invariant under all $\rho_{0,f}(g x)$. This constant term lies in the finite part of the retained space. Acting by $\omega(g)^{-1}$ gives a vector fixed by every standard lattice translation, hence a scalar multiple of the vacuum. A fixed $C$ therefore satisfies

$$
\operatorname{zeroTermFin}(\mathrm{vac})=C\omega(g)\mathrm{vac}_0 .
$$

[A translation-invariant finite vector is a scalar multiple of the translated vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l57-spaceexists_eq_smul_omega_vacelem) · [Lean source · Evaluate the unshifted constant term using integrality of $B$](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=75#L73)

If the constant term after translation by $y$ is zero, take $\zeta=0$. Otherwise apply the support result with $M=M'=1$ to get an integral vector $l$ with $K^*(y-l)=0$, so $y-l=Kb+Iw$. From $I^*(y-l)=w$ and $g^*=g^{-1}$ we get $w=g B^*(y-l)$. Translation by the integral $l$ fixes the original vacuum, so replacing $y$ by $y-l$ only contributes a finite-order phase. Apply the translation formula to $y-l$ and move $\rho_{0,f}(w)$ across $\omega(g)$ by covariance. The result is $\omega(g)\rho_{0,f}(B^*(y-l))\mathrm{vac}_0$ times $C$ and the phase. Since $B^*l$ is integral, removing it contributes another finite-order phase. Multiplying the phases gives

$$
\operatorname{zeroTermFin}\bigl(\rho_f(y)\mathrm{vac}\bigr)
=\zeta C\,\omega(g)\rho_{0,f}(B^*y)\mathrm{vac}_0 ,
$$

Here $\zeta$ is zero or has finite order. [Lean source · Remove the integral translate using the support result and combine the phases](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=72#L58)

[Lean source](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=75#L58)

## Degree-zero spaces for two consecutive lifts

### L90 GradeZeroPart

Give each original coordinate an integer weight and require the Gram matrix to pair only opposite weights. The weight-zero data specify an embedding enumerating exactly the zero-weight coordinates and a rational matrix from the retained space to the original one. Its entries vanish outside the zero-weight rows, and it pulls the original Hermitian form back to the retained form. [Lean source · Weight-zero indices, inclusion matrix, and the Gram conditions](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=96#L88)

### L99 ratCoordMatrix_sum

The rational frame of an orthogonal direct sum acts separately on the summands. A block group element therefore remains block diagonal in rational coordinates, with the original rational-coordinate matrices on the diagonal and zero off it. [Lean source · Expand the direct-sum frames and the block action](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=100#L98)

### L107 GradeZeroPart.splitting

Let $K$ include the positive-weight coordinates, let $J^{-1}K$ be the dual frame, and let $I$ include the retained space. The Gram matrix and its inverse pair only opposite weights, placing the first two frames in the positive- and negative-weight parts and making each isotropic. Their cross-pairing is $K^*JJ^{-1}K=1$, and both are orthogonal to the weight-zero frame $I$. Nondegeneracy gives equal dimensions in positive and negative weights. The isometry of $I$ and its coverage of the zero-weight rows then give the full hyperbolic splitting. [Lean source · Verify the frames and dimensions from the opposite-weight condition](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=114#L105)

### L118 GradeZeroPart.hom

Give coordinate $(b,a)$ of Hom weight $w(b)-\operatorname{grade}_{Y'}(a)$. Target weights are even, while all weights of the even-length source string are odd. Weight difference zero therefore comes only from the degree-zero source block and the weight-zero target part, giving $\operatorname{Hom}(X',V'')$. The tensor product of the two inclusions gives an isometric embedding. Its Gram matrix is built from the target Gram and the inverse source Gram, each pairing only opposite weights, so the Hom pairing has the same property for the weight difference. [Lean source · Use parity for the zero-weight indices and check the Hom Gram matrix](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=122#L116)

### L126 stackedT

Let $T$ and $T'$ be the string frequency matrices of adjacent lifts. Take the Hermitian adjoint $T^*$ of $T$, with direction $V'\to V$. Stack it above $T':V'\to V''$ to get the matrix $(T^*,T')$ from $V'$ to $V^-\oplus V''$. [Lean source · Stack the adjoint frequency and the second frequency](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=126#L124)

### L130 stackedTFin

Read the stacked frequency in the frame of $\operatorname{Hom}(V',V^-\oplus V'')$, then take the finite translation coordinate. It includes the factor $\alpha^{-1}$ of the normalized finite Heisenberg translation. [Lean source · Turn the frequency into a finite translation coordinate](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=130#L128)

### L133 inclX_mul_stringMap_mul_inclX_inv

The degree-zero groups act only on $X$ and $X'$ and are identity on the strings. The string frequency matrix $T$ vanishes on the source's degree-zero block and has image in the target string. Therefore composing with the inverse source action and the target action fixes $T$. [Lean source · Write the included group elements and string matrix in blocks](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=135#L132)

### L141 ArrowPair

For a pair of adjacent lifts, identify the weight-zero part of $V^-\oplus V''$ with the two degree-zero blocks and hyperbolic planes. The string lengths decrease by one from an odd starting length $s$, the two lifts use the same scale, and the sum of the endpoint ranks is even. The data give a determinant-preserving terminal block embedding and the intertwining law for the weight-zero inclusion. They also specify the relevant degree-one indices of the middle space and the nonzero weight-zero columns of the stacked frequency lying in the removed hyperbolic part. [Lean source · The adjacent strings, group embedding, and zero-weight frequency conditions](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=153#L137)

### L159 ArrowPair.homZeroPart

The endpoint string weights are even and the middle string has even length. Applying the Hom weight-zero construction to $\operatorname{Hom}(V',V^-\oplus V'')$ retains the maps from the middle degree-zero block $X'$ to the weight-zero part of the two endpoints. [Lean source · Use the parities in the Hom weight-zero construction](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=160#L157)

### L164 ArrowPair.splitting

Split Hom by weight and take the constant term along the hyperbolic frame for the nonzero weights. The remaining target still has the hyperbolic planes in the endpoints' joint weight-zero part. Remove these planes in a second splitting to retain $\operatorname{Hom}(X',X^-\oplus X'')$. The composite is the paired splitting. [Lean source · Compose the weight splitting and the target hyperbolic splitting](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=164#L162)

### L168 ArrowPair.finEval

Translate the combined finite datum by the finite frequency $\operatorname{stackedTFin}$ and take the finite constant term along the paired splitting. Apply the left inverse of $\operatorname{arrowTensor}$ to read the retained Hom datum as a tensor of two finite data. [Lean source · Compose translation, the finite constant term, and tensor coordinates](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=169#L166)

### L171 ArrowPair.arrowTensor_finEval

The combination $\operatorname{arrowProduct}$ of $\Phi,\Psi$ is finite because it is the image of their pure tensor under $\operatorname{arrowTensor}$. Finite translation preserves the finite part, and taking the finite constant term sends it to the finite part of the retained Hom space. The latter is the image of the retained $\operatorname{arrowTensor}$. Thus applying its left inverse and then $\operatorname{arrowTensor}$ recovers the original constant term. [The image of the arrow tensor is the finite part](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l145-range_arrowtensor) · [Lean source · Verify membership in the image and apply the left inverse](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=174#L171)

### L179 ArrowPair.zeroTerm_splitting_tripleWeil

Compute the action of degree-zero group elements $(g,g',k)$ on the nonzero-weight Hom frame. These elements are identity on the original string coordinates. On the retained Hom space, the intertwining law in $\operatorname{ArrowPair}$ gives action by $(g,g',\mathrm{embX}(k))$ together with the identity on the hyperbolic planes. Let the middle string length be $2j$ and the number of positive-weight endpoint coordinates be $h$. In the positive-weight Hom frame each middle negative-weight coordinate contributes $\det g\,\det k$, and each positive-weight endpoint coordinate contributes $(\det g')^{-1}$. The determinant on this frame is
$u=(\det g\,\det k)^j(\det g')^{-h}$. The frame transformation law of the constant term extracts $\upsilon(u)^{-1}$ at the first split, with the remaining factor the Weil action on retained Hom. [Determinant factor for a fixed-frame action on the constant term](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l58-zeroterm_omega_of_inclmatrix) · [Lean source · Construct the weight blocks and compute the frame determinant](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=193#L179)

Next remove the $q$ target hyperbolic planes. The group acts identically there, so the determinant on the removed frame is one. Replacing the target rank twist by the normalization on the retained space increases the exponent of the source factor $\upsilon(\det g')$ by $q$. In total, the exponents on $\det g,\det k$ decrease by $j$, and the exponent on $\det g'$ increases by $h+q$. The middle rank drops by $2j$, and the sum of endpoint ranks drops by $2(h+q)$ and is even. Substituting into the rank twists for the triple Weil action gives exactly the change to the retained ranks. Finally $\det(\mathrm{embX}(k))=\det k$ identifies the characters and the two Weil actions. [Normalization when removing target hyperbolic planes](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l314-spacesplittinghomtarget_zeroterm_pairweil) · [Lean source · Take the second constant term and compare character exponents](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=207#L194)

[Lean source](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=207#L179)

### L211 ArrowPair.finEval_inclXFin

Use the arrow tensor to express the two finite Weil actions as a triple Weil action on the combined datum. The three degree-zero finite group elements fix the two string frequencies, so their triple action commutes with Heisenberg translation by the stacked finite frequency. They are identity at infinity and commute with tensoring by the fixed archimedean vector in the finite constant term. Apply triple equivariance for that constant term to pass to the retained space. There express the triple action again as two finite Weil actions on the tensor factors and apply the left inverse of the arrow tensor. This gives equivariance of finite evaluation. [Lean source · Move the triple action through the tensor, frequency, and constant term](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=225#L209)

### L237 middlePair

Suppose the endpoints have odd-length strings and the middle one has even length. Let $z,z''$ be the two weight-zero string midpoints. In $V^-\oplus V''$ they are orthogonal with squared lengths $N,-N$. Hence
$(z-z'')/(2N)$ and $z+z''$ are isotropic and pair to $1$, giving a hyperbolic frame. The remaining zero-weight coordinates are the degree-zero endpoint blocks. The group fixes the plane and its embedding on the degree-zero blocks is the identity. The adjoint of the first string map and the midpoint coefficients of the second give $c(z+z'')$ as the weight-zero output for the middle degree-one string vector. This meets the hypotheses of the paired splitting. [Lean source · Construct the hyperbolic frame and verify the Gram, group, and frequency data](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=245#L235)

### L249 lastPair

In the final pair, only the first space has a string, consisting of its midpoint $z$. In the negated first space $z$ has squared length $N$. If $p\bar p=N$, the vector $z/p$ has squared length $1$ and serves as the final basis vector added to the degree-zero block. This accounts for the full weight-zero part, with no hyperbolic plane to remove. The terminal block embedding $k\mapsto\operatorname{diag}(k,1)$ preserves determinant. The middle space has no string and thus no degree-one frequency column, completing the check. [Lean source · Add $z/p$ as a unit vector and check the block embedding](/?file=src%2FNew%2FSeesaw%2FEdgePair.lean&view=source&end=256#L247)
