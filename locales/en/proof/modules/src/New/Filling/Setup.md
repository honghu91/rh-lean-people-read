# Filling data, changes of basis, and cutoffs

Put $o=\varrho$, $n=o+1$, $f=|\Sigma_\infty(E)|$, and $k=|\kappa|$. The frame over the number field consists of $f_a=e_a$ for $0\le a<o$ and $f_o=z$. Write $K$ for the stabilizer of the finite-adelic lattice and $K(g)$ for the principal congruence subgroup. Write $\mathcal U_0\subset\mathcal U$ for the subgroup fixing every frame vector. We define the filling data and establish the change-of-basis identities, discreteness, and existence of measurable cutoffs.

Integral Eichler corrections to individual entries give a partition in the frame box. A lattice separation bound counts the frames satisfying the cutoff. [Construction of the box partition](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l453-fillingisboxpartition_epsilon) · [Proof of the frame count](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l513-fillingtsum_classcutoff_box_le)

## Groups, lattices, and reduction

### L22 Filling

The data $S$ specify a rational prime $N$ satisfying a splitting condition in the CM field $E$, and an integral finite idèle $\bar\pi$ satisfying $N=\pi\bar\pi$, where $\pi$ is its conjugate. At each place at least one of the conjugate components is a unit, and nonunit components of $\bar\pi$ can occur only above $N$. The data also specify two auxiliary primes $q_i$ and chosen places above them. Each set has $f$ places, all chosen places are distinct, and the union contains none of their conjugates. The remaining data include a generator $\varpi$ of the different with $\bar\varpi=-\varpi$, a finite-adelic column level $K_c$, a Bessel system at each infinite place, and size bounds involving $b,o,k,N,q_i$. The column level has finitely many classes, each with trivial automorphism group. [Lean source · Filling data and hypotheses](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=58#L19)

### L70 Filling.g

Set $g=q_0q_1$, the integer used in the principal congruence level. [Lean source · The level modulus](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=70#L69)

### L74 Filling.ratMiddle

The middle space $X_0\oplus Ez$ has standard Gram matrix $\operatorname{diag}(I_k,-N)$. Map the integer entries into the coefficient ring $R$ to obtain $\mathrm{ratMiddle}(R)$. [Lean source · The middle block in the standard basis](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=74#L72)

### L78 Filling.latMiddle

At the finite places replace the middle basis vector $x_{k_0}$ by $x_{k_0}/\bar\pi+z/N$ and keep the other basis vectors. The form $\mathrm{latMiddle}$ is the middle Gram block in this lattice basis. [Proof · The Gram matrix in the lattice basis](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l45-gram_bessellatticebasis) · [Lean source · Middle block in the lattice basis](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=78#L76)

### L82 Filling.G

The group $G(R)$ preserves the unitary form consisting of the middle block $\mathrm{ratMiddle}(R)$ and $o$ hyperbolic pairs. [Lean source · The group in the standard basis](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=82#L80)

### L86 Filling.GFin

The group $G_{\mathrm{fin}}$ is the finite-adelic unitary group in the lattice basis, with form given by the hyperbolic pairs and $\mathrm{latMiddle}(\mathbb A_{E,f})$. [Lean source · The finite-adelic group in the lattice basis](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=86#L84)

### L91 Filling.GRes

Put $r=2o+k+1$. The finite group $G_q$ is the product of $\mathrm{GL}_r(\kappa(w))$ over all chosen places $w$ above each $q_i$. Here $\kappa(w)$ is the residue field at $w$. [Lean source · Product over finite residue fields](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=91#L88)

### L95 Filling.BesselCoord

Let $I_v$ be the coordinate index set for the Bessel system at $v$. The global index set is $I=\prod_v I_v$, so one global index chooses one coordinate at each place. [Lean source · Product of the Bessel coordinate sets](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=95#L93)

### L99 Filling.Classes

The column class set is the double coset space of the positive definite middle unitary group

$$
\mathcal C=U(X_0)(E^+)\backslash U(X_0)(\mathbb A_f)/K_c,
$$

Here $E^+$ is the maximal totally real subfield of $E$. The finite-adelic group uses the standard-space realization. [Lean source · The double coset definition](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=99#L97)

### L107 Filling.frameProducts

For $\gamma\in G(E)$, put $Z(\gamma)_{ab}=h(f_a,\gamma f_b)$. All the frame discriminant expressions start from this $n\times n$ matrix. [Lean source · Matrix of frame pairings](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=107#L105)

### L111 Filling.latStabilizer

The group $K=G_{\mathrm{fin}}\cap\mathrm{GL}_r(\widehat{\mathcal O}_E)$ consists of unitary matrices whose entries and inverse entries are integral finite adèles. [Lean source · Stabilizer of the integral lattice](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=111#L109)

### L115 Filling.reduction

For $u\in K$ reduce each matrix entry at each selected place. The inverse $u^{-1}$ is integral too, and its reduction is the inverse of the reduced matrix. Reduction therefore defines a group homomorphism $K\to G_q$. [Lean source · The residue homomorphism at the chosen places](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=116#L113)

### L120 Filling.principalLevel

Embed the kernel of reduction into $G_{\mathrm{fin}}$ to get $K(g)$. Thus $u\in K(g)$ precisely when $u\in K$ and all its selected reductions are identity matrices. [Lean source · The principal congruence subgroup](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=120#L118)

### L124 Filling.reducedImage

For a subgroup $A$ of $G_{\mathrm{fin}}$, define $\overline A$ to be the image of $A\cap K$ under $K\to G_q$. [Lean source · Reduction of the integral subgroup](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=124#L122)

## Normalization at the infinite places

### L128 Filling.kappa

For $v\in\Sigma_\infty(E)$ let $\Phi_v:E\hookrightarrow\mathbb C$ be the chosen embedding and put

$$
\kappa_v=\Re\!\left(\frac{g\Phi_v(\varpi)}{2\pi i}\right).
$$

[Lean source · The real scaling parameter](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=128#L126)

### L132 Filling.basisScale

Put $s_{v,a}=\kappa_v^{o-a}/\sqrt N$ for $0\le a\le o$. At $v$ scale $e_a$ by $s_{v,a}$, scale $e_a^*$ by $s_{v,a}^{-1}$, and scale $z$ by $s_{v,o}=N^{-1/2}$. The $X_0$ coordinates keep their original scales. [Lean source · Basis scales by block](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=133#L130)

### L138 Filling.map_splitGram_ratMiddle

The only nonzero entries of the standard Gram matrix are $1,-N$ in the middle block and $1$ at the hyperbolic pairings. A homomorphism of commutative rings preserves $0,1$ and the images of the integers. Applying it entry by entry gives the same standard form over the target ring. [Lean source · Ring homomorphisms preserve the standard Gram matrix](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=139#L138)

### L142 Filling.selfDualChar

The additive character of the finite adèles is $x\mapsto\psi_f(-x/\varpi)$, where $\psi_f$ is the standard finite additive character. [Proof · Self-duality of the integral finite adèles](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l142-forall_selfdualchar_mul_eq_one_iff) · [Lean source · Scaling the additive character](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=142#L141)

### L144 Filling.varpi_ne_zero

The different of a number field is a nonzero ideal. If $\varpi=0$, the ideal generated by $\varpi$ would be zero, contradicting the defining generation property. Hence $\varpi$ remains nonzero in $E$. [Lemma · A generator of the different is nonzero](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l28-ne_zero_of_differentideal_eq_span) · [Lean source · Apply this to the chosen $\varpi$](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=145#L144)

### L148 Filling.frameScaleSq

Write $s_{v,a}^2=\kappa_v^{2(o-a)}/N$ for the squared scale, used in the frame determinants and the unipotent volume. [Lean source · Square of the frame scale](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=148#L147)

### L152 Filling.frameScaleProd

Multiply the frame scales to the powers required by the unipotent coordinates and define

$$
P=\prod_{v}\prod_{a=0}^{o}(s_{v,a}^2)^{k+2(o-a)}.
$$

[Lean source · Product over infinite places and frame indices](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=152#L150)

### L156 Filling.unipCovolume

Put $D=\sum_{a=0}^{o-1}(k+1+2a)=o(k+o)$, $V_f=\operatorname{vol}(\widehat{\mathcal O}_E)$, and $\Delta_E=|\operatorname{disc}(E)|$. The covolume constant is

$$
\nu=\left(\frac{g^{2D+o}}{N^k}\right)^f
\frac{\Delta_E^{o/4}}{V_f^D P}.
$$

[Lean source · Definition of the covolume constant](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=157#L154) · [Proof · Compute the covolume of the rational unipotent lattice](/proof/notes?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean#l24-fillinglintegral_classcutoff_eq_unipcovolume)

### L161 Filling.siegelConst

The Siegel constant is

$$
c_*=\left(\frac{\pi^k}{(k-1)!\,N^k}\right)^f\Delta_E^{1/4} V_f^k
=\left(\frac{(2\pi)^k\,\mathrm{rd}_E^{1/2-k}}{(k-1)!\,N^k}\right)^f .
$$

The second expression uses $V_f=2^f/\sqrt{\Delta_E}$ and $\mathrm{rd}_E=\Delta_E^{1/(2f)}$. [Volume of the integral finite adèles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l21-vol%C3%B4) · [Lean source · The Siegel constant](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=162#L159)

### L167 Filling.termDisc

For the leading principal minor $D_j$ of order $j$ of $Z(\gamma)$, the term discriminant is

$$
\mathfrak g(\gamma)=D_{o+1}\overline{D_{o+1}}-N^2D_o\overline{D_o}.
$$

[Combination of two leading minors](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l43-framedisc) · [Lean source · Apply the formula to the frame matrix of $\gamma$](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=167#L164)

### L169 Filling.basisScale_besselFrame

The nonfinal frame vectors are the $e_a$, with scales given by the hyperbolic part of the definition. For the last vector $z$, the exponent $o-o=0$ gives the scale $s_{v,o}=1/\sqrt N$. Thus the common scale formula is $s_{v,a}$ throughout the frame. [Lean source · One scale formula for every frame coordinate](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=170#L169)

### L172 Filling.coe_kappa

The embedding $\Phi_v$ takes the field involution to complex conjugation. Thus $\overline{\Phi_v(\varpi)}=\Phi_v(\bar\varpi)=-\Phi_v(\varpi)$. The denominator $2\pi i$ also changes sign under conjugation, and $g$ is real. The quotient is fixed by conjugation and hence equals the complex image of its real part. [Lean source · The quotient is invariant under conjugation](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=173#L172)

### L175 Filling.kappa_ne_zero

The product $g$ of two primes is nonzero. We also have $\Phi_v(\varpi)\ne0$ and $2\pi i\ne0$. The previous complex expression gives $\kappa_v\ne0$. [Lean source · Every factor is nonzero](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=175#L175)

### L177 Filling.frameScaleSq_pos

The prime $N$ is positive, so $N>0$. Since $\kappa_v\ne0$, the power $\kappa_v^{o-a}$ is nonzero and has strictly positive square. Hence $s_{v,a}^2>0$. [Lean source · Divide a positive square by a positive number](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=177#L177)

### L179 Filling.frameScaleProd_pos

Every factor of $P$ is a nonnegative integer power of a strictly positive real number. Thus $P>0$. [Lean source · Positivity of the two finite products](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=179#L179)

### L181 Filling.basisScale_ne_zero

Every basis scale is one of $1$, $s_{v,a}$, and $s_{v,a}^{-1}$. Since $\kappa_v\ne0$ and $\sqrt N>0$, all three types are nonzero. [Lean source · Nonvanishing in each basis block](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=181#L181)

### L185 Filling.basisScaleGL

Put the nonzero scales on the diagonal to obtain the invertible matrix $D_v$. [Lean source · Invertible diagonal change of basis](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=185#L183)

### L187 Filling.gram_basisScaleGL

In $D_v^*J_ND_v$ each hyperbolic pairing is multiplied by $s_{v,a}s_{v,a}^{-1}=1$. The identity block on $X_0$ stays the same, and the diagonal entry at $z$ becomes $(-N)N^{-1}=-1$. The zero entries remain zero. Hence $D_v^*J_ND_v=J_1$. [Lean source · Compare entries in the rescaled Gram matrix](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=188#L187)

## Images in the completions and the amplitude parameters

### L192 Filling.latBasis

Let $L$ be the invertible finite-adelic change of basis with the lattice basis vectors as its columns in standard coordinates. The vector replacing $x_{k_0}$ is $x_{k_0}/\bar\pi+z/N$. [Explicit construction of the lattice basis matrix](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l33-bessellatticebasis) · [Lean source · Substitute the filling data $S$](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=192#L190)

### L196 Filling.toLatBasis

We have $L^*J_NL=J_{\mathrm{lat}}$. If $A^*J_NA=J_N$, then $(L^{-1}AL)^*J_{\mathrm{lat}}(L^{-1}AL)=J_{\mathrm{lat}}$. The inverse map back to the standard basis is $B\mapsto LBL^{-1}$. These maps are a group isomorphism between the two finite-adelic realizations. [Lemma · The lattice-basis Gram matrix](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l45-gram_bessellatticebasis) · [Lean source · The group isomorphism from the lattice change of basis](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=197#L194)

### L201 Filling.ratToAdelic

Embed each matrix entry diagonally by $E\hookrightarrow\mathbb A_E$. The standard Gram matrix identity shows that the unitary equation is preserved, so this defines a group homomorphism. [Lean source · Rational points as adelic points](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=201#L199)

### L205 Filling.adelicToInf

For each infinite place $v$ take the component $A_v$ at $v$ and write it as $D_v^{-1}A_vD_v$ in the new basis. Since $D_v^*J_ND_v=J_1$, the resulting matrix belongs to $G_1$. The product of these homomorphisms is the map to the infinite places. [Lean source · Take one component and conjugate by $D_v$](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=206#L203)

### L210 Filling.adelicToFin

Take the finite-adelic matrix and use $L$ to express it in lattice coordinates. Each operation is a homomorphism, so their composition is a homomorphism. [Lean source · Take the finite component and pass to the lattice basis](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=211#L208)

### L215 Filling.ratToInf

The image of $\gamma\in G(E)$ at infinity is $\gamma_\infty=(D_v^{-1}\Phi_v(\gamma)D_v)_v$. [Lean source · Tuple of infinite components of a rational point](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=215#L213)

### L219 Filling.ratToFin

The image $\gamma_{\mathrm{fin}}$ of $\gamma\in G(E)$ is its finite-adelic matrix written in the lattice basis. [Lean source · Finite lattice matrix of a rational point](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=219#L217)

### L223 Filling.inclHFin

Embed $U(X_0)(\mathbb A_f)$ into $G(\mathbb A_f)$ by acting as the identity on the orthogonal complement of $X_0$. Then change to the lattice basis to get a homomorphism into $G_{\mathrm{fin}}$. [Lean source · Finite-place embedding of the middle unitary group](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=223#L221)

### L225 A finite enumeration of the column double cosets

The finite-level assumption makes the class set $\mathcal C$ finite. Choosing a finite enumeration permits sums over the column classes and gives their cardinality. [Definition · The finiteness field for a level](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l36-hasfinitetype) · [Lean source · Choose an enumeration from finiteness](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=225#L225)

### L229 Filling.h

For a class $c\in\mathcal C$ choose a double coset representative and send it to $G_{\mathrm{fin}}$ by the embedding of the middle unitary group. Denote its image by $h_c$. [Lean source · Image of a class representative in the ambient group](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=229#L227)

### L233 Filling.termPosition

Define the finite relative position of $\gamma$ for column classes $c,c'$ by $h_c^{-1}\gamma_{\mathrm{fin}}h_{c'}$. [Lean source · The relative position](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=233#L231)

### L237 Filling.termsOver

For $(c,s,c')$ take the rational points $\gamma$ whose finite relative position belongs to $K$ and has image $s$ under $K\to G_q$. [Lean source · The fiber over a specified residue](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=237#L235)

### L240 Filling.classUnip

Take the elements of $\mathcal U(E)$ satisfying $h_c^{-1}u_{\mathrm{fin}}h_c\in K(g)$ to obtain the rational unipotent group $\mathcal U_c(g)$. [Lean source · The rational unipotent part of the conjugate principal level](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=241#L239)

### L244 Filling.classUnip₀

The group $\mathcal U^0_c(g)=\mathcal U_c(g)\cap\mathcal U_0$ is the subgroup fixing every frame vector. [Lean source · Intersect with the frame-fixing subgroup](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=244#L243)

### L247 Filling.boxSize

The frame box has radius $b^{2n^2}$. When the partition function is nonzero and a place satisfies the cutoff, all vectors $y_v^{-1}f_a$ at that place must have norm at most this radius. [Definition of the frame box](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l36-framebox) · [Lean source · Radius of the box](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=247#L246)

### L252 Filling.IsBoxPartition

A box partition function $\omega$ is measurable, takes values in $[0,1]$, and is invariant under left translation at infinity by $\mathcal U_0$ and $\mathcal H$. If $\omega(y)\ne0$ and the cutoff holds at $v$, then $y_v$ lies in the frame box. Finally, if a nonnegative weight $a$ sums to $1$ on each coset $\mathcal U_c^0(g)\gamma$, then

$$
\sum_{\gamma\in\mathcal U_c(g)} a(\gamma)\omega(\gamma_\infty y)=1
$$

holds for each $y$. [Lean source · Measurability, support, invariance, and the sum identity](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=255#L249)

### L259 Filling.besselFn

For $i=(i_v)_v\in I$, the global Bessel coordinate is $W_i(y)=\prod_vW_{v,i_v}(y_v)$. The parameter selects the full or truncated version. [Lean source · Multiply the local coordinates](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=259#L257)

### L263 Filling.besselKernel

The kernel is the tensor with coordinate $W_i(y)\overline{W_j(\gamma_\infty^{-1}y)}$ at $(i,j)\in I\times I$, equipped with the finite-dimensional Euclidean norm. [Lean source · The two factors of the Bessel kernel](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=264#L261)

### L268 Filling.columnDim

A column index consists of a class $c$ and a Bessel coordinate $i$. Hence the column-space dimension is $D_c=|\mathcal C|\,|I|$. [Lean source · Product of the two finite cardinalities](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=268#L266)

### L271 Filling.besselDegree

The global Bessel degree $d_{\mathrm B}$ is the product of the degrees $d_v$ at the infinite places. [Lean source · Product of the degrees](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=271#L270)

### L273 Filling.besselDegree_pos

Each Bessel system gives $d_v>0$. The finite product satisfies $d_{\mathrm B}>0$. [Lean source · Multiply the positive local degrees](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=273#L273)

### L276 Filling.mainEnergy

Let $M_r$ be the mass in rank $r$. The main energy is $D_c^2/(d_{\mathrm B}M_r)$. [Lean source · The main energy](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=276#L275)

### L280 Filling.unipOrder

Put $Q_{\mathcal U}=g^{fo(2k+2o+1)}$. The local measure computations along the unipotent levels identify this with the order of the reduction of the integral unipotent group. [Lean source · Formula for the unipotent order](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=280#L278) · [Proof · Reciprocal of the local unipotent mass](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l249-isfillinglevelg_pow_mul_unipotentmass)

### L284 Filling.packetConst

Let $\overline{\mathcal S}$ be the finite reduction of the Bessel subgroup. The packet constant is $a_* = |\overline{\mathcal S}|\, Q_{\mathcal U}\,|\mathcal C|\,c_*$. [Lean source · The four factors of the packet constant](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=284#L282)

### L289 Filling.besselEnergy

The Bessel energy is $|\overline{\mathcal S}|D_c$. [Lean source · The Bessel energy](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=289#L286)

### L292 Filling.tailScale

The tail estimates use the scale $\tau=b^{kf/4}$. [Lean source · The tail scale](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=292#L291)

### L296 Filling.codimFactor

The factor in the codimension estimate is $2\tau^2(b/g)^{kf}=2\tau^6/g^{kf}$, using $\tau^4=b^{kf}$. [Lean source · The codimension factor](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=296#L294)

### L301 Filling.IsAdmissible

Admissibility requires that $K_c$ be the preimage of $K(g)$ in $U(X_0)(\mathbb A_f)$ and that $K\to G_q$ be surjective. It also bounds the generator of the different, $\kappa_v$, $N$, the number of coordinate tuples, and the relative index of the integral level. The other inequalities control the band product by the inverse Bessel degree, relate the main energy and Bessel energy in both directions, bound the codimension factor by one, and bound the packet constant in terms of the energy, degree, volumes, and scales. [Lean source · All admissibility hypotheses](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=318#L298) · [Proof · The constructed data satisfy admissibility](/proof/notes?file=src%2FNew%2FFilling%2FFillingAdmissible.lean#l40-填充数据满足-isadmissible)

## Matrix entries under basis changes and existence of cutoffs

### L320 Filling.adelicToInf_apply

Let $d_{v,i}$ be diagonal entry $i$ of $D_v$. In $D_v^{-1}\gamma_vD_v$, left multiplication divides its row by $d_{v,i}$ and right multiplication multiplies its column by $d_{v,j}$. Entry $(i,j)$ is therefore $(\gamma_v)_{ij}d_{v,j}/d_{v,i}$. [Lean source · Entrywise formula for diagonal multiplication](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=321#L320)

### L323 Filling.ratToInf_apply

Entry $(i,j)$ of the rational point's component at $v$ is $\Phi_v(\gamma_{ij})$. Substitute in the preceding formula to get $\Phi_v(\gamma_{ij})d_{v,j}/d_{v,i}$. [Lean source · Specialize to a diagonally embedded rational matrix](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=324#L323)

### L326 Filling.coe_ratToFin

Write $\gamma_f$ for the standard-basis matrix obtained by embedding the entries of $\gamma$ in the finite adèles. The finite-place map first takes $\gamma_f$ and then changes basis to $L^{-1}\gamma_f L$. [Lean source · Expand the finite-place homomorphism](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=326#L326)

### L328 The rational unitary group is countable

Since $E$ is finite dimensional over $\mathbb Q$, it is countable. Matrices of any fixed finite size over it are also countable. Taking the underlying matrix injects $G(E)$ into this set. [Lean source · The underlying-matrix map is injective](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=328#L328)

### L332 Filling.finite_classUnip_inter_compact

Choose a finite family of indices $j\mapsto i_j$ and a compact set $C$ in the space of infinite-place submatrices. For $u\in\mathcal U_c(g)$ put $A=Lh_c$. The standard-basis matrix at the finite places is $A k A^{-1}$, where $k=h_c^{-1}u_{\mathrm{fin}}h_c\in K(g)\subset \mathrm{GL}_r(\widehat{\mathcal O}_E)$. If the infinite-place submatrix $x$ lies in $C$, the adelic image of the field entry $u_{i_j i_l}$ is

$$
\left(\left(x_{v,jl}\frac{d_{v,i_j}}{d_{v,i_l}}\right)_v,\ (A k A^{-1})_{i_j i_l}\right).
$$

[Lean source · Recover the original entries from the finite congruence and the scales at infinity](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=339#L332)

For fixed $j,l$, the pair above belongs to a continuous image of the compact space $C\times\mathrm{GL}_r(\widehat{\mathcal O}_E)$. The diagonal image of $E$ is a lattice in the adèles, so this compact set contains only finitely many possible field entries. The finite number of index pairs gives finitely many tuples and hence finitely many possible infinite-place submatrices. [Lemma · The rational points form a lattice in the adèles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l108-iscovolonelattice_ratadeles) · [Lemma · A compact set meets a lattice in a finite set](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l119-iscovolonelatticefinite_preimage) · [Lean source · Take the finite product over submatrix entries](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=339#L332)

### L343 Filling.exists_cutoff_classUnip

Let $H\le\mathcal U_c(g)$ and let $\Gamma$ be its image at infinity. Apply the preceding assertion to all matrix entries. A compact set has compact underlying matrices, which uniquely determine the corresponding unitary elements. Hence every compact set meets $\Gamma$ in a finite set. In the locally compact Hausdorff group each point of $\Gamma$ has a compact neighborhood, from which the finitely many other points of $\Gamma$ can be removed. This proves discreteness of $\Gamma$. [Lean source · Apply compact intersection finiteness to the whole matrix](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=349#L343)

The cutoff theorem for a discrete subgroup with counting measure gives a measurable $\beta:G_\infty\to[0,\infty]$ with nonnegative integral $\int_\Gamma\beta(uy)\,d\#(u)=1$. The map from the rational group to the infinite places is injective since the field embeddings are injective and the basis changes invertible. Hence $H\to\Gamma$ is a bijection. Write the integral as a sum and reindex along this bijection to get $\sum_{u\in H}\beta(u_\infty y)=1$ for each $y$. [Proof · Counting cutoff for a discrete subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l82-hascutoff_count) · [Lean source · Express the counting integral as a sum over the rational subgroup](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=352#L350)

[Lean source](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=352#L343)

### L356 Filling.classCutoff

Multiply the counting cutoff for $\mathcal U_c^0(g)$ by the chosen box partition function for the class to obtain $\beta_c$. The definition selects the box partition by a choice operator. Existence of a valid box partition gives the properties of that choice. [Lean source · Product of the counting cutoff and the box partition](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=357#L354)

### L361 Filling.amplitude

Convert $\beta_c(y)\beta_{c'}(\gamma_\infty^{-1}y)$ to a real scalar, multiply the Bessel kernel by it, and integrate over the infinite-place group. The result is the vector amplitude $A_{c,c'}(\gamma)$. [Lean source · The Bochner integral defining the amplitude](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=362#L359)

### L366 Filling.amplitudeAbs

Replace the Bessel kernel by its extended nonnegative norm and use the nonnegative integral to obtain $A_{c,c'}^{\mathrm{abs}}(\gamma)$. Its finiteness gives the absolute integrability bound. [Lean source · Absolute integral of the amplitude](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=367#L364)

### L370 Filling.amplitudeSum

Sum over the terms of $T$ lying over $(c,s,c')$ to get $A_T(c,s,c')$. [Lean source · Sum over the given term set](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=370#L369) · [Proof · Summability of the amplitudes](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l110-summable_amplitude)

### L372 Filling.abs_kappa_eq

Take complex norms in $\kappa_v=g\Phi_v(\varpi)/(2\pi i)$. Using $g>0$, $\pi>0$, and $|i|=1$ gives $|\kappa_v|=g|\Phi_v(\varpi)|/(2\pi)$. [Lean source · Take complex norms and simplify](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=373#L372)

### L375 Filling.realFrameGram_ratToInf

After normalization the form is $J_1=D_v^*\Phi_v(J_N)D_v$ and the matrix is $\widetilde\gamma_v=D_v^{-1}\Phi_v(\gamma)D_v$. Thus

$$
J_1\widetilde\gamma_v=D_v^*\Phi_v(J_N\gamma)D_v.
$$

Take the frame row and column entries and use that $s_{v,a}$ is real to get $Z_v(\widetilde\gamma_v)_{ab}=s_{v,a}s_{v,b}\Phi_v(Z(\gamma)_{ab})$. Here $s_{v,a}s_{v,b}=\kappa_v^{o-a}\kappa_v^{o-b}/N$. [Lean source · Change of basis for the frame pairings at infinity](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=377#L375)

### L379 Filling.det_submatrix_realFrameGram_ratToInf

Choose rows and columns using the same map $e$ from a finite index set. The preceding identity gives the matrix $D_e\Phi_v(Z(\gamma)[e,e])D_e$, where $D_e$ has diagonal entries $s_{v,e(a)}$. Take determinants and commute the embedding with the determinant to obtain

$$
\det Z_v(\widetilde\gamma_v)[e,e]=
\left(\prod_a s_{v,e(a)}^2\right)\Phi_v\!\left(\det Z(\gamma)[e,e]\right).
$$

This works for any index map since the entrywise scaling identity holds even for repeated indices. [Lean source · Pull out the row and column scales in the determinant](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=382#L379)

### L384 Filling.unipCovolume_pos

The factors $g,N,V_f,\Delta_E$ are strictly positive. Their powers, products, quotients, and roots in the definition of $\nu$ are strictly positive. Since $P>0$, dividing by $P$ gives $\nu>0$. [Lean source · Every covolume factor is positive](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=384#L384)

## The unipotent character and sets of terms

### L387 Filling.gIdele

The nonzero rational integer $g$ is a unit in $E$. Its image in the finite adèles is the finite idèle of $g$. [Lean source · Finite-place image of a nonzero scalar as a unit](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=387#L386)

### L391 Filling.unipotentChar

Write $\sigma(u)$ for the sum immediately above the diagonal in the frame block. The unipotent character has value $\psi_f(-\sigma(u)/(g\varpi))$. [Lean source · Finite character on the simple-root coordinates](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=391#L389)

### L395 Filling.Agrees

A residue $s$ satisfies $\mathrm{Agrees}$ if for any integral unipotents $u,u'$, the equality $\bar u\,s=s\,\bar u'$ implies that their unipotent character values agree. Bars here mean finite-place reduction. [Lean source · Character agreement for intertwining residues](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=396#L393)

### L400 Filling.IsStable

A term set $T$ is stable if for every $u,u'\in\mathcal U(E)$, membership $\gamma\in T$ is equivalent to $u^{-1}\gamma u'\in T$. [Lean source · Stability under left and right unipotent actions](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=400#L398)

### L404 Filling.termsOfLink

For a specified subspace $\Lambda$, keep the terms with nonzero discriminant $\mathfrak g(\gamma)\ne0$ and $\operatorname{link}(\gamma)=\Lambda$. [Lean source · The term set of a specified link](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=404#L402) · [Proof · Recover the middle block from the link in the big cell](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l96-fillinglink_big_cell_eq_iff)
