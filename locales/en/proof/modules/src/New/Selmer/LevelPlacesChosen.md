# Chosen places and one-dimensional characters for Galois representations

### L17 Fixed embedding of the CM field

The field $E$ of the data already embeds into the cyclotomic field of the specified conductor. Compose with the inclusion of that cyclotomic field into the algebraic closure $\Omega$ to fix an embedding $E\hookrightarrow\Omega$ and hence the required algebra structure. [Lean source · Instance from the chosen embedding](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=18#L16)

### L20 Data.algebraMap_mem_cycloField

The fixed embedding factors through the cyclotomic subfield of conductor $\mathrm{cycloConductor}$, so the image of every $x\in E$ belongs to that subfield. [Fixed embedding of the CM field](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l17-cm-%E5%9F%9F%E7%9A%84%E5%9B%BA%E5%AE%9A%E5%B5%8C%E5%85%A5) · [Lean source · Image of the coefficient field](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=21#L20)

### L25 AbsGal

Using the embedding fixed at line 17, the absolute Galois group is the group of field automorphisms of $\Omega$ fixing $E$. [Lean source · Definition of the absolute Galois group](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=25#L23)

### L28 placesAboveG

Take the finite places whose underlying prime ideal contains $g_0$ or $g_1$. These are exactly the places above one of the two chosen rational primes. [Lean source · Definition of the places above the chosen primes](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=28#L27)

### L32 badPlaces

The bad places are the finite places whose prime ideals contain the nonzero integer $\ell g_0g_1N$. A nonzero principal ideal has only finitely many prime divisors, so these places form a finite set. [Lean source · Definition of the bad-place set](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=32#L30)

### L34 placesDividing_union_subset_badPlaces

If a place divides $\ell$, its prime ideal contains $\ell$ and therefore contains $\ell g_0g_1N$. For a place above $g_0$ or $g_1$, apply the same argument to that factor. The union of these sets is thus contained in the bad-place set from line 32. [Lean source · Inclusion in the bad-place set](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=36#L34)

### L40 star_mem_placesAboveG

Complex conjugation fixes the rational integers $g_0,g_1$. The conjugate prime ideal contains one of them exactly when the original ideal does. This gives the asserted invariance. [Lean source · The place condition is invariant under conjugation](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=41#L40)

### L44 norm_natCast_le_norm_sub_of_pow_eq_one

Suppose $x^N=y^N=1$ and $x\ne y$. We claim $\|N\|_\ell\le\|x-y\|_\ell$. If $N=0$, the left side is zero. For $N>0$, both roots have norm one. Put $u=x/y$, so $\|x-y\|_\ell=\|u-1\|_\ell$. Assume for contradiction that $\|u-1\|_\ell<\|N\|_\ell$. In the expansion

$$
\frac{u^N-1}{u-1}
=N+\sum_{i=2}^N\binom Ni (u-1)^{i-1}
$$

each higher term has norm strictly less than $\|N\|_\ell$ because the binomial coefficients are integral and $\|N\|_\ell\le1$. By the ultrametric inequality the sum has nonzero norm. But $u^N=1$ and $u\ne1$ make the left side zero, a contradiction. [Lean source · The local valuation lemma for close roots of unity](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=46#L43)

### L48 continuous_cycInv

The cyclotomic character is continuous and takes values in the group of units. Both inversion on the unit group and the underlying map from units to the coefficient field are continuous. Their composition gives the continuity of the inverse cyclotomic character. [Lean source · Composition of continuous maps](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source#L48)

[Lean source](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=49#L48)

### L51 cycInv_eq_of_isFrob

At a place of residue characteristic different from $\ell$, the cyclotomic character of geometric Frobenius is the inverse of the residue-field cardinality. Map that formula into the coefficient field and invert it to obtain $\mathrm{cycInv}(\operatorname{Frob}_w)=q_w$. [Cyclotomic character of Frobenius](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l110-isfrobcycchar_eq) · [Lean source · Inverting the cyclotomic character value](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=53#L51)

### L59 Data.TameChar.invAvatar

Invert the tame character $\vartheta$, which still has weight zero. Set both parameters to zero in the construction of its base-changed algebraic Hecke character and take the $\ell$-adic avatar, viewing the unit values in the $p$-adic coefficient field. [Lean source · Definition of the inverse avatar](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=60#L57)

### L64 avatar_conjGal_mul

Let $a$ have the prescribed weight and tame part, and let $\mu$ be the $\ell$-adic avatar of $\mathrm{bc}(a)\upsilon^{-k}|\cdot|^{j-k/2}$. Compute first at Frobenius elements away from $\ell$, the tame support, and its conjugate. The conjugate Galois element lies over the conjugate place. Write each avatar value as the algebraic Hecke character evaluated at the corresponding uniformizer, and use the conjugation law of $a$ to combine the base-character factors. Insert the product of the $\upsilon$ values on conjugate uniformizers and the absolute-value twist. The inverse cyclotomic formula converts the residue-field cardinality, giving $\mu(g^c)\mu(g)=\mathrm{cyc}(g)^{2j-k}$. Both sides are continuous and the Frobenius set used for the calculation is dense, so the identity holds on the entire Galois group. [Frobenius formula for the inverse cyclotomic character](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l51-cycinv_eq_of_isfrob) · [Lean source · Frobenius calculation and extension by density](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=73#L62)

### L78 isLabelledAt_avatar

Suppose $w$ is split, $A$ lies above $w$, and the tame part of $a$ is trivial at the conjugate place. Let $T$ be the faithful multiplicative character of the residue field and let $x_{\psi_w}$ be the residue-field unit named by the tame character $\psi_w$. For an inertia element $s$ of tame exponent $a_0$, take a local unit $u$ with the corresponding Artin image. Local compatibility for the one-dimensional avatar identifies $\mu(s)$ with the image of $\psi_w(\bar u)$ in the $\ell$-adic coefficient field, since the conjugate tame part and the other unramified factors are trivial on units. The tame-exponent formula gives $\psi_w(\bar u)=T(x_{\psi_w})^{a_0}$. Thus the residue-field label $X-x_{\psi_w}$ supplies the annihilating polynomial $X-\iota_\ell(T(x_{\psi_w})^{a_0})$ for $s$, as required by $\mathrm{IsLabelledAt}$. [Local compatibility for the one-dimensional avatar](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FAvatarCompatibility.lean#l162-avatarcompatat_of_stablyunram) · [Character-name formula for the tame exponent](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l36-istameexponentpow_apply_charname) · [Lean source · Applying local compatibility to the label](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=84#L75)

### L86 isChosen_chosenPlace

If $L$ is the level-place family of the data and $\vartheta$, its chosen-place component comes from the chosen places of the data. Each lies above one of $g_0,g_1$. The tame support $Q$ is disjoint from those places, so the tame part of $\vartheta$ there has value $1$. [Lean source · Chosen level places lie outside the tame support](/?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean&view=source&end=89#L86)
