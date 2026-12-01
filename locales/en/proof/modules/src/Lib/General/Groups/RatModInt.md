# Rationals modulo integers and characters of finite groups

### L12 Continuous.of_isOpen_ker

The open kernel is a neighborhood of the identity, and $f$ is constantly $1$ there. It is therefore continuous at the identity. Continuity everywhere follows by translating in the source group and multiplying on the left by the image of the translating element in the target monoid. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=13#L12)

### L15 QZ.isAddTorsion

Choose a rational representative for any class. Writing the representative as an integer over a positive denominator shows that multiplying the class by that denominator gives zero. Thus every class has finite additive order. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=16#L15)

### L18 QZ.addOrderOf_mk_inv

For $n>0$, the class $1/n+\mathbb Z$ has additive order $n$ by `addOrderOf_period_div` for period $1$. Indeed, its multiple by an integer lies in the zero class exactly when that integer is divisible by the denominator. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=19#L18)

### L23 QZ.expUnit

Send the rational class to $\mathbb R/\mathbb Z$, then use the circle exponential homomorphism and regard the result as a unit in $\mathbb C^\times$. These maps are homomorphisms with the indicated additive or multiplicative group laws. On a representative $x$, their composite is $e^{2\pi ix}$. [Lean source · definition](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=24#L23)

### L26 QZ.expUnit_eq_one_iff

Take a rational representative $x$. By `Complex.exp_eq_one_iff`, $e^{2\pi ix}=1$ exactly when $x$ is an integer. This means that the additive class is zero, or equivalently that the same element in multiplicative notation is $1$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=27#L26)

### L31 QZ.exists_extend

The kernel inclusion lets $u$ descend to $A/\ker f$. The map induced by $f$ embeds that quotient into $B$. Since the target is a divisible abelian group, the Baer extension property extends the descended map to all of $B$. Evaluating the extension identity on the class of $a$ gives $v(f(a))=u(a)$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=33#L31)

### L35 QZ.eq_zero_of_forall_hom_eq_zero

Apply `CharacterModule.eq_zero_of_character_apply`, which says that additive characters into $\mathbb Q/\mathbb Z$ separate elements. If all the characters vanish on $a$, this gives $a=0$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=36#L35)

### L40 QZ.ofZMod

For nonzero modulus, define an additive homomorphism from the integers by sending $1$ to $1/n+\mathbb Z$. Its $n$-fold multiple is zero, so it descends by the universal property of $\mathbb Z/n\mathbb Z$. [Lean source · definition](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=41#L40)

### L43 QZ.ofZMod_apply

Use the standard integer representative $b.\mathrm{val}$ of $b$. By the descent in L40, its image is this integer times the class of $1/n$, namely $b.\mathrm{val}/n+\mathbb Z$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source#L43)

### L45 QZ.ofZMod_injective

By L18 the image of the generator has order exactly $n$, so the map from the integers has kernel precisely $n\mathbb Z$. Taking the quotient by that kernel proves injectivity of the map in L40. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=46#L45)

### L48 QZ.exists_ofZMod

If $na=0$, then by `AddCircle.nsmul_eq_zero_iff` the class $a$ has a representative of the form $k/n$, which can be chosen with $0\le k<n$. Use the class of $k$ modulo $n$. By L43 it maps to $a$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=49#L48)

### L51 QZ.bijective_ofZMod_comp

Suppose every element of $A$ is killed by a nonzero natural number $n$. Postcomposition with the map in L40 is injective on homomorphisms because the map is pointwise cancellable by L45. Given an additive homomorphism $f:A\to\mathbb Q/\mathbb Z$, we have $nf(a)=f(na)=0$. By L48 each $f(a)$ has a preimage under the map in L40, unique by L45. Send $a$ to this preimage. The identities for zero and addition hold after applying the map in L40, and its injectivity gives them for the preimages. This defines the required additive homomorphism. [Lifting a class killed by the modulus](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean#l48-qzexists_ofzmod) · [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=53#L51)

### L59 card_hom_QZ

Let $n$ be the exponent of the finite abelian group $A$, so every element is killed by $n$. By L51, homomorphisms into $\mathbb Q/\mathbb Z$ correspond bijectively to homomorphisms into $\mathbb Z/n\mathbb Z$. Express the latter in multiplicative notation as homomorphisms into a cyclic group of order $n$. Since the target is cyclic with an element of order $n$, which is the source exponent, it satisfies the hypotheses of `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity`. The count is therefore $|A|$. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source&end=63#L59)

### L65 Typeclass instance

By L59 the natural cardinality of the homomorphism space is the cardinality of the finite group $A$. A group contains the identity, so the latter is nonzero. Apply `finite_of_card_ne_zero` to obtain finiteness of the homomorphism space. [Lean source · proof](/?file=src%2FLib%2FGeneral%2FGroups%2FRatModInt.lean&view=source#L65)
