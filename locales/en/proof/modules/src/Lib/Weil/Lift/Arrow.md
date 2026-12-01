# Theta lifts between fixed automorphic types and their adjoints

Write $K$ for the theta kernel from $S$ to $T$, $\phi$ for its datum, $L_\phi$ for the lift, and $D_\phi$ for the lift with the groups interchanged. Denote the source form type by $e$ and the target type by $e'$. [The definition of the theta lift](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean)

### L19 formLift

Choose linear left inverses to the inclusions of the rapidly decreasing functions on $S$ and of forms of type $e'$ on $T$ into their respective spaces of all functions. Apply the first left inverse to the input form of type $e$, apply the bilinear integral lift, and then use the second left inverse to obtain a form of type $e'$. This defines a bilinear map on the declared spaces. When the input and the integral lift belong to the corresponding subspaces, the left inverses recover their subspace values. [Lean source · Composing the integral lift with the chosen left inverses](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=21#L17)

### L25 IsArrow

For fixed $\phi$, require every type $e$ form $y$ to be rapidly decreasing and require the integral lift $L_\phi y$ to have type $e'$. These conditions ensure that the bilinear map evaluates to the actual integral lift on these inputs. [Lean source · Rapid decrease and the target form type](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source#L25)

### L31 conjForm

For $e'=\bar e$, pointwise complex conjugation sends a form of type $e$ to a form of type $e'$. On functions it is conjugate-linear over the complex numbers, and the rule for conjugating form types lets it restrict to a conjugate-linear map between the two form spaces. [Lean source · Restricting conjugation to forms](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=32#L29)

### L34 coe_conjForm

The underlying function of the restricted map is pointwise conjugation, with value $\overline{y(g)}$ at a point. The type condition is supplied by the restriction, so the equality of functions is definitional. [Lean source · Underlying function of the restricted map](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source#L34)

### L41 IsEdge.isArrow

Let the archimedean vector $\Phi$ determine an edge in both directions and let $f$ lie in the finite part of the Weil datum. Choose finite open subgroups $K_0,L_0$ fixing $f$ under the respective factors. The global Weil action on a pure tensor separates into its archimedean and finite actions. For the datum $\Phi\otimes f$, right invariance under $L_0$ supplies the level of the forward lift and right invariance under $K_0$ supplies the level of the swapped lift. [Open subgroups fixing a vector of the finite part](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FDatumLevel.lean#l12-exists_level_pairweil) · [Lean source · Levels of the two integral lifts](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=48#L41)

For the forward half-edge the source satisfies the cuspidal-kernel condition of order zero, giving rapid decrease of all forms of type $e$. Its lift theorem then gives type $e'$ for the lift with the prescribed level. Apply the swapped half-edge with conjugate types $\bar e'$ and $\bar e$, with input on $T$ and lift on $S$. This supplies the arrow conditions in both directions. [Conditions for an edge and its two half-edges](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FEdge.lean#l39-isedge) · [Lean source · Type preservation at the levels in both directions](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=48#L44)

### L55 IsArrow.eq_formLift_of_coe_eq

The arrow hypothesis puts the underlying function of every form $y$ of type $e$ in the rapidly decreasing subspace. The first left inverse therefore recovers $y$ as an element of that subspace. If the integral lift with another datum $\phi'$ equals the underlying function of a form $z$ of type $e'$, the second left inverse recovers $z$. Thus $z=\operatorname{formLift}(\phi',y)$. [Lean source · Applying the two left-inverse identities](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=57#L55)

### L63 IsArrow.coe_formLift

For an arrow datum $\phi$, attach the supplied proof of type $e'$ to the actual integral lift to obtain $z$. The preceding lemma now identifies that form with the bilinear lift, whose underlying function is therefore $L_\phi y$. [Lean source · Using the type of the integral lift](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=64#L61)

### L68 IsArrow.formRep_formLift

Let $k,k'$ be elements of the source and target finite adelic groups, respectively. By equivariance of the integral, translating the target on the right is the same as lifting the form $y$ translated on the right by $k$, replacing $\phi$ by $\omega(k,k')\phi$. The translated target is of type $e'$ and the translated source remains of type $e$. Use L55 to turn equality of the underlying functions into equality in the target form space. [Equivariance of the lift under both groups](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l73-thetakernellift_equivariant) · [Lean source · Equality in the space of forms](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=70#L66)

### L72 IsArrow.formRep_formLift_of_eq_smul

If $\omega(k,k')\phi=c\phi'$, substitute this in the equivariance formula. The map $\operatorname{formLift}$ is complex linear in the datum, so move $c$ outside the lift. The target right translate is $c$ times the lift with datum $\phi'$ of the right-translated source form. [Lean source · Pulling the scalar out of the lift](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=74#L72)

### L80 IsArrow.integral_mul_formLift_swap

If the same datum is an arrow in both the forward and swapped directions, the inputs $y,z$ are rapidly decreasing and the two form lifts equal the actual integrals. The double integral of the kernel against the two forms is integrable. By Fubini, interchanging the integrals over source and target gives

$$
\int_{[T]} z(g)L_\phi y(g)\,dg=\int_{[S]}y(g)D_\phi z(g)\,dg.
$$

[Interchanging the integrals for lift and descent](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l117-thetakernelintegral_lift_eq_integral_descent) · [Lean source · Using the rapidly decreasing inputs](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=82#L78)

### L87 IsArrow.inner_formLift_adjoint

If the types in the swapped direction are the conjugate types, substitute $z=\bar x$ in the integral identity for the product of forms. The Petersson inner product is conjugate-linear in its first variable. Taking complex conjugates of both sides gives

$$
\langle L_\phi y,x\rangle_{[T]}
=\langle y,\overline{D_\phi\bar x}\rangle_{[S]} .
$$

The first conjugation puts the input $x$ in the required source type for descent, and the second conjugation puts its descended form in the original source type. The identity therefore gives the adjoint of the lift. [Lean source · Conjugation of the integrals in the Petersson pairing](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=89#L84)
