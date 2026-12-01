# Hermitian frames, unitary similitudes, and reflections

## Finite adelic frames and changes of basis

### L17 CMBase

The class `CMBase E` inherits the CM-type data, including a complex embedding $\Phi_w$ for each infinite place $w$. It requires at least two distinct infinite places and designates one of them as $v_0$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L17)

### L27 AdelicTorsion

The standard integral lattice $\widehat{\mathcal O}_E^n$ is closed under addition and scalar multiplication by $\mathcal O_E$. The quotient $\mathbb A_{E,f}^n/\widehat{\mathcal O}_E^n$ is thus an $\mathcal O_E$-module. For a finite coordinate index set, one nonzero rational integer clears the denominators of all finite adelic coordinates of each vector. It kills that vector's quotient class, so the quotient is a torsion module. [Clearing denominators in a finite family](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean source · The integral submodule and quotient module](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=28#L25)

### L35 IsFrameFor

Let $\beta_f$ be the entrywise image of $\beta$ under $E\to\mathbb A_{E,f}$. A frame $x$ for $\beta$ has a unit $\varepsilon$ in $\widehat{\mathbb Z}^{\times}$ for which $x^*\beta_f x$ is the image of $\varepsilon$ in $\mathbb A_{E,f}$ times the identity matrix. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L35)

### L39 IsScalarFrame

For rational $c$, a scalar frame requires $c>0$ and that $x$ be a frame for the scalar matrix $cI$ after sending $c$ into $E$. Thus the frame equation is $cx^*x=\varepsilon I$ with $\varepsilon$ coming from $\widehat{\mathbb Z}^{\times}$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L39)

### L43 IsFrameFor.mul_iff

Assume $x^*\beta x=\varepsilon I$, with $\varepsilon$ a unit in $\widehat{\mathbb Z}$. For an invertible finite adelic matrix $g$, we have

$$
(xg)^*(c\beta)(xg)=\varepsilon c\,g^*g .
$$

The left side is a profinite integer unit times $I$ exactly when $c\,g^*g$ is such a unit times $I$, because multiplication and division by $\varepsilon$ preserve the unit group. Thus $xg$ is a frame for $c\beta$ exactly when $g$ is a frame for $cI$. [Lean source · Using the original Gram identity and canceling the unit](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=46#L41)

### L52 abelianDim

Define $\operatorname{abelianDim}$ as the matrix index cardinality times the number of infinite places of $E$. For a CM field the latter is the degree of the maximal totally real subfield over the rationals. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L52)

### L56 GU

A unitary similitude is an invertible finite adelic matrix for which there is a positive rational $c$ with $c\,g^*g=\varepsilon I$, where $\varepsilon$ is a profinite integer unit. The identity has $c=\varepsilon=1$. If also $d\,h^*h=\delta I$, then $(h^{-1})^*h^{-1}=(d/\delta)I$, so

$$
\frac c d(gh^{-1})^*(gh^{-1})=(\varepsilon/\delta)I.
$$

Here $c/d>0$ and $\varepsilon/\delta$ is still a unit. The set therefore contains the identity and is closed under $gh^{-1}$, giving a subgroup. [Lean source · Verifying the subgroup conditions with positive rational scalars and units](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=58#L54)

### L62 GUPlus

Inside the similitude group, require all entries of the inverse matrix to be integral. The identity satisfies this condition. If $g^{-1},h^{-1}$ are integral, the entries of $(gh)^{-1}=h^{-1}g^{-1}$ are sums of products of integral elements. This defines a submonoid. The condition says that $g^{-1}$ maps the standard lattice into itself, or equivalently that the image lattice under $g$ contains the standard lattice. [Lean source · Intersecting the unitary similitudes with the integral-inverse condition](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=63#L60)

### L71 torsionClass

In $(\mathbb A_{E,f})^n$, the integral vectors $(\widehat O_E)^n$ form an $O_E$-submodule. Take the quotient map for it using `Submodule.mkQ`. This is $O_E$-linear and sends a finite adelic vector to its class modulo the integral vectors. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=72#L71)

### L74 The complex algebra structure at the distinguished place

The distinguished infinite place $v_0$ has representative embedding $\Phi_{v_0}:E\hookrightarrow\mathbb C$. Letting $E$ act via this homomorphism gives the $E$-algebra structure on $\mathbb C$. [Lean source · Constructing the algebra structure from the chosen complex embedding](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L74)

## Reflections and signed frames

### L77 toFinGL

Apply $E\to\mathbb A_{E,f}$ entrywise to the matrix and to its inverse. The ring homomorphism preserves products and identity matrices, so it preserves the two inverse identities as well as multiplication. This gives the stated group homomorphism. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=78#L77)

### L82 IsReflection

A reflection is specified by vectors $u,w$ with $w^{\mathsf T}u=2$ and $J=uw^{\mathsf T}-I$. This gives $Ju=u$, and $w^{\mathsf T}z=0$ implies $Jz=-z$. Since $w^{\mathsf T}u=2\ne0$, the line and the kernel are complementary. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L82)

### L86 IsSignedFrameFor

Require $x$ to be a frame for $\beta$, with a positivity condition at each infinite place. At a place other than the distinguished one, $\Phi_w(\beta)$ must be positive definite. At the distinguished place, require $\Phi_{v_0}(\beta)J$ to be positive definite. The definition uses one conditional to multiply on the right by $I$ or $J$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L86)

### L90 IsSignedFrame

A signed frame $x$ for $J$ requires a matrix $\beta$ over $E$ satisfying the frame identity and the positivity conditions at all infinite places in the previous definition. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L90)

### L94 ratConj

Apply $\Phi_{v_0}$ to $z$ entrywise to get an invertible complex matrix and let it conjugate $J$. The resulting matrix is $\Phi_{v_0}(z)J\Phi_{v_0}(z)^{-1}$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source#L94)

### L96 IsReflection.conj

Assume $J=uw^{\mathsf t}-I$ and $w^{\mathsf t}u=2$. For an invertible complex matrix $z$, we have $zJz^{-1}=(zu)(w^{\mathsf t}z^{-1})-I$ and $(w^{\mathsf t}z^{-1})(zu)=2$. Thus the conjugate has the required reflection form. [Lean source · Transforming the column and the row by opposite changes of basis](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=98#L96)

### L100 IsFrameFor.conj_iff

Associativity and the adjoint product rule give $x^*(z^*\beta z)x=(zx)^*\beta(zx)$. Either frame condition requires this common value to be a profinite integer unit times $I$. Thus $x$ is a frame for $z^*\beta z$ exactly when $zx$ is a frame for $\beta$. [Lean source · Associating the matrix products using the adjoint rule](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=101#L100)

### L105 IsSignedFrame.mul

Suppose $\beta$ witnesses the signed frame for $(x,J)$. Take an invertible matrix $z$ over the number field and a unitary similitude $g$ with $c\,g^*g=\delta I$ and $c>0$. Set $\beta'=c(z^{-1})^*\beta z^{-1}$. If $x^*\beta x=\varepsilon I$, then

$$
(zxg)^*\beta'(zxg)=\varepsilon\delta I ,
$$

Thus $zxg$ is a finite adelic frame for $\beta'$. At $w\ne v_0$, the new form is obtained by changing basis by $z^{-1}$ and scaling by the positive number $c$, preserving positive definiteness. At $v_0$, put $Z=\Phi_{v_0}(z)$ and $B=\Phi_{v_0}(\beta)$, and take $J'=ZJZ^{-1}$ as the new sign matrix. Then

$$
\Phi_{v_0}(\beta')J'=c(Z^{-1})^*(BJ)Z^{-1}.
$$

Since $BJ$ is positive definite, so is the right-hand side. This verifies the required sign conditions for the new frame. [Lean source · Transforming the finite frame and preserving positivity at every infinite place](/?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean&view=source&end=109#L103)
