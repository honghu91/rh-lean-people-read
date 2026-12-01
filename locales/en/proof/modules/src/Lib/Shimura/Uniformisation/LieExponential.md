# Theta translations on complex tori and the Lie exponential

### L18 Type class instance

Complex scalars act by multiplication, and real scalars act through the real inclusion into the complex numbers. These actions commute by commutativity of multiplication, giving the existing SMulCommClass instance. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L18)

### L20 Type class instance

Use the continuity of addition in the topological additive group of complex numbers. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L20)

### L23 coe_fourierChar_eq_exp

Expand Real.fourierChar_apply and commute the scalar factors in the exponent to obtain $\exp(2\pi it)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=24#L23)

### L27 FinComplexSpace

A finite-dimensional complex normed space has an additive commutative normed group structure, a compatible complex normed space structure, and finite generation as a complex module. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L27)

### L31 Type class instance

Use the usual norm and complex scalar action. The complex numbers have a one-element basis as a vector space over themselves. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L31)

### L33 Type class instance

On a finitely indexed function space use pointwise linear operations and the finite product norm. The finite bases of the coordinate spaces, included through their coordinates, generate the whole space. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L33)

### L37 RealComplexForm

Take a continuous real-linear map from $V$ to its continuous complex dual $V\to_{\mathrm{cont},\mathbb C}\mathbb C$. The resulting form is real-linear in its first argument and complex-linear in its second. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L37)

### L41 Type class instance

Give the product the product norm and coordinatewise scalar actions. The images of finite generating sets for the two factors under the respective coordinate inclusions generate the product. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L41)

### L44 abbrev

A full-rank lattice is an integer submodule with discrete induced topology that spans $V$ over the reals. IsZLattice supplies the spanning condition. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L44)

### L51 LatticeForm

Keep the integer submodule $L$ as a type parameter on the underlying RealComplexForm. The theta space and the dual lattice both read $L$ from that parameter. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L51)

### L54 RealComplexForm.pullForm

First apply $\phi$ to the first argument to get $B(\phi u,-)$. Precompose the resulting functional with $\phi$ on its input to get $B(\phi u,\phi v)$. For the first argument the complex-linear map is restricted to scalars $\mathbb R$ before composition. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=55#L54)

### L59 RealComplexForm.thetaSpace

Take the subspace of entire functions that satisfy the translation law. The zero function satisfies it. If $f,g$ satisfy it, their linear combinations are still entire. Translating each summand multiplies it by the same factor $\chi(l)\exp(B(l,z)+B(l,l)/2)$, so the linear combination has the same law. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=61#L59)

### L65 RealComplexForm.riemannForm

For each $B$ take $E_B(u,v)=\operatorname{Im}(B(u,v)-B(v,u))/(2\pi)$. The form $B$ is real-linear in both variables, and taking the imaginary part and dividing by a fixed real constant preserve real linearity. This gives a real bilinear form. The formula distributes pointwise over addition of $B$, giving an additive map. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=66#L65)

### L70 RealComplexForm.riemannPhase

Apply the standard real additive character to $E_B(u,v)$ to get the phase $\exp(2\pi i E_B(u,v))$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L70)

### L72 riemannForm_def

Evaluating the bilinear form in the definition at $(u,v)$ gives $(\operatorname{Im}(B(u,v)-B(v,u)))/(2\pi)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L72)

### L76 IsAppellHumbert

Require that the real part of $B$ be symmetric, that $\lvert\chi(l)\rvert=1$ for every $l\in L$, and that $\chi(l+m)=\chi(l)\chi(m)\exp(\pi i E_B(m,l))$ for $l,m\in L$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=79#L76)

### L82 IsPosRiemann

Positivity of the Riemann form means $E_B(u,iu)>0$ for every nonzero $u$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L82)

### L86 RealComplexForm.thetaShift

Precompose $f$ with $z\mapsto z+a$ and multiply pointwise by $\exp(-B(a,z)-B(a,a)/2)$. Both operations are complex-linear on the function space. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=87#L86)

### L91 RealComplexForm.dualLattice

Use the dual submodule of the integer submodule $L$ for $E_B$. Its defining condition says that $v$ belongs to it exactly when $E_B(v,l)$ is the real image of an integer for every $l\in L$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=92#L91)

### L103 differentiable_of_symm

If $B(u,v)=B(v,u)$, interchange the arguments and use complex linearity in the second argument to obtain $B(cu,v)=cB(u,v)$. Thus $B$ is a continuous complex-linear map into the continuous complex dual. Such a map is differentiable. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=104#L103)

### L106 differentiable_thetaShift

The exponential factor is the complex exponential of a complex-affine function, so it is entire. The translation $z\mapsto z+u$ is entire, and so is its composite with $f$. Their product is therefore entire. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=107#L106)

### L109 riemannForm_pullForm

For the pulled-back form the two evaluations in the Riemann form definition are $B(\phi u,\phi v)$ and $B(\phi v,\phi u)$. This is the defining expression on the right. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L109)

### L113 riemannForm_swap

Interchanging $u,v$ negates the difference whose imaginary part is taken, giving $E_B(v,u)=-E_B(u,v)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L113)

### L115 riemannForm_self

With equal arguments the difference before taking the imaginary part is zero. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L115)

### L117 eq_zero_of_exp_eq_one

If the real-linear map $\phi$ is nonzero, its image is the entire one-dimensional real space. Take an $x$ with $\phi(x)=1/2$. Its additive character is $\exp(\pi i)=-1$, contradicting the assumption. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=119#L117)

### L121 thetaShift_zero

With zero translation, $B(0,z)=B(0,0)=0$, so the exponential factor is $1$ and the argument stays $z$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L121)

### L123 thetaShift_mul

For $(B+B')$, use exp_add to split the exponential factor. Pointwise multiplication likewise splits the translate of $fg$ into its two factors. Reordering gives the right side. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=124#L123)

### L126 thetaShift_pow

For $nB$ the exponent is $n$ times the original exponent, so its exponential is the $n$th power of the original factor. Use $(f^n)(z+u)=f(z+u)^n$ and combine the two powers. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L126)

### L128 isPosRiemann_of_re_pos

If $u\ne0$, then $iu\ne0$. Complex linearity in the second variable gives
$$
2\pi E_B(u,iu)=\operatorname{Re}B(u,u)+\operatorname{Re}B(iu,iu).
$$
Both terms on the right are positive by hypothesis, and $2\pi>0$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=129#L128)

### L131 IsPosRiemann.nsmul

Additivity of the Riemann form map in $B$ gives $E_{nB}=nE_B$. The assumption $n\ne0$ makes the real scalar $n$ positive, so it preserves positivity in every nonzero direction. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=132#L131)

### L134 Type class instance

NeZero supplies $n\ne0$, so apply IsPosRiemann.nsmul. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L134)

### L141 IsAppellHumbert.poincareTerm

For $l\in L$ divide $\exp(B(x,y-x+l)-B(l,y)-B(l,l)/2)$ by $\chi(l)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=142#L141)

### L146 IsAppellHumbert.poincareSeries

Sum poincareTerm over the lattice points $l\in L$ to define the value at $(x,y)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L146)

### L148 mem_dualLattice_nsmul

Expand both lattice membership conditions. For every $l\in L$, $E_{mB}(a,l)=mE_B(a,l)=E_B(ma,l)$, so the two conditions ask that the same number be an integer. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=149#L148)

### L155 IsAppellHumbert.sub_eq_riemannForm

Symmetry of the real part gives real part zero for $B(u,v)-B(v,u)$. Its imaginary part is $2\pi E_B(u,v)$ by definition. Equality follows by comparing real and imaginary parts. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=156#L155)

### L158 IsAppellHumbert.thetaShift_thetaShift

Expand the exponent of the two successive translations and subtract the exponent of translation by $u+v$. Bilinearity leaves $(B(u,v)-B(v,u))/2$. By L155 this is $\pi iE_B(u,v)$, so exp_add gives the required factor. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=159#L158)

### L161 IsAppellHumbert.add

The sum of the two real parts is symmetric, and the product of the two semicharacters has modulus $1$. Multiply their laws and combine the phases using $E_{B+B'}=E_B+E_{B'}$ and exp_add. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L161)

### L163 IsAppellHumbert.neg

The real part of $-B$ is still symmetric and $\chi(l)^{-1}$ still has modulus $1$. Invert the original semicharacter law and substitute $E_{-B}=-E_B$ to get the new law. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L163)

### L165 IsAppellHumbert.nsmul

The form $nB$ still has symmetric real part and $\chi(l)^n$ has modulus $1$. Raise the original semicharacter law to the $n$th power. Taking the $n$th power of the phase replaces it by the phase for $E_{nB}$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L165)

### L167 IsAppellHumbert.shift

By bilinearity of the Riemann form of $C$, the map $l\mapsto \exp(2\pi i E_C(l,a))$ is an additive character of modulus $1$. Multiplying $\chi$ by this character preserves the semicharacter law for $B$. The real part of $B$ remains symmetric. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=168#L167)

### L170 IsAppellHumbert.thetaShift_comm

Expand both orders of translation by L158. Since $E_B(v,u)=-E_B(u,v)$, the ratio of the phases is $\exp(2\pi iE_B(u,v))$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=171#L170)

### L173 IsAppellHumbert.ne_zero

On the lattice $|\chi(l)|=1$, whereas the norm of zero is zero. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L173)

### L175 IsAppellHumbert.le_dualLattice

For $l,m\in L$, apply the semicharacter law in both orders to $\chi(l+m)=\chi(m+l)$. Cancel $\chi(l)\chi(m)$ by L173. Antisymmetry then gives $\exp(2\pi iE_B(l,m))=1$. The kernel of the standard additive character is $\mathbb Z$, so $E_B(l,m)$ is an integer. This places $l$ in the dual lattice. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=177#L175)

### L179 IsAppellHumbert.exp_riemannForm_pow_eq_one

By L175, $E_B(na,mb)=nmE_B(a,b)$ is an integer. The indicated power is $\exp(2\pi i\,nm E_B(a,b))$, hence is $1$. This also covers the case of exponent zero. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=181#L179)

### L183 IsAppellHumbert.of_riemannForm_eq

Put $\Delta=B'-B$. By L155 and equality of the two Riemann forms, $\Delta$ is symmetric. By L103 it is therefore continuous and complex-linear in both arguments, so $g(z)=\exp(\Delta(z,z)/2)f(z)$ is entire. For $l\in L$, symmetry gives $\Delta(z+l,z+l)-\Delta(z,z)=2\Delta(l,z)+\Delta(l,l)$. Apply the translation law for $f$ and combine the exponentials. The factor for $g$ is $\chi(l)\exp(B'(l,z)+B'(l,l)/2)$. On the lattice the hypothesis lets us replace $\chi(l)$ by $\chi'(l)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=187#L183)

### L191 thetaShift_of_mem

Substitute the transformation law for $f(z+l)$ into thetaShift. The two opposite exponents cancel, leaving $\chi(l)f(z)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L191)

### L193 IsAppellHumbert.thetaShift_add_mem

By L158, translation by $l$ followed by translation by $u$ is a phase times translation by $u+l$. By L191 the first operation on the theta function multiplies it by $\chi(l)$, and the following operation is complex-linear. Divide by the phase to get the stated formula. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=195#L193)

### L197 IsAppellHumbert.thetaShift_mem

By L106, $B.\mathrm{thetaShift}(a)f$ is entire. For $l\in L$, use L170 to commute the operator for $l$ past that for $a$, then apply L191. The factor is $\chi(l)\exp(2\pi i E_B(l,a))$, the translation law for the new semicharacter. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=198#L197)

### L200 IsAppellHumbert.thetaShift_mem_of_dual

The dual lattice condition gives $E_B(a,l)\in\mathbb Z$. By antisymmetry $E_B(l,a)\in\mathbb Z$, so the additional phase in L197 is $1$ on the lattice. This gives the original transformation law. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=201#L200)

### L205 IsAppellHumbert.thetaShiftEnd

Restrict the complex-linear thetaShift to the theta space. Since $a$ lies in the dual lattice, L200 shows that it preserves this space and thus defines an endomorphism. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=206#L205)

### L210 thetaSpace.mul

The product of two entire functions is entire. For each $l\in L$, multiply the two translation laws and combine exponents by exp_add. The resulting form is $B+B'$ and the multiplier is $\chi\chi'$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L210)

### L212 thetaSpace.pow

The function $f^n$ is entire. Raise the transformation law of $f$ to the $n$th power. The exponent is multiplied by $n$ and the multiplier becomes $\chi^n$, as required by the corresponding theta space. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L212)

### L222 exists_lie_exponential

Let $\phi:G\to V$ be the chart at zero and $\psi$ its local inverse. Choose a closed neighborhood $C$ of zero on which $\psi\phi$ is the identity and $\phi$ is continuous. Because $\psi(0)=0$ and the group addition is continuous, sufficiently small $b,c$ satisfy $\psi(b)+\psi(c)\in C$. Let $A(b,c)=\phi(\psi(b)+\psi(c))$ be the coordinate addition. Along either axis it is the identity near zero, so its derivative at zero is $(b,c)\mapsto b+c$. Analyticity makes the derivative strict.

Fix a free ultrafilter on the natural numbers that contains all tails. Say $x$ corresponds to $v$ if some sequence $b_n$ satisfies $nb_n\to v$ and $n\psi(b_n)\to x$ along this ultrafilter. Take $b_n=v/n$ for positive indices. Compactness gives an ultrafilter limit for the second sequence, so every $v$ has a corresponding point. The relation is additive. If $b_n,c_n$ witness two instances of the relation, then $b_n,c_n\to0$. Use $A(b_n,c_n)$ to witness their sum. The derivative of addition gives $nA(b_n,c_n)\to v+w$, and eventually $\psi A(b_n,c_n)=\psi(b_n)+\psi(c_n)$ by the choice of the neighborhood. The multiples in the group therefore converge to $x+y$.

For any $\epsilon>0$, strict differentiability gives an $r>0$ such that whenever $(1+\epsilon)\|nb\|<r$, we have $n\psi(b)\in C$ and
$$
\|\phi(n\psi(b))-nb\|\le\epsilon\|nb\|.
$$
Prove the estimate by induction on $n$. For the induction step the preceding bound gives $\|\phi(n\psi(b))\|\le (1+\epsilon)\|nb\|$. Adding $\|b\|$ still leaves the sum below $r$, by $(1+\epsilon)\|(n+1)b\|<r$. Compare $A(\phi(n\psi(b)),b)$ with $A(\phi(n\psi(b)),0)$. The strict derivative bounds the one-step error by $\epsilon\|b\|$, and the sum in the group remains in $C$. Add the errors and use $\|(n+1)b\|=\|nb\|+\|b\|$ to complete the induction. For sufficiently small $v$, use the estimate on the witnessing sequence $b_n$. Since $C$ is closed and $\phi$ is continuous on it, passage to the limit gives $\psi\phi(x)=x$ and $\|\phi(x)-v\|\le\epsilon\|v\|$.

In particular at $v=0$ the only possible point is $x=0$. Add a corresponding point for $-v$ to each of two candidates for the same $v$. Both sums must be zero, so the candidates agree. The resulting map $e(v)$ is additive by additivity of the relation. The estimates for every $\epsilon$ show that $\phi e$ has identity derivative at zero and that $e$ lies in the chart near zero. For small $x$, near $y=0$ the value $\phi e(x+y)$ can be written as $A(\phi e(x),\phi e(y))$. Analyticity of $A$ and differentiability of $\phi e$ at zero give differentiability of $\phi e$ in a neighborhood of zero, hence complex analyticity at zero.

The strict identity derivative and the local inverse function theorem imply that the image of a zero neighborhood under $\phi e$ is a neighborhood of zero. Using the local inverse relation between $\psi$ and $\phi$, the corresponding image under $e$ contains a neighborhood of zero in $G$. Thus $e(V)$ is an open subgroup of the compact group, and the discrete quotient is finite. The identity derivative also isolates zero in the kernel, so the kernel is discrete. If the kernel did not span $V$ over the reals, choose a continuous real-linear functional $\lambda$ vanishing on it and a vector with $\lambda(v)\ne0$. Positive integer multiples in a compact group return arbitrarily close to zero. Using the neighborhood image property of the exponential, choose $n\ge1$ and $b$ with $e(b)=n e(v)$ and $|\lambda(b)|<|\lambda(v)|$. Then $b-nv$ belongs to the kernel, which gives $\lambda(b)=n\lambda(v)$, a contradiction. Hence the kernel is a full-rank lattice.

For the given $\gamma$, let $F=D(\phi\gamma)_0$. At each $z$, set $b_n=\phi(\gamma(z/n))$ for positive indices. By differentiability, $nb_n\to Fz$. Continuity of $\gamma$ at zero gives $\psi(b_n)=\gamma(z/n)$ eventually, and its $n$th multiple is $\gamma(z)$. Thus $\gamma(z)$ corresponds to $Fz$, so uniqueness gives $e(Fz)=\gamma(z)$. [Lean source](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=274#L222)
