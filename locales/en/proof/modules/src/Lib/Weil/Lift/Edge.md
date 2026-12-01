# Joint harmonics and discrete-series types of theta lifts

Write $e_{\lambda_w}$ for the discrete-series kernel at infinite place $w$, and $e_\lambda$ for the product of the local kernels. An automorphic form of type $e_\lambda$ satisfies $R(e_\lambda)y=y$, where $R$ denotes right convolution. We transfer the kernel actions on the local Fock models to the source and target of the global theta lift. [Type of an automorphic form and its convolution condition](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean#l174-spaceisform)

### L29 IsHalfEdge

Take a real pair action $\Omega$, kernels $e,e'$ and a Fock vector $\Phi$. A half-edge from $e$ to $e'$ has three conditions. First, $e$ is a cusp kernel of order $0$. Second, the normalized pairing

$$
\int \langle\Phi,\Omega(x,1)\Phi\rangle\,\frac{\overline{e(x)}}{e(1)}\,dx
$$

is nonzero. Third, suppose the archimedean action of the global theta kernel is compatible with $\Omega$ under integration of real data and $y$ is a source form of type $e$. Let $F$ be the lift with datum $\Phi\otimes f$. If $F$ has a finite level, $F$ has type $e'$. For every polynomial Fock vector $v$, the lift with datum $v\otimes f$ equals $R(\alpha_v)F$, where $\alpha_v$ is continuous with compact support on the target infinite group and depends only on $v$. [Lean source · Three properties of a half-edge](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=35#L26)

### L39 IsEdge

In addition to the forward half-edge, require one with the same datum $\Phi$ and swapped real pair action, with kernels $\bar e',\bar e$ in that order. Together they express type correspondence in the two directions. [Lean source · Forward and swapped half-edges](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=40#L37)

### L43 negIf

For an element $l$ with negation, return $-l$ when the Boolean parameter is true and $l$ otherwise. [Lean source · Negate conditionally on a Boolean](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=43#L42)

### L47 ParamsCorrespond

Given signs $s,t$, infinite weights $\gamma,\gamma'$ and parameter families $l,l'$, require that at each infinite place $w$ the parameters $l'_w,-l_w$ match in the standard Fock dual pair for signs $(t,s)$ and weights $(\gamma_w,-\gamma'_w)$. [Lean source · Express parameter correspondence place by place](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=47#L45)

### L52 jointHarmonic

At each $w$ choose a polynomial $\Phi_w$ satisfying the joint harmonic condition, using an arbitrary default where none exists. Index each polynomial's variables by the extra index $w$, then multiply the polynomials to obtain $\prod_w\Phi_w(X_w)$. Under parameter correspondence the existence result ensures each chosen factor has the required joint harmonicity. [Proof · Construct a joint harmonic polynomial from matching parameters](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean#l91-ismatchexists_isjointharmonic) · [Lean source · Relabel the variables at each place and multiply](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=54#L49)

### L61 integral_piTensor_eq_integratedRep

Suppose each $k_w$ is continuous, $k_w(x_w)\|x_w\|^A$ is integrable and each $\pi_w$ has operator norm bounded by a constant times $\|x_w\|^A$. Let $v_w$ be the local Fock data and $T$ a bounded linear map to a complex Banach space. Each vector function $k_w(x_w)\pi_w(x_w)v_w$ has integrable norm. The finite tensor map is bounded by a constant times the product of these norms, giving an integrable tensor-valued function and allowing $T$ to pass through the integral.

Compare the integral of the tensors with the tensor of the local integrals by pointwise evaluation. Evaluation of a tensor is the product of the factor evaluations, and the evaluation functionals are continuous. Fubini for the product measure splits the scalar integrals place by place. Thus

$$
\int T\!\left(\bigotimes_w k_w(x_w)\pi_w(x_w)v_w\right)\,dx
=T\!\left(\bigotimes_w \pi_w(k_w)v_w\right).
$$

[Lemma · Integrate representations against weighted integrable kernels](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l51-integrable_smul_rep "Starts at the first subsection for these definitions or lemmas") · [Lean source · Control the integral by operator norms and apply Fubini to each evaluation](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=71#L60)

### L76 isHalfEdge_of_oscillatorPair

Assume both ranks are positive. At infinite place $w$ take oscillator representations $(\pi_w,\pi'_w)$, and let $\Phi_w$ be the Fock vector of a joint harmonic polynomial for $(l_w,l'_w)$. On pure tensors suppose $\Omega$ acts through the tensor products of $\pi_w$ and $\pi'_w$. Put $\Phi=\bigotimes_w\Phi_w$. We prove the half-edge from $e_{-l}$ to $e_{l'}$.

**The source kernel and its nonzero pairing.** Joint harmonicity includes the large gap condition at every place, so $e_{-l}$ is a cusp kernel of order $0$. Also $\overline{e_{-l}(x)}=e_l(x)$. Use L61 to separate the pairing integral into the places, then use the tensor inner product. The normalized integral is

$$
\frac{1}{e_{-l}(1)}\prod_w
 \langle\Phi_w,\pi_w(e_{l_w})\Phi_w\rangle.
$$

Every factor has strictly positive real part, and the cusp kernel is nonzero at the identity. Hence the product is nonzero. [Proof · The gap condition gives a cusp kernel](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l84-iscuspkernel_typekernel) · [Proof · Positivity of the local projection pairing](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean#l33-oscillatorpairre_inner_integratedrep_pos) · [Lean source · Factor the integral and prove nonvanishing](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=88#L80)

**Transfer the source projection to the automorphic form.** Write $L_y$ for integration of real data against finite datum $f$, followed by the lift against the source form $y$. On $\bigotimes_w v_w$, applying all $\pi_w(e_{l_w})$ on the Fock side amounts to integrating $\Omega(x,1)$ against the kernel. Transfer the source Weil action to inverse right translation on $y$. Haar measure is invariant under inversion and $e_l(x^{-1})=e_{-l}(x)$. Thus after applying Fubini the source function is $R(e_{-l})y=y$. The rapid decay of the source, moderate growth of the theta kernel and integrability in L61 justify the interchange. Hence

$$
L_y\!\left(\bigotimes_w\pi_w(e_{l_w})v_w\right)
=L_y\!\left(\bigotimes_w v_w\right).
$$

[Proof · Turn source Weil action into inverse source translation](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l77-thetakernellift_omega_left) · [Lean source · Exchange the quotient and real integrals and use the source type](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=99#L89)

**The target kernel fixes the lift of the joint harmonic.** Apply the local correspondence lemma with the convolution idempotence of $e_{l'_w}$ to see that $\pi'_w(e_{l'_w})$ fixes $\pi_w(e_{l_w})\Phi_w$. Combine the local integrals by L61 and use target right translation to move $\Omega(1,y)$ to the target variable of the lift. This gives $R(e_{l'})F=F$ for $F=L_y(\Phi)$. The same estimates give pointwise integrability of the convolution. The lift is continuous and left rationally invariant, and a finite level makes it automorphic. The result on convolution with a cusp kernel makes $F$ bounded and of type $e_{l'}$. [Proof · Fixed vectors for the locally matched projector kernels](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean#l50-oscillatorpairintegratedrep_fix) · [A cusp-kernel convolution gives a bounded form](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean#l68-spaceisform_realconv) · [Lean source · Prove the target kernel fixes the lift](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=109#L100)

**Compactly supported convolutions generate lifts with polynomial data.** For a monomial write its local factors as $v_{\nu,w}$. The local generation lemma gives a continuous compactly supported kernel for which $\pi_w(e_{l_w})v_{\nu,w}$ is the corresponding target smoothing of $\pi_w(e_{l_w})\Phi_w$. Combine the local kernels using L61. In the lift the source projection identity removes all $\pi_w(e_{l_w})$ on both sides, and target smoothing becomes right convolution on $F$. Sum the finitely many compactly supported kernels with the monomial coefficients of any $v$ to obtain $\alpha_v$. [Proof · Local projected polynomials are generated by compactly supported kernels](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean#l72-oscillatorpairexists_bump_integratedrep_eq) · [Lean source · Combine the convolution kernels monomial by monomial](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=111#L100)

[Lean source](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=111#L76)

### L118 isEdge_of_isJointHarmonic

Assume both ranks are positive and each $\Phi_w$ is jointly harmonic for the standard Fock data $(t,s,\gamma_w,-\gamma'_w)$ and parameters $(l'_w,-l_w)$. Comparing the standard oscillator pair with the real Weil action gives the two local representations with their determinant twists. After swapping rows and columns, the joint harmonic parameters are $(-l_w,l'_w)$. Now L76 gives the forward half-edge from $e_l$ to $e_{l'}$, since $-(-l)=l$.

In the original order L76 gives the half-edge from $e_{-l'}$ to $e_{-l}$. The kernel conjugation identity identifies these kernels with $\bar e',\bar e$, and the representation is the pair action with the groups exchanged. Finally identify the Fock tensor with the product of the polynomials in their independent sets of local variables. The two half-edges give the required edge. [Proof · Oscillator pairs with determinant twists](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l141-oscillatorpair_dettwist) · [Proof · Products of polynomials correspond to Fock tensors](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l172-pitensor_polyvector) · [Lean source · Apply the half-edge theorem in both orders and conjugate the kernels](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=124#L113)

### L129 ParamsCorrespond.isEdge_jointHarmonic

Parameter correspondence gives the matching condition at every infinite place. Matching implies existence of a joint harmonic polynomial, so the chosen $\Phi_w$ satisfy joint harmonicity. Applying L118 to these local data makes $\operatorname{jointHarmonic}$ an edge for the types $e_l,e_{l'}$. [Proof · Joint harmonics at the infinite places give the edge](#l118-isedge_of_isjointharmonic) · [Lean source · Verify the chosen data using parameter matching](/?file=src%2FLib%2FWeil%2FLift%2FEdge.lean&view=source&end=131#L126)
