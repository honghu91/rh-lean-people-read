# Local theta correspondence for oscillator pairs

Fix the row and column oscillator representations $(\pi,\pi')$ and a joint harmonic polynomial $\Phi$. Use $\Phi$ also for the corresponding Fock vector. Write $e_l$ for the discrete-series kernel with row parameter $l$ and $e_{l'}$ for the column kernel. The vector to study is $u=\pi(e_l)\Phi$. [Oscillator pairs](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l134-oscillatorpair)

### L27 OscillatorPair.swap

Interchange the two representations, the row and column parameters, and the two sign vectors, and reverse the global sign of the Fock dual-pair data. The old column oscillator formulas become the new row formulas and conversely, since interchanging the data twice recovers the original pair. Commutation of the representations is symmetric. This gives the oscillator pair $(\pi',\pi)$. [Lean source · Swapping the representations and applying the double-swap identity](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=27#L24)

### L33 OscillatorPair.re_inner_integratedRep_pos

Joint harmonicity gives a highest vector for the lowest row $K$-type and the large-gap condition on the row parameter. It also gives $\Phi\ne0$ and the required vanishing of derivatives for row harmonicity. The oscillator self-pairing of this vector at positive-definite unitary matrices is strictly positive. Positivity of the discrete-series projection therefore gives $\operatorname{Re}\langle\Phi,\pi(e_l)\Phi\rangle>0$, and hence $u\ne0$. [Positivity of the kernel projection from positive-definite self-pairings](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l118-re_integratedrep_dskernel_pos) · [Lean source · Applying joint harmonicity and the oscillator inner-product formula](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=35#L31)

### L37 OscillatorPair.isDerivedAction_integratedRep

Set $J(P)=\pi(e_l)v_P$. The row and column operators commute, so the column action passes through the row integral and gives $\pi'(g)J(P)=\pi(e_l)\pi'(g)v_P$. The row integral is a bounded linear operator and hence commutes with differentiation along curves. The derivative formula for the column action on polynomial vectors therefore gives the column Lie algebra action under $J$, still described by the row oscillator operators of the swapped data. [Moving a bounded operator through the representation integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l57-map_integratedrep) · [Lean source · Commuting the actions and transferring the derivative](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=41#L37)

### L50 OscillatorPair.integratedRep_fix

Assume both ranks are positive. Write $n,m$ for the row and column ranks and $\gamma,\gamma'$ for the oscillator scalars. Suppose $f$ has the required operator-norm weighted integrability on the column group and satisfies $f*e_{l'}=e_{l'}$. We must show $\pi'(f)u=u$. By L37 the vector $u$ retains the highest weight of the lowest column $K$-type. Interchanging the two groups shows that $u'=\pi'(e_{l'})\Phi$ retains the highest weight of the lowest row $K$-type. Both vectors are nonzero by positivity.

**Comparison of Casimir operators.** Let $A_{ac},B_{ac}$ be the raising and lowering operators and put $N=\sum_{a,c}A_{ac}B_{ac}$. In the expansion of the row Casimir $\Omega_R=\sum_{a,b}E_{ab}E_{ba}$ the common sign factor for an opposite-sign row pair squares to $1$. Moving $B_{bc}$ past $A_{bd}$ produces diagonal corrections summing to $nN$. The row scalar terms give $\Omega_R=Q+(n+2\gamma)N+n\gamma^2$, where $Q$ is the normally ordered quartic term. For the column action, first order $-B_{ac}A_{ad}$ as $-A_{ad}B_{ac}$ plus its commutator term. The scalar becomes $\gamma'-n$. The column Casimir is then $Q+(m-2(\gamma'-n))N+m(\gamma'-n)^2$, since reindexing identifies the quartic terms. Thus

$$
\Omega_C-\Omega_R
=(m+n-2\gamma-2\gamma')N+m(\gamma'-n)^2-n\gamma^2.
$$

The row diagonal weights give $N\Phi=(\sum_a\Lambda_a-n\gamma)\Phi$. Let $D$ be the real scalar by which the difference of the Casimir operators acts on $\Phi$. Under row kernel projection the row Casimir takes its parameter value $c(l)$. By L37 the column Casimir eigenvalue of $u$ is $c(l)+D$. On interchanging the groups, the row Casimir eigenvalue of $u'$ is $c(l')-D$. [Commutation of the raising and lowering operators](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l15-canonical_commutation) · [Casimir value after projection](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l95-integratedrep_dskernel_casimir) · [Lean source · Expanding the row and column Casimir operators and cancelling the quartic terms](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=67#L53)

**Using rigidity on the two sides.** If $c(l)+D\ge c(l')$, the rigidity theorem for the lowest compact type and Casimir applies directly to $u$. If $c(l)+D\le c(l')$, then $c(l')-D\ge c(l)$. Applying the same rigidity lemma to the nonzero $u'$ gives $c(l')-D=c(l)$, so $u$ satisfies the required lower bound in this case as well. Use $f*e_{l'}=e_{l'}$ in the kernel fixing lemma to obtain $\pi'(f)u=u$. [Casimir rigidity for a nonzero highest vector](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l195-eq_casimirvalue_of_ge) · [Fixing the vector by the convolution identity](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l185-integratedrep_fix_of_iskhighest) · [Lean source · Using the swapped case to establish the fixing lemma's lower bound](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=61#L47)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=67#L50)

### L72 OscillatorPair.exists_bump_integratedRep_eq

Fix a polynomial $P$ and retain $J(P)=\pi(e_l)v_P$ and $u=J(\Phi)$. Define the smoothing operator

$$
G(\alpha)=\int \alpha(g^{-1})\pi'(g)u\,dg
$$

on smooth compactly supported functions on the column group. Let $M=J^{-1}(\operatorname{im}G)$ be the subspace of polynomials that map into its image. It remains to show that $M$ is the whole polynomial space.

In a real Lie algebra direction of the column group, translate the integral along $\exp(tY)$. Moving the derivative to the right derivative of the test function preserves smoothness and compact support. By L37 and complex linear extension, $M$ is stable under the complex column Lie algebra. Choose a smooth compactly supported $\alpha$ with $\alpha(\cdot^{-1})*e_{l'}=e_{l'}$. Then L50 gives $G(\alpha)=u$, so $\Phi\in M$. [Moving the derivative of the smoothing map to the test function](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l43-hasderivat_smear) · [A compactly supported test function fixing the discrete-series kernel](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l71-hcparamhaslargegapexists_bump_conv_dskernel) · [Lean source · Stability under the column action and membership of the joint harmonic](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=86#L72)

The kernel projection vanishes on the whole group orbit of every compact highest polynomial on the row side outside the root cone. Differentiating in real Lie algebra directions and extending complex linearly shows that the respective Lie algebra images lie in $\ker J$. For row compact lowering operators and $E_{aa}-\Lambda_a$, integration by parts in the row kernel transfers the operator with a minus sign to the kernel generator for parameter $-l$. The corresponding compact raising operators kill this generator, and its diagonal weight is $-\Lambda_a$. Both types of image thus lie in $\ker J$ and hence in $M$. The subspace $M$ satisfies the hypotheses of Howe's induction on degree, so $P\in M$. Equivalently, there is an $\alpha$ with $J(P)=G(\alpha)$. [Vanishing under kernel projection outside the root cone](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l101-integratedrep_eq_zero_of_notmem_rootcone) · [Integration by parts for the kernel projection](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l80-exists_integration_by_parts) · [Howe's induction on degree](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FHoweArgument.lean#l13-isjointharmonichowe_argument) · [Lean source · Row-side vanishing conditions and the generation formula](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=89#L81)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=89#L72)
