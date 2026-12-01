# Differentiating the oscillator representation and real unitary dual pairs

Write $v_P$ for the polynomial vector and $A_j,B_j$ for the raising and lowering operators, respectively. Put $W(Y)=\sum_{a,b}Y_{ab}A_aB_b$. Let $D$ be the signature matrix and $\omega_0$ the real Weil representation. [Proof · Infinitesimal displacement on polynomial vectors](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l54-exists_hasderivat_realheisop) · [Proof · Matrix coefficients of the raising and lowering operators](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l48-fockmatrixcoeff_raiseop_lowerop)

### L23 hasDerivAt_realWeil

Let the curve in the unitary group satisfy $\gamma(0)=1$ and $\gamma'(0)=Y$. First show that $t\mapsto\omega_0(\gamma(t))v_P$ is differentiable in Fock space. Change variables in the Weil integral by $y=\gamma(t)x$, which preserves the measure. This gives

$$
\omega_0(\gamma(t))v_P
=\Delta_0(\gamma(t))\int P(\zeta(\gamma(t)^{-1}y))
e(\gamma(t)^{-1}y)U(y)e\,d\mu(y).
$$

Treat $a=\gamma(t)^{-1}$ and $b=a^*$ as independent complex parameters. The polynomial argument is $ay+P_+((y^*b)^{\mathsf T}-ay)$ and the Gaussian exponent is $-y^*bay/2$. Both expressions are holomorphic in $(a,b)$. Under real scaling of $y$ they are homogeneous of degrees one and two, respectively. At $(I,I)$ they give the standard Fock parameters. The complex differentiation lemma for the vacuum superposition integral therefore applies. Compose with the real curve $(a(t),b(t))$ and multiply by the differentiable multiplier to obtain differentiability of the vector. [Proof · Complex differentiation of a vacuum superposition](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l35-differentiableat_superposition) · [Lean source · Differentiability using the inverse and its conjugate transpose](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=36#L23)

Let $B(Q,P)$ be the pairing of the actual derivative minus $v_{W(Y)P}$ with $v_Q$, placing $v_Q$ in the first variable. The vacuum matrix coefficient is $(\det\gamma(t)_{--})^{-1}$, with derivative $-\operatorname{tr}Y_{--}$. The constant term of $W(Y)1$ is also $-\operatorname{tr}Y_{--}$, since only the negative coordinates with $A_a B_b1=-\partial_aX_b$ can contribute. Thus $B(1,1)=0$. [Proof · Determinant formula for the Weil vacuum coefficient](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l41-realweil_vacvector_zero) · [Lean source · Comparing the vacuum derivative with the constant term](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=43#L37)

Differentiate the raising and lowering matrix-coefficient identities at $t=0$. Differentiating $\gamma(t)^*D\gamma(t)=D$ gives $Y^*D+DY=0$. The canonical commutator is $[B_i,A_j]=\delta_{ij}$. The $A_i$ commute among themselves, as do the $B_i$. Hence

$$
[W(Y),A_j]=\sum_i Y_{ij}A_i,\qquad [W(Y),B_j]=-\sum_iY_{ji}B_i.
$$

These formulas make the proposed derivative satisfy the same matrix-coefficient identities involving $Y_{ij}$ and $\bar Y_{ij}$. The first commutator gives $\sum_iY_{ij}\langle v_Q,v_{A_iP}\rangle$. Move the operator to the first variable using that the adjoint of $A_i$ is $\varepsilon_i B_i$. Multiply the second identity by $\varepsilon_j$, use $-\varepsilon_j\varepsilon_iY_{ji}=\bar Y_{ij}$ termwise, and move the operator by the adjoint $\varepsilon_i A_i$ of $B_i$. Subtracting the corresponding identities for the actual and proposed derivatives gives

$$
B(Q,A_jP)=\varepsilon_j B(B_jQ,P),\qquad
\varepsilon_j B(Q,B_jP)=B(A_jQ,P).
$$

[Lemma · Canonical commutation of raising and lowering operators](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l15-canonical_commutation) · [Lean source · Differentiating the coefficient identities and canceling the inhomogeneous terms](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=53#L44)

Insert the definitions of $A_j,B_j$ on positive and negative coordinates to get $B(Q,X_jP)=B(\partial_j Q,P)$ and $B(X_jQ,P)=B(Q,\partial_j P)$. At $P=1$ the latter gives $B(X_jQ,1)=0$. With $B(1,1)=0$, this gives $B(Q,1)=0$. The former identity reduces any monomial in the second variable to a constant. Therefore $B(Q,P)=0$ for all $P,Q$. Density of polynomial vectors and continuity and positive definiteness of the inner product imply that the difference of derivative vectors is zero. Thus

$$
\left.\frac{d}{dt}\right|_{t=0}\omega_0(\gamma(t))v_P=v_{W(Y)P}.
$$

[Proof · Density of polynomial vectors](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l70-denserange_polyvector) · [Lean source · Polynomial induction and vanishing by density](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=59#L54)

[Lean source](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=59#L23)

### L67 pairHom

Let $g$ be in the signed unitary group of the column space and $h$ in that of the row space. Define $Y\mapsto hYg^{-1}$ on matrices, or $h\otimes(g^{-1})^{\mathsf T}$ after vectorization. The left factor preserves the row form. The right factor preserves the dual of the column form. A diagonal signature matrix equals its inverse transpose, so the tensor product preserves the product signs. The two actions commute, giving a homomorphism from the product group. [Lean source · The Kronecker homomorphism preserving the product signs](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=68#L65)

### L74 norm_pairHom_le

The Euclidean norm on vectorized matrices is the Frobenius norm. In $Y\mapsto hYg^{-1}$ the operator norms of left and right multiplication are bounded by $\|h\|_{\rm op}$ and $\|g^{-1}\|_{\rm op}$, respectively. Since $g^{-1}=Dg^*D$ and the signature matrix $D$ is Euclidean unitary, $\|g^{-1}\|_{\rm op}=\|g\|_{\rm op}$. Multiplying the operator bounds yields $\|\operatorname{pairHom}(g,h)\|_{\rm op}\le\|g\|_{\rm op}\|h\|_{\rm op}$. [Lean source · Norm estimate for the two Kronecker factors](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=78#L72)

### L84 detTwist

For a homomorphism $f$ and integer $\gamma$, put $\pi(g)=(\det g)^\gamma\omega_0(f(g))$. The determinant is nonzero and its integer power is a multiplicative character. Scalar multiplication commutes with the linear Weil operators, so $\pi$ is a representation. [Lean source · Pullback along $f$ and determinant twist](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=85#L82)

### L92 isUnitaryRep_detTwist

If $f$ is continuous, joint continuity of the Weil action and continuity of the determinant character give strong continuity. A signed unitary element satisfies $|\det g|=1$, so the phases from the twist cancel in the inner product. The Weil action preserves the model inner product, which is conjugate-symmetric and positive definite. These properties therefore hold for $\pi$.

Suppose also $\|f(g)\|_{\rm op}\le a\|g\|_{\rm op}$, with $m$ coordinates in the target space. The displacements in the Weil integral are isometries, so $\|\pi(g)\|_{L^1\to L^1}\le\|e\|_1|\Delta_0(f(g))|$. The multiplier satisfies $|\Delta_0(f(g))|\le\|f(g)\|_{\rm op}^m$. Combining the bounds gives $\|\pi(g)\|_{L^1\to L^1}\le C\|g\|_{\rm op}^{m}$. [Proof · Operator norm bound for the real multiplier](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l32-norm_realmultiplier_le) · [Lean source · Strong continuity, invariance of the positive form, and growth](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=97#L89)

### L99 isDerivedAction_detTwist

Suppose the exponential curve and the complex-linear map $F$ satisfy the matrix identity $f(\exp Y)=c\,F(\exp(cY))$ with $c=\pm1$. Replace $Y$ by $tY$ and differentiate at $0$. This gives $(f(\exp(tY)))'_{t=0}=c^2 F(Y)=F(Y)$. By L23 the Weil factor contributes $W(F(Y))$. The determinant factor is $1$ at zero with derivative $\gamma\operatorname{tr}Y$. The product rule gives $W(F(Y))+\gamma\operatorname{tr}Y\,I$, the specified Lie algebra action on polynomials. [Lean source · Chain rule for the exponential curve, determinant, and Weil factor](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=104#L99)

### L109 realInner_detTwist_pos

Suppose $z$ and $u=f(z)$ are positive definite and $u$ is block diagonal by labels $d_i$. Let the nonzero polynomial $P$ have zero mixed second partials for variables with equal labels and opposite signs. Write $L_u$ for the block-diagonal matrix consisting of the positive-sign block and the conjugate of the negative-sign block. The two principal blocks of $u$ are positive definite, as is the entrywise conjugate of the negative block. Thus $L_u^{-1}$ is positive definite. Factor it as $L_u^{-1}=B B^*$.

The harmonic matrix-coefficient formula expresses $\langle v_P,\pi(z)v_P\rangle$ as

$$
\frac{(\det z)^\gamma}{\det u_{--}}
\left\langle v_{S_{B B^*}P},v_P\right\rangle ,
$$

Here $S_M$ is linear substitution by the matrix $M$. The Fischer pairing gives $S_{B^*}$ as the adjoint of $S_B$, and $S_{B B^*}=S_B S_{B^*}$. The inner-product factor is therefore $\langle v_{S_{B^*}P},v_{S_{B^*}P}\rangle$. If $S_{B^*}P=0$, applying $S_B$ gives $S_{L_u^{-1}}P=0$, and invertibility of the substitution gives $P=0$, a contradiction. The inner product is strictly positive. Both determinants are also positive, so the coefficient is a positive real number. [Fischer adjoint of linear substitution](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l209-fockpairing_linsubst) · [Proof · Matrix coefficients of harmonic polynomials](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l121-fockmatrixcoeff_eq_realinner) · [Lean source · A positive definite factor gives a strictly positive square](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=119#L106)

### L127 OscillatorRep

An oscillator representation satisfies three conditions. The representation $\pi$ is strongly continuous, preserves the positive definite Fock inner product, and has a prescribed polynomial norm bound. Its derivative along exponential curves is the row oscillator action on polynomials. For nonzero row-harmonic $P$ and positive definite group element $z$, the coefficient satisfies $\langle v_P,\pi(z)v_P\rangle>0$. [Lean source · The three oscillator representation conditions](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=130#L124)

### L134 OscillatorPair

Use a row oscillator representation and the column oscillator representation obtained after exchanging rows and columns. Both act on the same Fock space, and each row operator commutes with each column operator. [Lean source · Commuting actions on the common Fock space](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=136#L132)

### L141 oscillatorPair_detTwist

In the Fock space for product signs on $R\times C$, the row action uses the Weil operator of $Y\mapsto hY$ times $(\det h)^\gamma$. The column action uses the Weil operator of $Y\mapsto Yg^{-1}$ times $(\det g)^{\gamma'}$. L74 and L92 establish strong continuity, unitarity, and the norm bounds for both actions. The matrix actions commute, and the Weil homomorphism and scalar twists preserve commutation.

For a row Lie algebra matrix unit $E_{ab}$, the derivative of the underlying action is $E_{ab}\otimes I$. L99 gives the row operator $\sum_c A_{a,c}B_{b,c}+\gamma\delta_{ab}I$. In the column Lie algebra, the underlying derivative at $E_{ab}$ is $-I\otimes E_{ba}$, giving column operator $-\sum_r A_{r,b}B_{r,a}+\gamma'\delta_{ab}I$. Using $B_{r,a}A_{r,b}=A_{r,b}B_{r,a}+\delta_{ab}I$, write it as

$$
-\sum_r B_{r,a}A_{r,b}+(\gamma'+|R|)\delta_{ab}I .
$$

This accounts for the shift of the column parameter by $|R|$ in the standard dual pair. [Lemma · The polynomial oscillator action after swapping rows and columns](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l111-fockdualpairswap_oscrows_e) · [Lean source · Identifying the infinitesimal row and column actions](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=149#L138)

For positive definite row element $h$, the matrix-space action $h\otimes I$ is positive definite and block diagonal by columns. Row harmonicity is the vanishing of the mixed second partials in opposite-sign variables in each column. Thus L109 gives a positive matrix coefficient. For positive definite column element $g$, the matrix $(g^{-1})^{\mathsf T}$ is positive definite, and $I\otimes(g^{-1})^{\mathsf T}$ is block diagonal by rows. Harmonicity after the swap gives the analogous positivity. Both representations satisfy L127 and they commute. [Lean source · Positivity and harmonicity for the two block decompositions](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=149#L141)

### L151 principalMinor_kronecker_one

Reindex $g\otimes I$ by the column index $c$, obtaining a block-diagonal matrix with each block equal to $g$. In the principal submatrix for the condition $p(r,c)$, the $c$th block retains precisely the row indices $r$ with $p(r,c)$. The block-diagonal determinant is the product of the principal minors of its blocks, giving $\operatorname{pm}_p(g\otimes I)=\prod_c\operatorname{pm}_{p(\cdot,c)}(g)$. [Proof · Principal minors of a block-diagonal matrix](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l133-principalminor_blockdiagonal) · [Lean source · Reindexing and factoring the principal minor](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=153#L151)
