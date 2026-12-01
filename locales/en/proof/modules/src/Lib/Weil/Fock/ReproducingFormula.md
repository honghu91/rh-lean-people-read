# Recovering the holomorphic real convolution from theta lifts

Write $v_P$ for a Fock polynomial vector and $\Omega_{\gamma,e}$ for the real dual-pair representation. We compute substitutions in the positive-sign minors and the resulting matrix coefficients. In the stable range this expresses the convolution as a finite linear combination of values of theta lifts. [Real dual-pair action and polynomial substitution](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean)

The holomorphic vectors used below can be constructed as products of staircase minors. [Harmonicity and highest weights for staircase minors](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l191-staircase_harmonic_highest) · [Combining joint highest vectors across the places into holomorphic data](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l57-prod_mem_holomorphicdata)

### L27 linSubst_letterMinor

At the archimedean place $\tau$, choose row indices $i(a)$ all of sign $\kappa$. The column embedding $c$ enumerates exactly the source indices of sign $\kappa$. Let $M=(X_{\tau,i(a),c(b)})_{a,b}$. These variables all have positive Hom sign. At this place, $\operatorname{pairHomInf}(u^{-1},1)$ acts by $Z\mapsto Zu_\tau$, so its complex-linear part makes the following substitution in the selected variables.

$$
X_{\tau,i(a),c(b)}
\longmapsto \sum_{b'} u_{\tau,c(b),c(b')}\,X_{\tau,i(a),c(b')}.
$$

This is right multiplication of $M$ by the transpose of the principal block of sign $\kappa$. Polynomial substitution commutes with taking the determinant, so the minor acquires the determinant of that block as a factor. [Lean source · Reindexing the determinant and identifying matrix multiplication](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=34#L27)

### L36 realInner_realPairWeil_eq_holMinorsPi

Suppose $P$ uses only positive Hom coordinates. Let $D_\pm(u_w)$ denote the positive and negative principal minors of the source unitary element, and let $n'_\pm$ count positive and negative target coordinates. Assume substitution by $\operatorname{complexLinearPart}(\operatorname{pairHomInf}(u^{-1},1))$ acts on $P$ with eigenvalue $\lambda(u)=\prod_w D_+(u_w)^{\nu_w}D_-(u_w)^{c_w}$. Every mixed-sign second derivative includes differentiation in a negative variable, which kills the polynomial. Thus $P$ satisfies the harmonic matrix-coefficient theorem. [The substitution formula for harmonic matrix coefficients](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l121-fockmatrixcoeff_eq_realinner) · [Lean source · Positive-variable support gives harmonicity](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=48#L36)

Apply the eigenvalue condition at $u^{-1}$, then substitute back by $\operatorname{complexLinearPart}(\operatorname{pairHomInf}(u,1))^{-1}$ to get the eigenvalue $\lambda(u^{-1})^{-1}$. The principal minors involved are nonzero, so the inversion is valid. This factor appears in the first argument of the inner product and is conjugated. Since $D_\pm(u_w^{-1})=\overline{D_\pm(u_w)}$, the resulting factor is $\prod_w D_+(u_w)^{-\nu_w}D_-(u_w)^{-c_w}$. [Nonvanishing of the principal minors on the sign blocks](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean#l16-uprincipalminor_sign_ne_zero)

On the negative Hom block of $Z\mapsto Zu_w^{-1}$, each positive target row contributes $D_-(u_w^{-1})$ and each negative target row contributes $D_+(u_w^{-1})$. The harmonic matrix-coefficient theorem therefore gives another factor $\prod_w\overline{D_-(u_w)}^{-n'_+}\overline{D_+(u_w)}^{-n'_-}$. The real character contributes $\prod_w(\det u_w)^{-e_w}$.

Use the complementary principal-minor identity $D_-=(\det u_w)\overline{D_+}$ and $|\det u_w|=1$ to combine the three factors at each place into the expression below. [Jacobi’s complementary principal-minor identity](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l140-jacobi_complementary_minor)

$$
(\det u_w)^{n'_+-c_w-e_w}
D_+(u_w)^{-(\nu_w+n'_+)}
\overline{D_+(u_w)}^{-(c_w+n'_-)}.
$$

Set the positive and negative weights of $v_w$ to $-\nu_w-c_w-e_w$ and $n'_+-c_w-e_w$, and those of $k_w$ to $-(c_w+n'_-)$ and $0$. A weight $(a,b)$ constant on each sign block has principal-minor expression $(\det u_w)^b/D_+(u_w)^{b-a}$. Multiplying by the coefficient at the identity $\langle v_P,v_P\rangle$ therefore gives $\langle v_P,\Omega_{\gamma,e}(u,1)v_P\rangle=\langle v_P,v_P\rangle\,m_v(u)\overline{m_k(u)}$, where $m_v,m_k$ are products of the local holomorphic principal-minor functions. [Principal-minor functions for weights constant on the sign blocks](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l16-holminors_ite_sign) · [Lean source · Combining the powers by the complementary-minor identity](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=52#L49)

[Lean source](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=52#L36)

### L57 prod_letterMinor_mem_holomorphicData

Let the source signature be $(p,q)$ and the target positive definite of dimension $n'$. Fix a row embedding $i:p\hookrightarrow n'$. At each place take the $d$th power of the minor $\det(X_{w,i(a),\operatorname{inl}(b)})$ in the positive columns. Use these copies of the minor as the $d$ layers of the joint highest-weight theorem. The rows and columns have no repetitions within a minor, and the chosen columns are all the positive ones. This gives closure within the sign block. Use a constant ordering parameter on the target to give the target closure condition. The theorem gives a nonzero polynomial, harmonic on both sides and jointly highest weight.

The source vacuum has weight $0$ on positive columns and $n'$ on negative columns. Each layer decreases the positive-column weight by $1$ under the swapped oscillator action and leaves the negative-column weight fixed. The total weight is $-d$ on positive columns and $n'$ on negative columns. Applying the theorem on holomorphic data from joint harmonic highest weights to the tensor product over the archimedean places gives holomorphicity of $v_Q$. [A layered product of minors is a joint harmonic highest vector](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean#l60-islayeringjoint_highest_prod_det) · [Joint highest weights at each place give holomorphic Fock data](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l57-prod_mem_holomorphicdata) · [Lean source · Substituting the positive-column minors and the repeated layers](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=62#L54)

### L64 realPairWeil_mem_span_pairedDetProd

Take the positive-column variable matrix $X_w$ of the preceding construction and put $Y_w=\Phi_w(Y)$, where $Y$ is invertible over the number field. Consider the action of the target unitary element $y_w$ in the positive definite group. The compact-group substitution formula replaces each minor by the corresponding selected-row minor of $y_w^{\mathsf T}X_w$, with a global scalar factor.

Since $Y_w$ is invertible, write $y_w^{\mathsf T}=M_wY_w$. Each row after substitution is a linear combination of rows of $Y_wX_w$. Expand each determinant by multilinearity in its rows as a linear combination of selected-row minors of $Y_wX_w$. Multiplying the $d$ copies at each place gives a linear combination of products indexed by row selections $I(w,k)$. Each product is the value of $\operatorname{pairedDetProd}$ for those row selections of $Y_w$. Passing to Fock vectors is linear, so the vector after the target real group action lies in their span. [The determinant character and polynomial substitution for the compact group](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean#l54-realpairweil_polyvector) · [Lean source · Factoring the target matrix and expanding the row determinants](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=75#L64)

### L84 letterPoly_highestVector_holomorphic

At each place take the Weyl highest vector of the specified weight. Expanding the permutation array in its definition gives leading-row minors ordered by $l'_a=c\cdot\operatorname{equivFin}(a)$ with sign $c$. Letter substitution sends column letter $j$ to the column variable of sign $c$ and order $o=j$. Thus the result is a staircase product of minors using only one column sign. A minor of height $j$ occurs $\kappa_\tau(j)$ times. Since $\kappa_\tau(j)=0$ when $j$ exceeds the number of columns of that sign, there are enough columns for all the minors. With only one column sign, the row-count compatibility condition for the positive and negative families holds automatically.

The staircase joint highest-weight theorem gives nonzero, jointly harmonic polynomials at the places, with the following explicit source weights.

$$
u_{\tau,i}=-w_\tau+n'\mathbf1_{s_i=-1}
-s_i\mathbf1_{s_i=c}\sum_{o_i<j<n'}\kappa_\tau(j),
$$

Here $w_\tau$ is the twisting weight at this place. The specified positive-first ordering and the within-sign ordering by $l$ satisfy the hypotheses of the holomorphic-data theorem. Assemble the archimedean places by that theorem to obtain $Q\ne0$ and holomorphicity of $v_Q$ with the stated staircase weight. [Nonvanishing, harmonicity, and highest weight of a staircase product](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l191-staircase_harmonic_highest) · [Lean source · Substituting letters into the Weyl highest vector and applying the staircase theorem](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=92#L79)

### L100 reproducing_formula_modKernel

Let the source space $S$ have rank $n$ and let the target $T=I_{n'}$ be positive definite with $n'>2n$. Take a proper principal modulus $\mathfrak m=(N)$ with $N\ne0$, and assume the finite tame parts of the two characters are trivial. Let $v_0=v_{Q_0}\ne0$ be holomorphic of weight $u$, with $u$ dominant for $K$ under the positive-first order $O$. Assume $m=\operatorname{holMinorsPi}(u)$ is integrable on the real group. Given a coordinate embedding $e:n\hookrightarrow n'$, take the singleton indicator of its matrix $J_e$ modulo $\mathfrak m$ as the finite test function. For each finite target double-coset representative $p$, take a finite polynomial family $Q_{p,i}$ whose vectors span a space containing all target real group translates of $v_0$.

Fix $x$. For a rapidly decreasing source automorphic function $\psi$ that is right invariant under principal level $N$, define the functionals below. [Rapidly decreasing automorphic functions at principal level](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l53-rapidoflevel)

$$
K_x(\psi)=\int\psi(x(h,1))\,m(h)\,dh,\qquad
L_{p,i}(\psi)=\int_{[S]}\psi(g)\theta_{c,b}^{S,T}[1_{J_e},Q_{p,i}](g,(1,p))\,dg .
$$

It suffices to show that every $\psi$ in all the kernels $\ker L_{p,i}$ also lies in $\ker K_x$. The joint evaluation $\psi\mapsto(L_{p,i}(\psi))$ maps into a finite-dimensional coordinate space. The kernel containment makes $K_x$ a well-defined linear functional of this joint evaluation on its image. Extending that functional to the whole coordinate space gives coefficients $a_{p,i}$ independent of $\psi$. [Lean source · Reduction to the common kernel of finitely many functionals](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=112#L100)

Now assume every $L_{p,i}(\psi)=0$. Consider the theta lift from $v_0$ and the singleton finite test function. Decompose an arbitrary target adelic point into a rational point, a finite double-coset representative $p$, a finite right factor in the principal level, and a purely archimedean element. Left rational invariance of the lift removes the first factor. Modulo $\mathfrak m$ the level element is the identity, and the finite character at its determinant is $1$, so the finite test function is unchanged. The archimedean element replaces $v_0$ by $\Omega_{\gamma',0}(1,y)v_0$. Evaluation at the representative $p$ depends linearly on the archimedean data, and this vector belongs to the span of the $v_{Q_{p,i}}$ by hypothesis. Therefore the lifted value at the chosen target point is zero. The point was arbitrary, so the whole lift is zero. [Moving the pure target archimedean action through the integral](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean#l106-pairweil_integrated_right) · [Action of the integral finite unitary group modulo the level](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l67-pairweil_moddatum_kf) · [Lean source · Target decomposition and vanishing from the spanning condition](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=123#L113)

The matrix of the singleton support has left inverse $J_e^{\mathsf T}$, and the indicator has nonzero mass. The proper modulus and the character conditions allow the sharp datum criterion to be applied. The stable-range vanishing theorem then gives vanishing of the real convolution with $k(h)=\langle v_0,\Omega_{\gamma',\gamma}(h,1)v_0\rangle$, provided the kernel is integrable. By holomorphicity of $v_0$, the kernel $k$ is a holomorphic coefficient of weight $u$. Unitarity gives $k(h^{-1})=\overline{k(h)}$. The uniqueness formula for holomorphic principal minors yields $k(h)=k(1)m(h)$. Here $k(1)=\langle v_0,v_0\rangle>0$ and $m$ is integrable by hypothesis. Thus the real convolution vanishes. Cancel $k(1)$ to conclude $K_x(\psi)=0$. This proves the common-kernel containment and gives $K_x=\sum_{p,i}a_{p,i}L_{p,i}$. [The sharp datum criterion for finite data modulo the level](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l451-issharp_moddatum) · [Vanishing of the real convolution from a zero theta lift](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l236-realconv_eq_zero_of_lift_eq_zero) · [The holomorphic coefficient from its identity value and principal minors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l67-isholofweighteq_holminorspi_mul) · [Lean source · Kernel integrability and cancellation of the nonzero squared norm](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=129#L124)

[Lean source](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=129#L100)
