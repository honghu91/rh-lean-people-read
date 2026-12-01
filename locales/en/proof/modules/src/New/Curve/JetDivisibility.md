# Killing Frobenius couplings and bounding Schur jets

### L24 exists_null_coupling_frames

Given row families $Y$ at each place and an integral element $\theta$, choose integral matrices $M_{\sigma,h}$ so that the Frobenius pairings of the transformed rows vanish under every ring map to characteristic $p$ with $\theta=0$. A pair with first height one is exempt if the first place is exceptional, or if the second height is also one and the second place is exceptional. For a pairing $\sigma\mapsto\sigma'=\operatorname{pr}_e(\sigma)$, impose a linear condition modulo $\theta^{1/p^e}$ at $\sigma$, or modulo $\theta$ at $\sigma'$. In the first option take roots of the second endpoint's coefficients to obtain a linear congruence at the first endpoint, then take the Frobenius power in the quotient. For first height one, choose the cheaper of its cost $t_\sigma/p^e$ and the opposite cost $r_{\sigma'}+t_{\sigma'}$. For first height different from one and second height one, impose one condition on each row at the first endpoint, at cost $r_\sigma/p^e$. When both heights differ from one, choose the endpoint of lower total cost $\min(B_\sigma/p^e,B_{\sigma'})$. The sum is exactly $\mathrm{couplingCount}$. [Definition of the coupling cost](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l69-couplingcount) · [Lean source · choosing congruences by heights and endpoint costs](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=37#L20)

Express each selected congruence as a row-vector dot product divisible by the required modulus. For all conditions at a fixed place and height, the determinant divisibility lemma gives an integral row transformation $M_{\sigma,h}$. The product of the moduli divides its determinant, so the determinant norm is at least the product of their norms. Raising to the column counts yields a total determinant product at least $|\theta|^{\sum_{e,\sigma}\mathrm{couplingCount}}$, since $|\theta^{1/p^e}|=|\theta|^{1/p^e}$. Under any ring map to characteristic $p$ with $\theta=0$, the heights of the two rows give the congruence at the selected endpoint. Frobenius commutes with sums, and linearity distributes the unrestrained endpoint's row combination. Every nonexempt pairing therefore vanishes. [Determinant divisibility for integral congruence conditions](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l68-indexdvdof_det_dvd) · [Lean source · computing the determinant norm product and checking the pairings](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=53#L38)

[Lean source](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=53#L24)

### L65 norm_schurJet_le

Assume the shape fits the two ranks. Let $N$ be the target rank, $B$ the number of boxes, $m$ the sum of the integer charges $g$ in the boxes of the output Weyl tableau, and $C=\sum_{e,\sigma}\mathrm{couplingCount}$. Regard taking the jet along a test polynomial as an additive functional. By the integral Weyl basis coordinate property, the Schur coordinate norm is controlled by the coefficient norms after applying the functional to the coefficients of the Schur expansion. Choose an evaluation of the row variables in the valuation ring that controls this maximum by the norm of the evaluated polynomial. To do so, normalize by a coefficient of maximal norm and use the infinite residue field to choose a nonzero value of the reduction. [Controlling Weyl coordinates by polynomial coefficients](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l98-polyrepcoord_mem_of_coeff_mem) · [Evaluation attaining the maximal coefficient norm](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l67-exists_val_coeff_le_val_eval) · [Lean source · passing from polynomial coefficients to a valuation-ring evaluation](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=77#L58)

Use the coupling-killing row frames to transform these rows integrally, and multiply the row factor for each box of charge $g$ by $p^g$. The row transformations kill the nonexempt pairings. For an exempt pairing at least one endpoint has positive charge, so it also vanishes in characteristic $p$. This gives a linear substitution with all required pairings zero. By the null-cone integrality hypothesis, the degree-$B$ coefficients of $\Theta$ under substitution at scale $\varpi$ are integral. On the tableau minors the same transformation factors out a determinant product whose norm is at least [Row frames killing the pairings](/proof/notes?file=src%2FNew%2FCurve%2FJetDivisibility.lean#l24-exists_null_coupling_frames) · [The null-cone integrality condition](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l101-isintegralonnullcone)

$$
|\theta|^C\,|\varpi|^B\,p^{-m}.
$$

The three factors are the determinant bound, homogeneity of degree $B$, and the sum of the charges over the boxes. [Lean source · inserting the charges and verifying vanishing and the determinant bound](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=94#L77)

By the jet chain rule for linear substitution, the transformed jet is a sum of total degree $B$ monomial derivatives. The contribution of a multi-index $\alpha$ is an integral coefficient times $\alpha!$, of norm at most $|\alpha!|_p$. Use the factorial valuation bound $\sum_i v_p(\alpha_i!)\ge B/(p-1)-|\Phi|N^3(\lfloor\log_p B\rfloor+1)$, where the integer logarithm term is zero for $B=0$ by the natural-number logarithm convention in Lean, and there are at most $|\Phi|N^3$ transformed variables. Apply the ultrametric triangle inequality to the finite sum and divide by the positive lower bound for the extracted factor. Substituting $|\varpi|=p^{-\rho}$ and $|\theta|=p^\omega$ gives [The jet chain rule for linear substitution](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean#l40-jet_subst_linearseries)

$$
|\operatorname{SchurJet}_{i'i}|
\le p^{m-\left((1/(p-1)-\rho)B+\omega C
-|\Phi|N^3(\lfloor\log_p B\rfloor+1)\right)} .
$$

[Lean source · expanding the minors, estimating factorials, and cancelling the common factor](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=111#L89)

[Lean source](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=111#L65)
