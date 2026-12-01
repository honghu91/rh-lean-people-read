# Integral rows with bounded conjugates from the algebraic end period

Obtain the initial rows by descending and restricting forms on the larger definite group. Move the lift-chain pairing to the last rows of the two grids. At the definite end the period is a finite sum of algebraic pairings. Clearing the denominators and bounding this sum gives the integral spanning rows used in the main inequality. [Level averaging in the first column](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l242-dataexists_istidy_diagonalperiodform_eq) · [Nondegeneracy of restriction from the larger side](/proof/notes?file=src%2FNew%2FExchange%2FRowsReached.lean#l142-dataeq_zero_of_orthogonal_gridlevelforms)

### L23 Data.exists_isTidy_integral_eq_gridPeriod

Choose a real point $g$ at which restriction detects all forms on the smaller side. Restrict there and project to the chosen level on $Y_0$, defining a linear map $r_0$. On the larger side $Z$, first descend along the untwisted first column by $I^Z_0$, and then restrict, setting $r=r_0 I^Z_0$. The descent on the larger side is surjective. By the restriction pairing identity, if $y$ is orthogonal to the image of $r$, then $y$ pairs to zero against the restrictions of all forms at the same level on the larger side. The choice of $g$ forces $y=0$. The chosen level space on the smaller side is finite-dimensional, so $r$ is surjective. Both maps in the construction of $r$ are independent of the twist. [Surjectivity of the first-column descent](/proof/notes?file=src%2FNew%2FExchange%2FRowsReached.lean#l39-datagridlevelforms_eq_map_iotaplus) · [Pairing identity for restriction](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l47-dataexists_restrict_bordered) · [Lean source · Surjectivity from the vanishing orthogonal complement](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=33#L19)

Pair $\Xi$ with the lift chain of $r\phi$. The first-column bilinear adjointness identity moves the lift to the $\Xi$ side, yielding a pairing of $I^V_0\Xi$ with $r\phi$ on $Y_0$. The level index accounts for the triangle group orders, and level invariance allows $\overline{I^V_0\Xi}$ as the test form in the restriction identity. The pairing is now a restriction period of the two first-column descents at the starting point. First-column level averaging gives data $\Lambda_\vartheta$ of order $4m$ and a normalization $\alpha$ independent of $\vartheta$. Thus

$$
[K_0:\mathrm{levelY}(\vartheta,m)]\!
\int \Xi\,\mathrm{liftChainY}_\vartheta(r\phi)
=\alpha\,\mathrm{gridPeriod}(\Lambda_\vartheta;\Xi,\phi;g).
$$

[Adjointness of first-column lift and descent](/proof/notes?file=src%2FNew%2FExchange%2FRowsReached.lean#l21-dataiotaplus_adjoint_weightedchain) · [Lean source · Combining the period identities on the two sides](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=40#L34)

[Lean source](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=40#L23)

### L44 Data.HasRoute

A route from path $i$ to path $j$ of cost $k$ provides nonzero denominators $d(\vartheta)$ depending only on the twist, with cost at most $k$ squares. For each family of tidy starting data of order $n$, one can choose tidy terminal data of order $n+k$. For any function $T$, suppose that, at each real point $g$, the terminal periods equal $\beta(g)T(\vartheta,\Xi,\phi)$ for all twists and inputs, with a single $\beta(g)$ for that point. The starting periods then have the same form with $T/d(\vartheta)$ in place of $T$, and the scalar may change. [Definition of the cost in squares](/proof/notes?file=src%2FNew%2FExchange%2FCostOfSquares.lean#l17-datacostssquares) · [The two conditions on tidy data](/proof/notes?file=src%2FNew%2FExchange%2FGridMove.lean#l73-dataistidy) · [Lean source · Quantifiers in the route condition](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=47#L42)

### L52 Data.hasRoute_succ

Assume $j<m$. In each grid move one descent past the $j$ lifts in row $j$. This raises the order by $2j$ in each grid and introduces denominators $c_1^V,c_1^Z$, each of cost at most $j$. The two descents are now adjacent to the diagonal period at stage $j$. Identify the spaces at the subdiagonal entries $V_{j+1,j}$ and $Z_{j,j+1}$ and use the diagonal identification obtained by adjoining a line. The seesaw formula exchanges the sides in the period. Reindexing preserves height, and a harmonic polynomial is a finite sum of products of polynomials on the two sides, so the identity applies termwise to the periods of moderate growth. [Moving a descent across a row](/proof/notes?file=src%2FNew%2FExchange%2FRowLadder.lean#l40-datadescent_past_gridpathmap) · [Lean source · Reindexing, growth, and the first seesaw exchange](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=85#L53)

Flip the rank-one kernel moved to the other side. The flip identity replaces the finite point datum $\mathbf1_{\{x\}}$ by its Fourier transform $\sum_k\psi(\operatorname{tr}(kx))\mathbf1_{\{k\}}$, and the infinite-place polynomial by the signed conjugate transpose. Multiply the extra line coordinate by the prescribed modulus unit. The factor $c_{\rm flip}$ satisfies $|c_{\rm flip}|^2=|R|^{-n_{\rm mid}}$, where $R$ is the residue ring of the grid and $n_{\rm mid}$ is the rank of the identified space. This costs zero squares. Move the finite Fourier sum outside the integral by linearity. The square move then replaces the data with the Fourier block by data at stage $j+1$, raising the order by two with an additional denominator $c_3$ of cost at most one. A second seesaw identity identifies the resulting diagonal period, and the twist-independent coefficients are absorbed into the new $\beta(g)$. The denominator and its cost are

$$
d(\vartheta)
=c_1^V(\vartheta)c_1^Z(\vartheta)c_3(\vartheta)c_{\rm flip}(\vartheta)^{-1},
\qquad
\operatorname{cost}(d)\le 2j+1\le4j+2 .
$$

The order increases by exactly $4j+2$. This gives the route in L44. [The rank-one kernel flip](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l342-exists_modkernel_flip_line) · [The square move for point data](/proof/notes?file=src%2FNew%2FExchange%2FGridMove.lean#l242-dataistidyexists_square_move) · [Lean source · Fourier expansion and the period exchange](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=104#L86)

[Lean source](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=104#L52)

### L109 Data.gridPeriod_climb

From path $0$ to itself take the identity change of data, denominator $1$, and cost zero. Having reached path $j$, apply L52. The last step first replaces the final $T$ by $T/d$. The induction hypothesis makes the resulting expression $(T/d)/c=T/(dc)$. The costs in squares and the increases in order are additive in the bounds. The recurrence is $2j^2+(4j+2)=2(j+1)^2$, so the route reaches any $j\le m$ at cost $2j^2$. [Lean source · Composing the routes and adding the costs](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=114#L106)

[Lean source](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=116#L109)

### L120 Data.exists_mul_endPeriod_mem_embValRing

Take tidy end data of arbitrary order. Assume both inputs are fixed by their respective end levels and their Weyl gauges at every finite adelic point are at most $1$ under the chosen $p$-adic embedding. At representatives integral above $p$, this bounds the Weyl coordinates in absolute value by $1$. Assume $p\nmid q_\vartheta$, where $q_\vartheta=\mathrm{levelNorm}(\vartheta)$. We seek a positive integer $N$ depending only on $D$ such that $N\,\mathrm{endPeriod}$ is integral at every such embedding. [Weyl gauge at an integral group element](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l44-weylgauge_le_one_iff)

**Clearing denominators at each stage.** Set $a=g_{\rm prod}^{b_1}$. Then $q_\vartheta a$ belongs to the grid modulus ideal. For an edge of ranks $n,n'$ with $B_j$ boxes in the truncated diagram, multiplying the vacuum point datum by $a^{2fnn'}$ places it in the standard data module. A further factor $(aP.d)^{B_j}$ makes the theta jet send vectors with integral Weyl coordinates to integral vectors. The ranks and box counts have uniform upper bounds. Choose one integer $J$ divisible by the required factors on every edge. Induction preserves integrality after multiplying each stage-$j$ output by $J^j$. [Clearing denominators in the finite data](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l121-parameterssmul_vacuumdatum_mem_standarddata) · [Preservation of Weyl integrality by the jet](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l148-parametersmem_raises_of_dvd) · [Lean source · A common integer for both chains](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=135#L124)

**The final algebraic pairing.** Pair the two end vectors using the integral branching matrix. Compare the Weyl coordinates at the block point with those at the corresponding point on the smaller side. The extra line contributes a determinant factor of exponent $mL_\tau$, with $L_\tau$ from the equivariance of the branching pairing. The flip unit is a quotient of an element by its conjugate. For either sign of the exponent, use the corresponding direction of the integrality bound. The factor $(g_{\rm prod}^{b_1}N_1)^{m|L_\tau|}$ clears the denominator from the base modulus and conductor. The twist level norm is a unit at $p$. Thus take

$$
N=J^{2m}\prod_\tau(g_{\rm prod}^{b_1}N_1)^{m|L_\tau|}.
$$

The rank, box count, branching exponent, and modulus bounds give $\log N\le x^{99}b^2$. The class stabilizers at the end levels are trivial, so the end period expands into an ordinary finite sum. The coefficients in the short-sum expansion of the tidy data are zero or roots of unity. Multiplication by $N$ makes every pairing term integral, and the finite sum is integral. [Finite-sum expansion of the end period](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l138-dataendperiod_mem) · [Lean source · Pairing, both exponent signs, and removing the twist norm](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=151#L136)

[Lean source](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=151#L120)

### L156 Data.endPeriod_le

Take the trivial twist and any complex field automorphism $\sigma$. Suppose the tidy end data have order $4m+2m^2$ and that after applying $\sigma$ the squared Weyl norms of the input values are at most $B_V,B_Z$ on the two sides. Set $G=\exp(x^{99}b^2)$. Each last-row level contains a suitable principal congruence subgroup, giving at most $G$ standard double cosets. A finite Fourier expansion expresses the point data as a finite combination of vacuum translates. The sum of the absolute values of their conjugate coefficients is at most the number of matrices over the relevant residue ring. Insert this bound into the conjugate jet norm estimate. With the box counts and scale inequalities, each step increases the Weyl norm by a factor at most $G$. At stage $j$ the vector norms on the two sides are therefore at most $G^j\sqrt{B_V}$ and $G^j\sqrt{B_Z}$. [Conjugate jet norm estimate for a finite combination](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l47-parametersnorm_jet_le_of_isadmissiblecomb)

The integral branching pairing has the same matrix after applying any $\sigma$. Its operator bound multiplies the two terminal norms. In the expansion of the end period, the order $4m+2m^2$ of the tidy data bounds the number of terms in the short sum, and one then multiplies by the double coset counts at the various levels. Bound each count by $G$. The term count bound, the branching matrix bound, and the growth factors for the two chains have product with logarithm at most $x^{200}b^2$. Thus

$$
|\sigma(\mathrm{endPeriod})|
\le \exp(x^{200}b^2)\sqrt{B_V}\sqrt{B_Z}.
$$

[Bound for the conjugate coefficients of the vacuum combination](/proof/notes?file=src%2FNew%2FExchange%2FCrudeModularData.lean#l133-parametersisadmissiblecomb_vacuumdatum) · [Lean source · The stagewise norms, end pairing, and number of terms](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=184#L153)

### L191 Data.crude_rows

**Reducing the lift pairing to the algebraic period.** By L23 choose the surjection $r$ and the starting period formula. Use L109 to move the starting data to path $m$, obtaining tidy terminal data $\Phi_\vartheta$ of order $4m+2m^2$ and a nonzero denominator $c(\vartheta)$ costing at most $2m^2$ squares. At the definite end the grid period is the algebraic period times a common scalar. The original lift pairing times the level index therefore equals $\beta\,\mathrm{endPeriod}(\Phi_\vartheta;\Xi,\phi)/c(\vartheta)$, with $\beta$ independent of the twist and the test inputs. Choose a spanning family $\phi$ on the larger definite side, integral everywhere and with all squared conjugate norms at most $G=\exp(x^{99}b^2)$. This uses the triviality of the class stabilizers at the principal level and the short basis lemma. [Comparison at the end of the grid](/proof/notes?file=src%2FNew%2FExchange%2FGridFirstColumns.lean#l110-datagridperiod_eq_endperiod) · [An integral and bounded spanning family](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l105-span_isshort_eq_top) · [Lean source · Choosing the data and the spanning family](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=214#L186)

**Testing each output coordinate.** Let $A$ be the integral dual pairing matrix for the opposite weights. Choose an integer matrix $C$ with $CA=H I$, where $H>0$ is the hook number. Fix an output representative $h$ and a dual vector $v$. Take the algebraic delta form supported on the double coset of $h$ and view it as the test form $\Xi=\Xi(\vartheta,h,v)$ on the smaller side. It is fixed by the end level. Express the Petersson integral as an algebraic class integral, multiply by the level index, and evaluate the class sum at the one supporting class. This pairs the output value with $v^{\mathsf T}A$. Choose nonzero $t$ with $t\beta=\beta/\beta$, taking the ratio to be zero when $\beta=0$ as in Lean. Let $d_W$ be the number of Weyl coordinates and $N$ the denominator from L120. For an integer $\eta$ set $y_\eta=(t c(1)\eta N/d_W)r\phi$. The resulting identity is

$$
v^{\mathsf T}A
\bigl[(c(\vartheta)/c(1))\,\iota_\vartheta y_\eta\bigr](h)
=\eta(\beta/\beta)N\,\mathrm{endPeriod}(\Phi_\vartheta;\Xi,\phi).
$$

[Integral dual pairing and its isometry](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FDualWeights.lean#l14-exists_dual_pairing_of_ishcparam) · [Lean source · The level of the delta form and its class sum](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=228#L215)

**Integrality and conjugate bounds.** Take $\eta=H$. At each embedding with $p\nmid q_\vartheta$, use a row of $C$ as test vector at a representative integral above $p$. Its integral coordinates and the gauge bound for delta forms allow L120. By $CA=HI$, the left side is $H$ times the corresponding output coordinate. Since $H\ne0$, cancel the common factor in the field. The coordinate equals $(\beta/\beta)N\,\mathrm{endPeriod}$, which belongs to the valuation ring. This holds at every such representative and coordinate, proving integrality of the level form. Now put $\vartheta=1$. Fix $\sigma,h$ and let $s$ be the Weyl norm of the conjugated output vector. By the dual pairing isometry, choose $w$ of norm $s$ whose $A$-pairing with the conjugated output is $s^2$. Substitute $v=\sigma^{-1}w$ into the identity and apply $\sigma$. The two input norms in L156 are bounded by $s,\sqrt G$, giving

$$
s^2\le HN\,\exp(x^{200}b^2)\sqrt G\,s .
$$

If $s>0$, divide by $s$ and apply the hook number bound and the bounds for $N$ and $G$ to get $s^2\le\exp(x_1^2 b^2)$. The bound holds directly for $s=0$. The coefficient defining $y_H$ is nonzero. Since $r$ is surjective, these integral and bounded rows span the chosen level space on the smaller side. [Testing gauges at integral group points](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l68-weylgauge_le_one_of_integralabove) · [Integrality bound for the delta form](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l107-weylgauge_deltaform_le) · [Squared norm bound for the delta form](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l119-weylnormsq_deltaform_le) · [Hook number bound](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l112-hooknumber_le) · [Lean source · Recovering integral coordinates from the pairing](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=235#L229) · [Lean source · Testing with a vector of the same norm and taking the final bound](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=247#L236)

[Lean source](/?file=src%2FNew%2FExchange%2FCrudeRows.lean&view=source&end=247#L191)
