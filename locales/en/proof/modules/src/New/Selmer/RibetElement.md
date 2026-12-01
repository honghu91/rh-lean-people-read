# Coefficient budget for the Ribet determinant

### L36 rowBudget

Let $X$ be the integer from the odd-part length bound and let $c_\ell=v_\ell(D.\mathrm{chosenGroupOrder})+2^{-\ell}$. The budget per unit of row rank is

$$
B_\ell=D.h_2^{27}\big(c_\ell+v_\ell(X)\big)+4D.f\,\operatorname{loss}(D,\ell).
$$

The first term controls the global and auxiliary-place costs. The second controls the crystalline defects of the blocks above $\ell$. [Length bound for the odd part](/proof/notes?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean#l69-exists_length_shaodd_le) · [Lean source · Definition of the budget](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=37#L34)

### L42 obeyingCocycles.mem_selmerModule

Let a cocycle $c$ modulo a nonzero truncation element $a$ obey all matrix-difference relations and the extra relations $L$. Suppose each column $u_x$ is continuous and unramified outside the allowed set. The graph subrepresentation lemma gives $k$ such that every point $((u_x(g)-1)_x+a^kv,c(g))$ lies in a single subrepresentation on which first projection is injective. If $g$ lies in inertia outside the allowed set, every $u_x(g)=1$. Take $v=0$ and compare the graph point with that of the identity, giving $c(g)=0$. [Graph subrepresentation lemma](/proof/notes?file=src%2FNew%2FSelmer%2FBlocksAndCocycles.lean#l22-obeyingcocyclesexists_graph_subrepresentation) · [Lean source · Vanishing on inertia outside the allowed set](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=48#L42)

Fix $g$. By continuity and finiteness of the column family, there is an open neighborhood on which $u_x(h)\equiv u_x(g)\pmod{a^k}$ for every column $u_x$. Choose $v$ so that the graph points have the same first coordinate. Injectivity gives $c(h)=c(g)$, so $c$ is locally constant. This together with the cocycle identity, unramifiedness, and the extra relations gives membership in the Selmer module. [Lean source · Local constancy and membership in the Selmer module](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=50#L47)

[Lean source](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=50#L42)

### L55 isTraceIdeal_withConjInv

Adjoin the conjugate inverses of the inertia and Frobenius elements at each auxiliary place, using the same variable at both copies. For any exponent $i$, conjugate self-duality expresses $\operatorname{tr}u((a^{-c})^i g)$ as $\operatorname{tr}u(a^i(g^c)^{-1})$ times a cyclotomic factor. Cyclicity of trace allows the change in order of the factors. For inertia the cyclotomic factor depends only on $g$. For Frobenius the additional power factor is congruent to $1$ modulo $\ell^\nu$ by the norm condition at the auxiliary place. [Lean source · Trace identities for the conjugate inverse elements](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=63#L52)

Thus a relation for the conjugate inverses equals the original relation times a cyclotomic scalar plus terms that are $\ell^\nu$ times traces. Both contributions already lie in the trace ideal. The variable and characteristic polynomial conditions continue to hold, giving the required trace ideal for the enlarged family. [Lean source · The enlarged set of trace-ideal relations](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=70#L64)

[Lean source](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=70#L55)

### L80 sum_blockLoss_le

Assume the columns have common jumps, extra level, and normalized apt labels multiplied by $(X-1)^t$. Over a sufficiently large coefficient ring, one specified column is the direct sum of a row block of rank $r$ and $t$ Tate lines. On each decomposition group above $\ell$, its row block agrees with a stable lattice in the original row. Restrict to each decomposition group. The column conditions on local type and jumps give a common crystalline test class, and the equivariant embeddings of the blocks put them in the same class. At the designated ramified primes the inertia-label roots give common tame annihilating polynomials. At the other places above $\ell$ the representations are crystalline. The decomposed column embeds into the sum of the blocks, so every actual jump of that column occurs in some block. [A common annihilating polynomial from the inertia labels](/proof/notes?file=src%2FNew%2FSelmer%2FLabelledColumns.lean#l40-exists_inertia_eigenvalues) · [Lean source · Identifying the local types and jumps of the blocks](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=110#L80)

The global crystalline relations are the intersection of the relation conditions at the local groups. Thus the relative length is at most the sum of the local defects. Local duality bounds the torsion cocycle defect of each block by the cup-product defect of its Tate dual. At place $v$, the local bound charges at most $I_v r\operatorname{loss}$ for the row block and at most $I_v\operatorname{loss}/D.t$ for each Tate line, where $I_v$ is the completion-group index. The sets of complex embeddings for distinct places are disjoint, so $\sum_v I_v\le2D.f$. Using $t\le D.t$ and $r\ge1$, the total is at most

$$
(2D.f)\big(r+t/D.t\big)\operatorname{loss}\le4rD.f\,\operatorname{loss}.
$$

[Completion-group index and the number of complex embeddings](/proof/notes?file=src%2FNew%2FSelmer%2FDeterminantBound.lean#l98-iscompletiongroupindex_eq_card_range) · [Lean source · Local duality and the sum of the defects](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=114#L98) · [Local duality bound for torsion cocycles](/proof/notes?file=src%2FNew%2FSelmer%2FRowBalanced.lean#l73-rellength_obeyingcocycles_le) · [Full estimate at one place](/proof/notes?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean#l15-block_defect_le_at_place)

[Lean source](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=114#L80)

### L122 ribet_columns

Let $\mathcal X$ index the genuine lifts. Their normalized column traces are sums of the trace of the twisted row and the traces of $t$ Tate characters. Assume apt labels, an auxiliary twist within its budget, a prime triangle, and a trace ideal with each Hecke complementary factor having value $1$ at $1$. Take a truncation exponent $m_0>\lfloor D.r B_\ell\rfloor$. Fix $\pi\in\mathcal X$ and write $\gamma_\pi$ and $y_\pi$ for the witnesses in the row's Selmer length condition. Use the separating element $a$ from the prime triangle and finitely supported coefficients $\theta_g$ to define

$$
\omega=[\gamma_\pi a]-y_\pi[a]+\ell^{m_0+D.h_2h}\sum_g\theta_g[g],
\qquad
\beta_x=\det\sum_g\omega_g\big(u_x(g)-1\big).
$$

The goal is a multiplier $f$ such that $f\beta$ is in the trace ideal with auxiliary variables $X_j$. At every genuine lift the coefficients of all monomials properly dividing $\prod_jX_j$ must vanish in the corresponding component of $f$. The coefficient $d$ of that product at $\pi$ must satisfy $v_\ell(D.\mathrm{chosenGroupOrder}^3d)\le rB_\ell$. [Lean source · Statement of the coefficient bound](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=133#L116) · [Definition of a Ribet element](/proof/notes?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean#l75-isribetelement)

**Put the columns over a common coefficient ring.** Choose the ring large enough for the column lattices, the coefficients of the complementary factors in the trace ideal, and the row length witnesses. For $x\in\mathcal X$, the matrix span of the row tests its block by matrix units, and the Tate lines give the other one-dimensional tests. This yields nondegeneracy for the candidate block-diagonal representation. By equality of traces and the conjugacy lemma for the trace pairing, choose its column lattice as the direct sum of the twisted row lattice and the Tate lines. For other columns choose any stable lattice. All characteristic polynomial and trace conditions are preserved in these choices. [Lean source · Choosing lattices and identifying the block decompositions](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=169#L134)

**Verify the local relations for the first-order lemma.** The prime triangle gives the separation divisibility for Tate characters at $a$. Add the conjugate inverses of the auxiliary inertia and Frobenius elements to the trace ideal, using the variables of the original places. Every complementary factor has value $1$ at $1$, and the Tate character values on Frobenius are congruent to $1$ modulo $\ell^\nu$, so the complementary evaluations have the same congruence. At a twist place the inertia matrix is annihilated by $(X-1)(X-\psi(g))$. At a designated ramified place away from $\ell$, the inertia root orders divide some $q^d-1$ and hence divide $M_k=D.\mathrm{chosenGroupOrder}$. Thus $X^{M_k}-1$ annihilates inertia there. Remove one $X-1$ factor in each case. The valuations of the remaining factors at $1$ are controlled by $v_\ell(\psi(g)-1)$ and $v_\ell(M_k)$ respectively. [Trace-ideal condition for conjugate inverse elements](/proof/notes?file=src%2FNew%2FSelmer%2FRibetElement.lean#l55-istraceideal_withconjinv) · [The group order absorbs residue-field power differences](/proof/notes?file=src%2FNew%2FSelmer%2FAptTuples.lean#l15-g_pow_sub_one_dvd_chosengrouporder) · [Lean source · Trace ideal, character separation, and annihilating polynomials](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=204#L171)

**Bound the lengths block by block.** For row-block cocycles modulo $\ell^{m_0}$ impose all crystalline relations and vanishing at $\gamma_\pi$ and the triangle inertia elements. The graph subrepresentation gives unramifiedness outside the original allowed set. Vanishing on the triangle inertia removes ramification at the triangle places, so the resulting module is contained in the short Selmer module from the hypothesis. The block defect bounds the length lost by imposing the crystalline relations. The two normalized bounds total at most $r B_\ell<m_0$, giving the strict truncation inequality in the first-order lemma. For a Tate line impose the relations in the order from the triangle and use the valuation of the odd-part integer $X$ to bound the remaining length. [Triangle estimates for a Tate twist](/proof/notes?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean#l28-hastrianglecost_tatetwist) · [Lean source · Length bounds for the row and Tate blocks](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=210#L184)

The first-order Ribet lemma gives $f$ and its coefficient $d$ at the full squarefree monomial, with the coefficients of its proper divisors zero. Each genuine lift has a trivial Tate line. All matrix differences vanish on that line, so $\beta$ vanishes at these lifts. Sum the valuation costs from local inertia, the prime triangle, the odd part, and the common integer. After using the designated-place count, the auxiliary inertia budget, $h\le v_\ell(D.\mathrm{chosenGroupOrder})$, and $t\le D.t$, the coefficient comparison uses $4+D.t(2+10D.f+6D.h_2^{22})+D.h_2^{22}+D.h_2\le D.h_2^{27}$. This bounds those costs by $rD.h_2^{27}(c_\ell+v_\ell(X))$. The total block defect is at most $4rD.f\,\operatorname{loss}(D,\ell)$. Consequently $v_\ell(D.\mathrm{chosenGroupOrder}^3d)\le rB_\ell$. [Lean source · Combining the valuation budgets](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=223#L209) · [First-order Ribet lemma](/proof/notes?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean#l91-ribet_first_order)

[Lean source](/?file=src%2FNew%2FSelmer%2FRibetElement.lean&view=source&end=223#L122)
