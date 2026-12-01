# Hecke eigenquotients, crystalline periods, and Hodge–Tate weights

### L18 IsEigenQuotient

Write $K=\overline{\mathbb Q}_\ell$. The $\mathbb Q_\ell$-linear maps $F_i:V_i\to K^N$ must intertwine $\rho_i$ and $r$, have images whose joint span is $K^N$, and satisfy $F_iT_{i,s}=\theta(s)F_i$. Any family of $\mathbb Q_\ell$-linear maps $f_i$ into a $K$-vector space satisfying the same eigenvalue relation must factor as $\varphi F_i$ for one $K$-linear $\varphi$. The spanning condition makes $\varphi$ unique. [Lean source](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=22#L18)

### L29 exists_isEigenQuotient

Let $K=\overline{\mathbb Q}_\ell$ and $W=K\otimes_{\mathbb Q_\ell}\bigoplus_i V_i$, and put $G_i(x)=1\otimes\iota_i(x)$. Let $S$ be the linear span of the elements
$$
G_i(T_{i,s}x)-\theta(s)G_i(x)
$$
Choose a finite basis of $W/S$ and identify it with $K^N$. Let $F_i$ be the images of $G_i$ under the quotient map in these coordinates. The vectors $G_i(x)$ span $W$ over $K$, so $F_i(x)$ span $K^N$. Modulo $S$ all the displayed differences vanish, giving the eigenvalue relations. If a family $f_i$ satisfies the relations, the direct sum and scalar extension properties give a linear map on $W$. It annihilates the generators of $S$ and descends to $W/S$, giving the factorization.

Because $T_{i,s}$ commutes with $\rho_i(g)$, the maps $F_i\circ\rho_i(g)$ satisfy the same eigenvalue conditions. They induce $R(g)$ with $R(g)F_i(x)=F_i(\rho_i(g)x)$. Compare on the spanning vectors to get $R(1)=1$ and $R(gh)=R(g)R(h)$, so the identities hold everywhere and $R(g^{-1})$ is inverse to $R(g)$. Taking matrices gives the required representation $r(g)$. The vectors $y$ for which $g\mapsto R(g)y$ is continuous form a $K$-linear subspace. The continuity hypothesis puts all $F_i(x)$ in it, so it is the whole space. Applying this to the standard basis gives continuity of each matrix entry and hence continuity of $r$. [Lean source](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=44#L29)

### L51 IsEigenQuotient.isCrystalline

By `isAdmissible_of_one_tmul_mem_span` it suffices to show for every target vector $y$ that $1\otimes y$ belongs to the span of invariant periods. This condition holds at zero and is closed under addition. The spanning hypothesis of the eigenquotient reduces it to $y=cF_i(x)$. The intertwining condition gives equivariance of $cF_i$. For crystalline $\rho_i$, use `baseChange_mem_span_fixedPeriods` to map $1\otimes x$ to $1\otimes cF_i(x)$, in the span of the target invariant periods. Span induction gives the claim for every $y$. [Equivariant maps preserve the span of invariant periods](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l100-isadmissiblebasechange_mem_span_fixedperiods) · [Lean source](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=54#L51)

### L57 IsEigenQuotient.isKilledBy

The lemma `IsEigenQuotient.isCrystalline` gives crystallinity of the target representation, hence potential crystallinity and a linearized Frobenius. Write $\Phi=\mathrm{linearFrob}(r,g,f)$. By tensor linearity and the spanning property of $F_i(V_i)$, to test that $\sum_{k\in s}m_k\theta(t_k)\Phi^{d_k}$ is zero it suffices to use $a\otimes cF_i(x)$. Restrict $\varphi=cF_i$ to $\mathbb Z_\ell$-linearity and extend to the period tensor product. The test vector is the image of $a\otimes x$ under the extension of $\varphi$.

By `linearFrob_pow`, $\Phi^{d_k}$ is Frobenius for $(g^{d_k},d_k f)$. By equivariance of $\varphi$ and `baseChange_linearFrob`, it can act on the source before $\varphi$. The relation $F_iT_{i,t_k}=\theta(t_k)F_i$ holds on pure tensors and then by additivity. Thus the target coefficient $m_k\theta(t_k)$ can be replaced by the extension of the source operator $m_k T_{i,t_k}$ before $\varphi$. The target polynomial on the test vector is therefore the image of the source zero relation under the extension of $\varphi$, hence zero. [Lean source](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=67#L57)

### L72 IsEigenQuotient.exists_word_kill_of_jump_eq_zero

Write $K=\overline{\mathbb Q}_\ell$ and $\eta=a\circ\theta$. For an integer $v$, let $W_v$ be the product over the $V_i$ of their spaces of Hodge–Tate forms of weight $v$. For a word $L$, let $\Phi_v(L)$ act on component $i$ by precomposition with $\prod_{s\in L}T_{i,s}$. The operators commute with $\rho_i$ and thus this preserves weights. Precomposition reverses the operator order, so $\Phi_v([s])\Phi_v(L)=\Phi_v(L\mathbin{+\!\!+}[s])$, where the right-hand word appends $s$. The single-letter operators commute because the $T_{i,s}$ do.

Suppose $f\in W_u$ satisfies $\Phi_u([s])f=\eta(s)f$ for every $s$. Equip $\mathbb C_\ell$ with its $K$-scalar action via $\gamma$. The identity $\gamma(x)=a(x)$ makes the eigenvalue relation $f_i(T_{i,s}x)=\gamma(\theta(s))f_i(x)$. Each $f_i$ extends to $\mathbb Q_\ell$-linearity by localization along $\mathbb Z_\ell\to\mathbb Q_\ell$. The eigenquotient universal property gives a $\gamma$-semilinear form $\varphi$ with $\varphi F_i=f_i$. The weight condition on $f_i$ and equivariance of $F_i$ give weight $u$ for $\varphi$ on the spanning vectors. By `mem_hodgeTateMaps_of_span` this holds on the whole space. The jump is zero, so `jump_eq_zero_iff` gives $\varphi=0$ and hence $f=0$. Apply `exists_words_comb_eq_zero` to finite-dimensional $W_u$. This gives finitely supported $c_L$ with $\sum_L c_L\prod_{s\in L}\eta(s)=1$ and $\sum_Lc_L\Phi_u(L)=0$. [The weight condition extends from the spanning vectors](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l39-mem_hodgetatemaps_of_span) · [Operator annihilation when the common eigenspace is zero](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l116-exists_words_comb_eq_zero)

Fix $i$ and use `exists_isHodgeTateFrame` to obtain a $\mathbb C_\ell$-basis $b_j$ of semilinear forms of weights $w_j$. On $\mathbb C_\ell\otimes_{\mathbb Z_\ell}V_i$ the pairing is $\langle e\otimes x,b_j\rangle=e\,b_j(x)$ on pure tensors. Let $c(T_i)$ be the operator in the statement. Moving it from the vector to the form gives
$$
\langle c(T_i)y,b_j\rangle=\langle y,z_j\rangle ,
$$
Here $z_j$ is component $i$ of the result of applying $\sum_L c_L\Phi_{w_j}(L)$ to the family supported at $i$ with component $b_j$. The identity holds on pure tensors by definition, and $z_j$ retains weight $w_j$. If $w_j=u$, the annihilating relation gives $z_j=0$. If $w_j\ne u$, express $y$ as a finite sum of pure tensors and use the weight relations of $z_j$ on all the vectors in one sufficiently small identity neighborhood of $\Gamma$. Then $\langle y,z_j\rangle$ satisfies two cyclotomic twists, from weight $u$ of $y$ and weight $w_j$ of $z_j$. By `nhds_one_le_map_nearOne` and `tate_eq_zero_of_chi_twist` the different weights force the pairing to vanish. Every linear functional on the tensor product comes from a semilinear form by the scalar extension property and localization along $\mathbb Z_\ell\to\mathbb Q_\ell$. Testing on the basis $b_j$ therefore tests the entire dual, giving $c(T_i)y=0$. [Lean source](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=101#L72)
