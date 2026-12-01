# Green's cuspidal functions for irreducible polynomials

### L16 labelChar_eq_greenTau

The multiset of normalized factors of a monic irreducible $P$ contains just $P$, with multiplicity one. In the Hall product defining the label function, the sole factor is therefore $\tau_P$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=18#L16)

### L26 isCuspidal_greenTau

The block average preserves total dimension. If the dimension differs from $\deg P$, the rank part $\tau_P$ vanishes. In the matching dimension, $\tau_P$ is a scalar multiple of $C_{\theta_x}$, whose block average for two positive-dimensional diagonal blocks is zero by Green cuspidality. Thus $\tau_P$ is cuspidal. [Cuspidality of the Green function](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean#l107-halliscuspidal_greencuspidal) · [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=27#L23)

### L29 greenTau_eq_zero_of_dim_ne

The definition of $\tau_P$ keeps only the rank $\deg P$ part of the Green cuspidal function. Thus it vanishes on conjugacy classes in every other dimension. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source#L29)

### L35 aroots_map_frobenius_pow

Factor the polynomial over the algebraically closed field $K$ as its leading coefficient times linear factors. Applying the $q^i$-power map to the coefficients commutes with embedding them into the splitting field. The iterated Frobenius is injective, so it sends each factor $X-a$ to $X-a^{q^i}$ with its multiplicity preserved. This gives the multiset equality. The zero polynomial satisfies the equality by the convention for its roots. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=38#L33)

### L42 root_pow_card_pow_pred_eq_one

Let $P$ be irreducible with nonzero constant coefficient, and put $d=\deg P$ and $q=|k|$. Since $d>0$ and $q\ge2$, we have $q^d\ge2$. A root $x$ is nonzero, and the $d$th Frobenius iterate returns $x$. Cancel $x$ from $x^{q^d}=x$ to obtain $x^{q^d-1}=1$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=44#L42)

### L47 rankPart_greenCuspidal_pow

Put $Q=q^d$ and assume $a>0$. To compare the two rank-$d$ parts of the cuspidal functions it suffices to check the naming characters on $z^Q=z$. For $z\ne0$ we have $z^{Q-1}=1$, and the exponent formula for the named character gives $\theta_{x^a,Q}(z)=\theta_{x,Q}(z^a)$. If $z=0$, both sides are zero since $a>0$. The comparison lemma for Green cuspidal functions thus gives equality of the rank-$d$ parts. [Norm formula for the named character](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l48-thetachar_eq_apply_norm_pow) · [Comparison of cuspidal functions](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean#l47-greencuspidal_congr) · [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=53#L46)

### L58 greenTau_eq

Assume $K$ is algebraically closed and $T$ is injective, and $P$ is irreducible with nonzero constant coefficient. The root selected in the definition is some Frobenius power $x^{q^i}$ of any given root $x$. The power formula for named characters moves this power from the root to the argument of the character. The characteristic polynomials used for the Brauer lift have coefficients in $k$, so their multisets of roots are Frobenius-invariant. Raising the arguments to the $q^i$th power just permutes the terms of the root sum. The corresponding rank parts of the Green functions agree, and restoring $(-1)^d$ gives the formula using any root $x$. [Roots of an irreducible polynomial lie in one Frobenius orbit](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean#l95-exists_pow_card_pow_eq_of_root) · [Move the power of the naming root to the character argument](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean#l47-rankpart_greencuspidal_pow) · [Frobenius preserves root multiplicities](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean#l35-aroots_map_frobenius_pow) · [Lean source · Independence of the root](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=63#L55)

### L71 rankInner_greenTau

Let $P,S$ be monic irreducible polynomials with nonzero constant coefficients. Different degrees give zero inner product by rank support. For common degree $d$, take roots $\alpha,\beta$ in $L=\mathbb F_{q^d}$ and let $\chi,\psi$ be their named characters. The formula from L58 computes the two cuspidal functions using these roots.

Let $B_\psi$ be the Brauer class function obtained by summing $\psi$ over characteristic roots. The Green function $C_\psi$ is the Hall product of the pointwise product $B_\psi\mu$ with the constant function $1$. Since the rank-zero part of $B_\psi$ vanishes and $C_\chi$ is cuspidal, the inner product only retains the term in which $B_\psi\mu$ has full rank. Apply the torus averaging formula to this term. For $z\in L^\times$, we have $B_\psi(m_z)=\sum_{i=0}^{d-1}\psi(z^{q^i})$, because the characteristic roots of the multiplication operator $m_z$ are its Frobenius orbit repeated with multiplicity to length $d$. The two factors $(-1)^d$ cancel, giving [Cuspidality reduces the inner product of a Hall product](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean#l33-hallrankinner_mul_of_iscuspidal)

$$
\langle\tau_P,\tau_S\rangle_d
=\sum_{i=0}^{d-1}\frac1{|L^\times|}
\sum_{z\in L^\times}\overline{\chi(z)}\,\psi(z^{q^i}).
$$

The average in the $i$th term is $1$ precisely when $\alpha=\beta^{q^i}$ and is zero otherwise. This follows by multiplicative character orthogonality, since $\psi(z^{q^i})$ is named by $\beta^{q^i}$. The Frobenius orbit of an irreducible root has size equal to its degree, so exactly one $i$ works when $P=S$, and none works otherwise. This proves the orthogonality formula. [Torus average](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l81-rankinner_greencuspidal_mulmu) · [Lean source · Inner product calculation](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=98#L68)

If $P(1)\ne0$, then $\alpha\ne1$, so $\chi$ is nontrivial. Applying torus averaging to the constant function gives $\langle C_\chi,\mu\rangle_d=0$. The Hall product $\mu*1$ is the Hall identity, so its inner product in positive rank is zero. Cuspidality expands $\langle C_\chi,\mu*1\rangle_d$ as $\langle C_\chi,\mu\rangle_d+\langle C_\chi,1\rangle_d$, so the latter inner product is zero as well. The block average of the constant function is the constant $1$. Hence each value of the Hall adjoint with $\tau_P$ is that zero inner product times $(-1)^d$, giving $\operatorname{skew}_d(\tau_P,1)=0$. [Lean source · The adjoint kills the constant function](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=100#L98)

[Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean&view=source&end=100#L71)
