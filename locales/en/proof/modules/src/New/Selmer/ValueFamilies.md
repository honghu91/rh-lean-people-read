# Families of twisted L-values and their integral interpolation

### L30 Data.Pair.exists_isIntegralMeasure

For a ramified pair $p=(\nu,z)$, construct a value function $F$, an index set $K\subseteq\{0,1\}$, and an exponent $m$, with $F(1)\ne0$. For a fixed twist modulus, $F(\vartheta)$ is a finite linear combination of evaluations $\vartheta(u_a)$, with coefficients integral away from that modulus. Enlarging the modulus while preserving the character and its local data changes $F$ by the Euler factors at the added places. For genuine twists we have

$$
F(\vartheta)=F(1)\,\mathrm N(Q)^m\,\operatorname{ratio}(\vartheta)^{m+1}.
$$

[Lean source · Statement of the interpolation and norm relations](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=34#L23) · [Integral interpolation condition](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l25-datatamecharisintegralmeasure)

If $z>1$, take $F$ to be the integral algebraic part, $K=\{0\}$, and $m=0$. The lemmas for the integral algebraic part give interpolation and nonvanishing. Enlarging the modulus removes Euler factors at the new place and its conjugate. The two character values are inverses, giving the factor $\prod_{\epsilon=\pm1}(1-y^\epsilon/q_v^z)$. The formula for the algebraic part also gives the ratio to the trivial twist. [Integral interpolation of the algebraic part](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l94-datapairisintegralmeasure_intalgpart) · [Nonvanishing of the integral algebraic part](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l137-datapairintalgpart_ne_zero) · [Lean source · The branch $z>1$](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=49#L35)

If $z=1$, use the rank-two determinant period $\Lambda(\vartheta)$. Integrality of class sums and divisibility for the class automorphism orders give a common multiplier $M_k N$ for which $M_k N\Lambda(\vartheta)$ interpolates by class sums with integral coefficients at fixed modulus. Put $F(\vartheta)=|M_k N\Lambda(\vartheta)|^2$. Conjugation of a finite character gives its inverse, so the squared modulus still has integral interpolation. Multiply the period formula for inserting a place by its conjugate to get the Euler factors for $K=\{0,1\}$. The period formula in terms of $L$-values gives $m=1$, with an extra factor $\mathrm N(Q)$ and the square of the $L$-value ratio. The period at the trivial twist is nonzero. [Integral interpolation of the squared modulus](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l31-datatamecharisintegralmeasurenorm_sq) · [Determinant period on inserting a place](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l55-detperiod_insert) · [Lean source · The period and integral interpolation at $z=1$](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=72#L50) · [Lean source · Euler factors and the ratio](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=80#L73)

[Lean source](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=80#L30)

### L82 coprime_q_of_isAuxiliary

The norm $q_w$ of each auxiliary place $w$ is prime. If $q_w$ divided $\ell D.gProd D.N$, the product would belong to the underlying prime ideal, putting $w$ in the excluded set. Each $q_w$ is therefore coprime to the product. Multiplying the norms gives the separate coprimality statements with $\ell$ and with $D.gProd D.N$. [Lean source · Coprimality of the auxiliary norms](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=85#L82)

### L89 tameCharOfAuxiliary

Package a weight-zero tame character with modulus contained in the auxiliary set $I$ as a $D.\mathrm{TameChar}$ with place set $I$. The original character gives the unramifiedness condition, and the preceding result gives the coprimality condition on the level norm. [Lean source · Tame character at an auxiliary level](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=90#L87)

### L92 invAvatar_eq_of_artinMap_eq

Suppose the Artin map sends the finite idele $x$ to the class of $g$ in the abelianization. The $\ell$-adic avatar of a weight-zero character has value at $g$ given by the finite part of its base change at $x$, embedded via $\iota_\ell$. Inverting gives $\tau.\mathrm{invAvatar}(g)=\iota_\ell(\tau_{\rm bc}(x))^{-1}$. [Lean source · Evaluating the inverse avatar through the Artin map](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=95#L92)

### L97 exists_tameChar_invAvatar_eq

Take an auxiliary set $I$ and a Galois character $\psi$ coming from $U(1)$. Restrict the idele lift to the unitary group and transport it back to the complex numbers by $\iota_\ell^{-1}$. It is trivial on rational unitary points and on units away from the modulus, and at a place of $I$ depends only on the residue class. Thus it factors through the unitary quotient at this modulus and gives a weight-zero tame character. Take its inverse so that the inverse avatar evaluated through the Artin map agrees with the original idele lift. Both characters factor through the abelianization, and surjectivity of the Artin map onto the abelianization proves equality of the characters. [Lean source · Descending the character through the unitary quotient](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=106#L97)

### L111 exists_isFamily

Fix the ramified pair, a twist sign $s$, and a chosen ramified place $w$ away from $\ell$. Integral interpolation writes $F$ as a finite sum for each auxiliary set $I$. Write each unitary evaluation point as an idele $y_a$ divided by its conjugate. The Artin correspondence gives the following sum. Any Galois representative of an Artin class can be used, since the character factors through the abelianization.

$$
\operatorname{val}(I,\chi)
=\sum_a \iota_\ell(c_a)\,\chi\bigl(\operatorname{Artin}(y_a)^{-s}\bigr).
$$

Since the norm of $I$ is coprime to $\ell$, every coefficient $c_a$ is integral at $\ell$. When $\chi$ is the inverse avatar of a tame character, $\operatorname{val}$ is the corresponding value of $F$. The trivial character on the empty set gives $F(1)\ne0$. [Lean source · Interpolation on the Galois side](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=131#L108)

Let $\nu_{k,\epsilon}$ be the avatar of the algebraic character formed from the $\epsilon$-th power of the original Hecke character and the absolute-value twist $|\cdot|^{-(z-k)}$. On adding a place, the Euler factors take the form $1-\nu_{k,\epsilon}(\phi)\chi(\phi)^{\pm1}$ with the corresponding signs. If every test valuation is at most $c$, the valuation bound for the product gives an increase of at most $8c$ for $\operatorname{val}$. At the chosen place $w$, the class of a tame inertia generator is the Artin image of a local unit whose reduction generates the residue-field units. Ramification makes the value of $\nu_{k,\epsilon}$ on that element a nontrivial $(\mathrm Nw-1)$-th root of unity, so its difference from $1$ has valuation at most $v_\ell(\mathrm Nw-1)$. [Distance between distinct roots of unity](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l44-norm_natcast_le_norm_sub_of_pow_eq_one) · [Lean source · Euler factors and the inertia budget](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=149#L132)

For a genuine twist the ratio of $\operatorname{val}$ to its trivial value is $\mathrm N(I)^m\operatorname{ratio}(\tau,s)^{m+1}$ after embedding. Since $\mathrm N(I)$ is an $\ell$-adic unit, an increase of at most $c$ in the valuation of $\operatorname{val}$ gives $(m+1)v_\ell(\iota_\ell(\operatorname{ratio}(\tau,s)))\le c$. With $m+1\ge1$ and $c\ge0$, this gives the desired bound for the ratio. [Lean source · Recovering the L-value ratio from interpolation](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=153#L150)

[Lean source](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=153#L111)
