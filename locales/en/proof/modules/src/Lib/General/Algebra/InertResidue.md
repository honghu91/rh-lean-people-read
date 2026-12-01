# Residue fields of conjugation-fixed finite places

### L12 card_selfAdjoint

Suppose the finite field $k$ has an involution and an element with $i^2=-1$ and $\bar i\ne i$. The roots of $T^2+1$ in $k$ are $\pm i$, so $\bar i=-i$ and the characteristic is odd. Let $k^+$ be the fixed field. For each $z\in k$ we have

$$
z=\frac{z+\bar z}{2}+i\,\frac{z-\bar z}{2i}.
$$

Both coefficients lie in the fixed field, and the expansion is unique because $i\notin k^+$. Thus if $r=|k^+|$ then $|k|=r^2$. The element $-1$ has no square root in $k^+$ because the involution swaps the two roots in $k$. In the cyclic multiplicative group of a finite field, $-1$ is a nonsquare exactly when $r\equiv3\pmod4$. [Lean source · The fixed-field coordinates and the square criterion](/?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean&view=source&end=17#L10)

### L23 StablyUnram.exists_sq_eq_q_of_inert

If a finite place satisfies $w=\bar w$, conjugation induces an involution of its residue field. Stable unramifiedness gives integral elements $i,\omega$ with $i^2=-1$, $\bar i=-i$, $\omega+\bar\omega=1$ and $\omega\bar\omega=2$. After reduction, characteristic $2$ would make the image of one of $\omega$ or $\bar\omega$ zero because their product is zero. The involution would then make both images zero, contradicting the sum $1$. Hence the residue characteristic is odd. The image of $i$ is nonzero and changes sign under the involution, so it is moved by it. The preceding lemma gives $q_w=r^2$ and $r\equiv3\pmod4$. [Construction of the integral elements](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c₀) · [Lean source · Induced conjugation on the residue field and the fixed-field count](/?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean&view=source&end=29#L21)

### L31 isSplit_of_q_prime

If $q_w$ is prime and conjugation fixed $w$, the preceding lemma would write $q_w$ as an integer square, contradicting primality. Thus $w\ne\bar w$ and $w$ is split. [Lean source · A prime norm rules out a conjugation-fixed place](/?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean&view=source&end=32#L31)
