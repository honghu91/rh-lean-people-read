# Group characters and virtual characters

### L11 IsChar.mul

Take finite-dimensional representations with characters $\chi,\psi$. The tensor product representation has character given by the pointwise product $\chi\psi$ by `FDRep.char_tensor`. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source#L11)

### L13 isChar_monoidHom

On the one-dimensional space $\mathbb C$, let $g$ act by multiplication by $l(g)$. The monoid homomorphism laws give a representation. By `Algebra.trace_self_apply`, this multiplication operator has trace $l(g)$. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=14#L13)

### L19 virtualChars

Let the commutative semiring $S$ act on the complex numbers through the given algebra structure. Take the $S$-linear span of the characters. The constant function $1$ is the character of the one-dimensional trivial representation, so it lies in the span, as do its scalar multiples. Multiplication is bilinear and the product of characters is a character. Thus the span is closed under multiplication, giving an $S$-subalgebra. [Tensor products give products of characters](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean#l11-ischarmul) · [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=20#L19)

### L23 isChar_of_mem_virtualChars

The sum of two characters is obtained from the direct sum representation, since the trace of a direct sum of operators is the sum of the traces. The zero-dimensional representation has character zero. Characters are therefore closed under finite sums and natural-number multiples. By `span_nat_eq`, every element of the $\mathbb N$-span is still a character. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=25#L23)

### L34 IsChar.comp

Precompose the representation for $\chi$ with the group homomorphism $p:H\to G$. Its action operator at $h$ is the original operator at $p(h)$, so its trace is $\chi(p(h))$. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source#L34)

### L37 IsChar.mem_virtualChars

By hypothesis $\chi$ is one of the generators of the span, so `subset_span` places it in the virtual character subalgebra. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source#L37)

### L39 IsChar.isClassFunction

The operators representing $xgx^{-1}$ and $g$ are conjugate. Trace is invariant under similarity, so the character is a class function. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source#L39)

### L43 IsChar.exists_finMean_eq_natCast

Take a representation with character $\chi$. The identity `average_char_eq_finrank_invariants` gives the average of the character over the finite group as the complex dimension of the invariant subspace, hence the image of a natural number. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=44#L43)

### L46 IsChar.exists_sum_addChar_zpowers

Write $C=\langle g\rangle$ additively. For each additive character $l:C\to\mathbb C^\times$, let $m(l)$ be the average of $\chi|_C\, l^{-1}$. Restriction, the one-dimensional representation, and tensor product show that this product is a character by L34, L13, and L11. By L43 its mean is a natural number. For $u\in C$, substitute the averaging formula for $m(l)$ into $\sum_l m(l)l(u)$ and exchange the finite sums. The inner sum $\sum_l l(u-v)$ equals $|C|$ when $v=u$ and zero otherwise by `sum_apply_eq_ite`. Dividing by the averaging denominator $|C|$ gives $\chi(u)$. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=50#L46)

### L52 IsChar.apply_inv

Use the same coefficients from L46 to expand $\chi(g^{-1})$ and $\chi(g)$ on $\langle g\rangle$. In additive notation inversion is negation, and each additive character satisfies $l(-u)=\overline{l(u)}$. Since conjugation fixes the natural-number coefficients, the first expansion equals the conjugate of the second. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=53#L52)

### L55 IsChar.isIntegral

By L46, expand $\chi(g)$ as a sum of natural-number multiples of additive character values on $\langle g\rangle$. Each character has finite positive order $n$, so the $n$th power of each value equals $1$. It is a root of the monic integer polynomial $X^n-1$. Algebraic integers are closed under natural-number multiples and addition, giving the result. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=57#L55)

### L59 IsChar.star

Take the dual of the original representation. Its trace at $g$ is the trace of the original representation at $g^{-1}$. By L52 this equals $\overline{\chi(g)}$. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=60#L59)

### L64 IsChar.exists_classInner_eq

Use `mem_span_set'` to write $f$ as a finite sum $\sum_i a_i\psi_i$ with $a_i\in S$ and characters $\psi_i$. By L59, L11, and L43, the mean of $\overline\chi\,\psi_i$ is the complex image of a natural number $m_i$. Expand `classInner` and take the coefficients outside the mean to obtain $\operatorname{classInner}(\chi,f)=\operatorname{algebraMap}(\sum_i a_i m_i)$, with the sum on the right computed in $S$. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=68#L64)

### L73 comp_mem_virtualChars

Let $p:H\to G$ be a group homomorphism with $H$ finite. Precomposition along $p$ is $S$-linear and sends each character generator to a character. By `mapsTo_span`, the image of $f$ belongs to the corresponding span on $H$. [Character of a representation pulled back along a homomorphism](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean#l34-ischarcomp) · [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=74#L73)

### L77 isClassFunction_of_mem_virtualChars

For $f$ in the span of characters, apply `span_induction`. The generators are conjugation-invariant by L39. The zero function, pointwise addition, and multiplication by an $S$-scalar preserve the conjugation identities. Hence $f$ is a class function. [Lean source](/?file=src%2FLib%2FGeneral%2FGroups%2FVirtualCharacters.lean&view=source&end=78#L77)
