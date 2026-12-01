# Degree of the standard map, its stability, and the shifts

The target string length is $s'=s-1$, using truncated subtraction. The standard map $T$ keeps the index whenever the target vector exists, lowering the grade by one. Its Hermitian adjoint sends a target string vector back to the source with its index increased by one. Compute both compositions and check how the Bessel groups preserve the negative-degree part of $T$. [Definitions of the standard map and the shift](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l23-gradingstringmap)

### L11 ideleLogVal

For a finite idele $z$, take the logarithm of the multiplicative valuation of its component at $w$. The uniformizer has multiplicative valuation $\exp(-1)$, so the integer recorded is $-\operatorname{ord}_w(z_w)$. [Lean source · logarithm of the local multiplicative valuation](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean&view=source&end=12#L9)

### L23 Grading.hasDegreeGe_neg_one_stringMap

The only possibly nonzero entries of $T$ send $e_a$ to $e'_a$ with the same index. The source grade is $s-1-2a$ and the target grade is $s-2-2a$. The difference is $-1$, so $T$ has degree at least $-1$. [Lean source · comparing the grades of each possibly nonzero entry](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean&view=source&end=24#L23)

### L28 Grading.hasDegreeGe_zero_mul_stringMap_mul_sub

In rational coordinates let $g,\delta$ belong to the source and target Bessel groups, respectively. Write

$$
\delta T g-T=\delta T(g-I)+(\delta-I)T.
$$

For the first term, $T$ kills the positive-definite block of the source, so only the string rows of $g-I$ matter. The full Bessel entry criterion shows that the nonzero difference entries in these rows strictly raise the grade. This compensates for the one grade lost on application of $T$. Then $\delta$ has nonnegative degree as a Bessel element, so the first term has degree at least zero. For the second term, the image of $T$ is in the target string block. Thus use the string columns of $\delta-I$, in which all nonzero difference entries again strictly raise the grade. Both terms have the required degree. [Lean source · applying the Bessel entry criterion to both products](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean&view=source&end=33#L26) · [Full entry criterion for the Bessel group](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l96-gradingmem_besselgroup_iff)

### L37 Grading.formAdjoint_stringMap_mul_stringMap

Write $Te_a=t_ae'_a$, taking zero when the target index is out of range. On the string put $d_a=J_{a^\vee,a}$ and $d'_b=J'_{b^\vee,b}$. Each is $1$ except at its grade-zero position, where it is $-N$. Reversing target index $b$ gives $s-2-b$, and then the source reversal gives $b+1$. The formula for the entries of the adjoint gives

$$
T^\sharp e'_b=\frac{\overline{t_{s-2-b}}\,d'_b}{d_{b+1}}\,e_{b+1}.
$$

Thus the coefficient of $T^\sharp T$ from a string index to the next one is $t_b\overline{t_{s-2-b}}d'_b/d_{b+1}$. Substitute the parity formula for $t_b$. If the source string has odd length, its grade-zero coefficient is $-Nc$. At every other nonterminal position it is $c$, with the factor $-N$ in the denominator canceled by $-N$ in the numerator when present. If the source string has even length, both $t$ factors at grade one are $c$ and $d'_b=-N$ there, giving $-Nc^2$. The other nonterminal positions give $c$. The last string vector and the positive-definite block are killed, so $T^\sharp T=S_Y$.

Likewise $TT^\sharp$ has coefficient $t_{b+1}\overline{t_{s-2-b}}d'_b/d_{b+1}$, with zero at the end of the target string. For even target length its grade-one coefficient is $-Nc^2$, and for odd target length its grade-zero coefficient is $-Nc$. Every other nonterminal position gives $c$. When the target uses the same $c$ this is exactly $S_{Y'}$. With no string positions to shift, the maps are zero there by definition. [Lean source · expanding both products and checking the special coefficients](/?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean&view=source&end=43#L35) · [Reversal formula for entries of the Hermitian adjoint](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l91-gradingformadjoint_apply)
