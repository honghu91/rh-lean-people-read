# Denominators, support, and size of admissible finite combinations

### L12 IsAdmissibleComb

Let $z=\sum_x r_x v_x$, with only finitely many nonzero coefficients $r_x\in\mathbb C$. Given a set $A$, modulus $q$, denominator parameter $d$, condition $p$, and size parameter $B$, admissibility requires $\operatorname{supp}r\subseteq A$ and each $d r_x$ integral away from $q$. If $p$ holds, it also requires $\sum_x|\sigma(r_x)|\le B$ for every $\sigma\in\operatorname{Aut}(\mathbb C)$. [The three conditions on the coefficients](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l35-isadmissiblecoeffs) · [Lean source · Definition of admissible combination](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=13#L10)

## Finite sums and substitution of combinations

### L20 IsAdmissibleComb.of_sum

Let $c_x$ be coefficients on the finite set $S$. Assume each $d c_x$ is integral away from the modulus and that $\sum_{x\in S}|\sigma(c_x)|\le B$ when the size condition applies. Put $r_x=c_x$ for $x\in S$ and zero otherwise. The zero coefficients are integral and add nothing to the size, so this family gives the admissible combination. [Lean source · Extending the finite family of coefficients by zero](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=22#L20)

### L24 IsAdmissibleComb.single

If $x\in A$, use coefficient $1$ on $v_x$ and zero elsewhere. As $d$ is a natural number, $d\cdot1$ is integral away from $q$. Every complex automorphism fixes $1$, giving size $1$. [Lean source · One-term combination](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=25#L24)

### L32 IsAdmissibleComb.bind

Suppose $z=\sum_x c_x v_x$ has denominator parameter $d$ and size parameter $B$, and each relevant $v_x=\sum_y r_{x,y}v'_y$ has parameters $d'$ and $B'$. Substitute the inner combinations and collect the coefficient $t_y=\sum_x c_x r_{x,y}$ for each $y$. The coefficient vanishes unless $y$ belongs to the new allowed set. If $e=kdd'$, then

$$
e t_y=\sum_x k\,(d c_x)(d'r_{x,y}).
$$

Each term on the right is integral away from $q$. Such elements form a subring, so the new denominator parameter $e$ gives the required integrality. [Lean source · Collecting coefficients and using $dd'\mid e$ for integrality](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=37#L29)

If $p$ holds, take any $\sigma$ and use the triangle inequality followed by interchange of the finite sums to get

$$
\sum_y|\sigma(t_y)|
\le\sum_x|\sigma(c_x)|\sum_y|\sigma(r_{x,y})|
\le B\,|B'|.
$$

Thus any $C\ge B\,|B'|$ can serve as the new size parameter. [Lean source · Triangle inequality and the size bound on each inner combination](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=40#L38)

[Lean source](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=40#L32)

### L42 IsAdmissibleComb.map

For a complex linear map $L$, we have $Lz=\sum_x r_x L(v_x)$. The same coefficients satisfy the support, integrality, and size conditions. [Lean source · Applying the linear map inside the finite sum](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source#L42)

### L44 IsAdmissibleComb.smul

Suppose $c$ is integral away from $q$ and, when $p$ holds, $|\sigma(c)|\le1$ for every $\sigma$. Use coefficients $c r_x$ for $cz$. The identity $d(c r_x)=c(d r_x)$ preserves integrality. The support can only shrink and the size bound is multiplied by at most $1$. Equivalently, apply the scalar linear map and replace each $c v_x$ by a one-term combination of coefficient $c$. [Lean source · Scalar multiplication by linearity and one-term substitution](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=46#L44)

### L48 IsAdmissibleComb.smul_of_eq_zero_or_isOfFinOrder

If $\zeta=0$, its absolute value is $0$ under every embedding. If $\zeta$ has finite order, some positive integer $k$ gives $\zeta^k=1$. Each complex or $\ell$-adic embedding preserves this identity, making the absolute value of the image of $\zeta$ equal to $1$. Both cases give integrality away from the modulus and the size bound of the preceding result. Multiplication by $\zeta$ therefore preserves the parameters. [Lean source · Finite order controls both the complex and local absolute values](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=50#L48)

### L52 IsAdmissibleComb.of_eq_isOfFinOrder_smul

Suppose each allowed $v_x$ equals some $\zeta_x v'_{y_x}$, with $y_x$ in the new allowed set and $\zeta_x$ of finite order. This is a one-term combination of denominator and size $1$. Substitute these combinations one at a time in the original expansion. The composition formula preserves the parameters $d,B$. [Lean source · Substituting one-term combinations with finite-order coefficients](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=54#L52)

### L56 IsAdmissibleComb.map_bilinear

Let $z=\sum_x r_xv_x$ and $z'=\sum_y t_yv'_y$, with $b$ a complex bilinear map. Then

$$
b(z,z')=\sum_{x,y}r_x t_y\, b(v_x,v'_y).
$$

The support lies in the product of the allowed sets, and $(dd')r_x t_y=(d r_x)(d't_y)$ is integral away from $q$. Under each complex automorphism the sum of absolute values of the coefficients in the double expansion is $\sum_x|\sigma(r_x)|\sum_y|\sigma(t_y)|$, at most $B|B'|$ whenever $p$ holds. [Lean source · Expanding both arguments of the bilinear map](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=59#L56)

## Local modules and tensor chains

### L64 IsAdmissibleComb.smul_mem

Fix $\ell\nmid q$ and an embedding $\iota$. Let $M$ be a submodule of the complex vector space over $\iota^{-1}(\mathcal O_{\mathbb C_\ell})$ containing every allowed $v_x$. Each $d r_x$ is integral away from $q$, so it belongs to the scalar subring for this $\iota$. Every term of $dz=\sum_x (d r_x)v_x$ therefore lies in $M$, as does their finite sum. [Lean source · Local integrality puts the scaled combination in the submodule](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=67#L61)

### L71 IsAdmissibleComb.pure

Suppose each $f_i$ used in the chain has an admissible expansion in generators indexed by pairs $(y_{2i},y_{2i+1})$, with denominator $d$ and size $B$. Induct on the length $m$. Use coefficient $1$ on the empty tensor and choose every index to be the zero of its additive subgroup. In the induction step the bilinear formula tensors the length-$m$ expression with $f_m$, giving denominator $d^m d$ and size $|B|^m|B|$. Replace just the indices at positions $2m,2m+1$. The first $2m$ indices are retained and the new two indices belong to their allowed subgroups. Thus every term of the expansion is represented by one index family as a pure tensor of length $m+1$. This gives denominator $d^m$ and size $|B|^m$ for the length in the assertion. [Lean source · Induction from the empty tensor by appending a pair of indices](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=77#L71)

### L79 IsAdmissibleComb.normUnit_smul

Suppose $d>0$ and $z=\sum_x r_x(C v_x)$. Replace the coefficients by $d r_x$. The combination $\sum_x (d r_x)v_x$ has denominator parameter $1$ and size at most $dB$. Put $u=\operatorname{normUnit}(aC/d)$. In the complex field the product $\zeta=u(aC/d)$ is the normalized value, which equals $0$ or $1$. Now

$$
u a z = \zeta\sum_x (d r_x)v_x
$$

By this identity and the scalar result for finite order or zero, $uaz$ still has denominator parameter $1$ and size parameter $dB$. [Lean source · Absorbing the denominator into the coefficients and the scalar into the normalizing unit](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=83#L79)
