# Primitive labels, cubic twists, and the share of bad types

The identity coefficient of a label projector is the share of its irreducible representation in the regular representation. We bound the projector for the good tuples using primitive-root counts and the lower bound for Green character degrees. [Lower bound for Green character degrees](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean#l35-labelchar_degree_bounds)

### L29 IsPrimitiveLabel

A primitive label of degree $r$ is an irreducible label with a root of multiplicative order $q^r-1$, where $q=|k|$. All its roots have the same order since they are Frobenius conjugates. [Lean source · Definition](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=30#L27)

### L35 IsPrimitiveLabel.scaleRoots

Let $a\in k^\times$ with $a^M=1$ and $M^2\mid q-1$. For a primitive root $\xi$, put $Q=q^r-1$. Since $\xi$ generates $\mathbb F_{q^r}^\times$, write $a=\xi^j$. If $d$ is the order of $a$, then $d\mid M$ and $Q/d\mid j$.

For a prime $p\mid Q$, if $p\nmid d$, then $p\mid Q/d$. If $p\mid d$, the divisibility $M^2\mid q-1\mid Q$ gives $v_p(Q)\ge2v_p(M)>v_p(d)$, again giving $p\mid Q/d$. Each prime divisor of the order thus divides the exponent, so $j+1$ is coprime to $Q$. The root $a\xi=\xi^{j+1}$ still has order $Q$. Root scaling preserves the label conditions and irreducibility, so the scaled label is primitive. [Root-scaling equivalence](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l13-scalerootsequiv) · [Lean source · Root orders after scaling](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=41#L32)

### L45 IsPrimitiveLabel.isPrimitiveRoot_prod_roots

Put $e=1+q+\cdots+q^{r-1}=(q^r-1)/(q-1)$. The Frobenius orbit of any root $\xi$ lists all $r$ roots, so their product equals $\xi^e$, with the same exponent for every root. For a primitive root, $\xi^e$ has order $(q^r-1)/e=q-1$. Thus the root product generates the multiplicative group of the base field. [Frobenius orbit of the roots](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean#l85-aroots_eq_frobenius_orbit) · [Lean source · Computing the order of the root product](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=51#L43)

### L55 goodTuples

At each position of the finite family take a monic polynomial of degree $r$. Retain a tuple when every component is a valid label with no base-field root satisfying $x^M=1$ and at least one component is a primitive label of degree $r$. [Lean source · Definition](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=57#L53)

### L64 exists_labelIdem_eq_off_irreducible

Assume $r=3^{a+1}$ and $q\equiv1\pmod9$, with $S,T$ each of size at most one. First suppose $c$ is primitive and choose a primitive root $\xi$. The base-field multiplicative group is cyclic, so there are exactly three cube roots of unity $u$. For each $u$, multiply all roots of $c$ by $u$. Since $3^2\mid q-1$, the three scaled labels are still primitive. [Scaling preserves primitive labels](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l35-isprimitivelabelscaleroots)

If two scaled labels coincide, their roots satisfy $u\xi=(v\xi)^{q^i}$ for some $0\le i<r$. Cubing gives $\xi^3=(\xi^3)^{q^i}$. The Frobenius period of $\xi^3$ is $r$, so $i=0$ and hence $u=v$. The three labels are distinct. At least one $P$ therefore avoids $S\cup T$. [Frobenius period of a power of a primitive root](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l26-frobenius_conj_pow_injon) · [Lean source · Choosing a label outside the two excluded sets](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=79#L64)

Let $\chi$ be the multiplicative character corresponding to the chosen cube root of unity. Then $\chi^3=1$ and $\Xi_P(g)=\Xi_c(g)\chi(\det g)$. Suppose the characteristic polynomial of $g$ is reducible. If $\Xi_c(g)\ne0$, cuspidal support gives that characteristic polynomial as the $j$th power of an irreducible polynomial $Q_0$. Reducibility gives $j>1$, and $j\mid r$, so $3\mid j$. The constant term gives

$$
\det g=\bigl((-1)^{\deg Q_0}Q_0(0)\bigr)^j
$$

This is a cube, so the twist factor is $1$. If $\Xi_c(g)=0$, the twisted value also vanishes. Twisting preserves the character degree at the identity. The projector coefficient formula gives equal coefficients for the two projectors at all such $g$. If $c$ is nonprimitive, taking $P=c$ satisfies the required coefficient equality directly. [Determinant twist](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l39-labelchar_mul_det) · [Support of cuspidal characters](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean#l26-halliscuspidalexists_charpoly_eq_pow) · [Lean source · Equality of the projector coefficients](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=86#L80)

[Lean source](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=86#L64)

### L92 bad_share_le

Take $f$ finite fields of size $q$, with $1<r<q$ and $M\ge1$. Assume $(1+M+2r)/q\le\varepsilon\le1$ and $2r(2r\log q+1)L\le f$. Put $\mu=(1-r/q)/q^r\ge0$. The Green degree bound gives identity coefficient at least $\mu$ for each valid label, since that coefficient is the square of the representation degree divided by the group order. [Green character degree bounds](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean#l35-labelchar_degree_bounds)

**Counting the valid components.** Each position has $q^r$ monic polynomials. Exclude the base-field root $0$ and up to $M$ distinct $M$th roots of unity. For each excluded root, divisibility by the specified linear factor permits at most $q^{r-1}$ polynomials. A polynomial that is not squarefree is $A^2 B$ for monic factors with $\deg A\ge1$. At fixed $\deg B$, the inequality $\deg A+\deg B\le r-1$ gives at most $q^{r-1}$ such products. There are at most $r$ possible degrees to sum over. Hence the number $N_{\mathrm{ok}}$ of allowed components satisfies

$$
\mu N_{\mathrm{ok}}
\ge (1-r/q)\bigl(1-(1+M+r)/q\bigr)
\ge1-\varepsilon .
$$

[Lean source · Counting at each position](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=124#L115)

**Counting tuples with no primitive label.** The group $\mathbb F_{q^r}^\times$ has $\varphi(q^r-1)$ generators. All have order exceeding the order of the unit group of any proper subfield, so their minimal polynomials have degree $r$. Each polynomial has at most $r$ roots, giving at least $\varphi(q^r-1)/r$ primitive labels. The bounds $n\le\varphi(n)(2\log n+1)$ and $q^r\le2(q^r-1)$ make their proportion among all monic polynomials at least $1/(2r(2r\log q+1))$. Since $\mu\le q^{-r}$, for $f>0$ the number of nonprimitive monic polynomials times $\mu$ is at most $1-L/f$. [Lower bound for Euler's totient](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l12-le_totient_mul_log) · [Lean source · Counting the generators of the extension-field units](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=114#L97)

**Combining the projector shares.** Count all tuples with allowed components and subtract at most the number with all components nonprimitive. The identity coefficient of each good tuple is at least $\mu^f$, since tensor projector coefficients at the identity multiply. If $e$ is the sum of the good-tuple projectors, we have

$$
\Re e(1)\ge(1-\varepsilon)^f-(1-L/f)^f
\ge1-f\varepsilon-e^{-L}.
$$

Use Bernoulli's inequality and $1-x\le e^{-x}$ for the last line. When $f=0$, there are no good tuples, and the parameter bound forces $L\le0$. In that case $1\le e^{-L}$ gives the result directly. Thus the bad share $\Re(1-e)(1)$ is at most $f\varepsilon+e^{-L}$. [Lean source · Combining the tuple counts and bounding the complementary share](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=136#L125)

[Lean source](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=136#L92)
