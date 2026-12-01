# Twists, orthogonal projections, and reflection-sum vanishing for Green labels

### L13 scaleRootsEquiv

For a unit $a$, send a polynomial $P(X)$ of degree $d$ to $a^dP(X/a)$. This scales its roots by $a$ and preserves polynomial multiplication. Scaling by $a^{-1}$ is the inverse, giving an automorphism of the multiplicative monoid of polynomials. [Lean source · Construction](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=15#L11)

### L20 IsLabel.scaleRoots

Root scaling preserves degree and monicity, and multiplies the constant coefficient by a nonzero unit. L13 preserves divisibility and units, so the square of an irreducible factor divides the scaled polynomial exactly when the square of the corresponding factor divides the original. The original label is squarefree, so the scaled polynomial is again a label of the same degree. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=22#L19)

### L26 frobenius_conj_pow_injOn

Let $q=|k|$ and $r=3^{e+1}$ with $q\equiv1\pmod9$. Let $\xi$ have order $q^r-1$ and let $\ell$ be any prime. The $r$th iterate of the q-power map returns $x=\xi^{\ell^a}$ to $x$, so its least period divides $r$. If that period is smaller than $r$, it divides $m=3^e$, and hence $x^{q^m}=x$. Using the order of $\xi$ and canceling $q^m-1$ yields

$$
q^{2m}+q^m+1\mid\ell^a .
$$

Because $q^m=1+9s$ with $s\ge1$, the left-hand side is $3(1+9s+27s^2)$. The second factor exceeds $1$ and is prime to $3$. The left-hand side thus has at least two distinct prime divisors, which is impossible for a divisor of a prime power. The least period is therefore $r$ and the first $r$ iterates are distinct. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=35#L24)

### L39 labelChar_mul_det

Let $T$ be faithful, let $c$ be a label, and let $\chi$ be a multiplicative character of $k$. Write $a=x_\chi\in k^\times$ for the element naming it. First consider an irreducible factor $P$ and put $d=\deg P$. Take a root $x$. Its scaled factor has root $ax$. On a conjugacy class where the cuspidal function in rank $d$ can be nonzero, the eigenvalues can be listed with multiplicity as $z,z^q,\ldots,z^{q^{d-1}}$, so $\det(g)=z^{1+q+\cdots+q^{d-1}}$. For nonzero $z$, the character attached to a named root satisfies

$$
\theta_{ax}(z)
=\theta_x(z)\theta_a(z)
=\theta_x(z)\chi\bigl(z^{1+q+\cdots+q^{d-1}}\bigr),
$$

Here $\theta$ is formed using $Q=q^d$, and the last step uses the norm from $q^d$ to $q$. For $z=0$ both character values vanish. Write $P_a$ for the root scaling in L13. The cuspidal function comparison gives $\tau_{P_a}(g)=\tau_P(g)\chi(\det g)$. [Norm and character of a named root](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l43-thetachar_mul "Starts at the first subsection for these definitions or lemmas") · [Comparison of cuspidal functions](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean#l47-greencuspidal_congr)

Induct on the number of factors of the label. The empty product is the Hall algebra unit, supported in rank zero with determinant one. Hall multiplication sums over invariant subspaces, multiplying function values on the restriction and quotient in each term. The determinant is the product of the restriction and quotient determinants, so the two twists in each term combine into $\chi(\det g)$. Root scaling also commutes with products of factors, hence $\Xi_c(g)\chi(\det g)=\Xi_{c.\mathrm{scaleRoots}(a)}(g)$. This induction works in all ranks at once. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=57#L37)

### L66 labelIdem_orthogonal

For valid labels, $\Xi_c$ is an irreducible character, and characters of distinct labels of the same rank are orthogonal. For an irreducible character $\Xi_c$ of a finite group, the group algebra element $\Xi_c(1)|G|^{-1}\sum_g\overline{\Xi_c(g)}g$ acts as the identity on the corresponding irreducible representation and as zero on the others. Centrality and Schur's lemma first make the action scalar on each irreducible, and character orthogonality computes the scalar from the trace. The regular representation is faithful, so $e_c^2=e_c$ and $e_c e_d=0$ for distinct labels. An invalid label contributes the zero element, which satisfies these identities too. [Irreducibility and orthogonality of label characters](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l453-rankinner_labelchar "Starts at the first subsection for these definitions or lemmas") · [Lean source · Group algebra identity](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=73#L66)

### L77 reflectionSum_mul_labelIdem

Suppose $l\ne0$. Set $W=\ker l$ and choose $e$ with $l(e)=1$. The invertible maps $h=I+ul^{\mathsf T}$ form the finite subgroup $H$ fixing $W$ pointwise. Write $u=(a-1)e+b$. Each $h$ then corresponds to a unique $a\in k^\times,b\in W$ and has block matrix $\begin{pmatrix}a&0\\ b&I\end{pmatrix}$ on $ke\oplus W$, with determinant $a$. [Lean source · Block form of the matrices](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=89#L75)

On the irreducible representation of label $c$, the operator $|H|^{-1}\sum_{h\in H}\chi(\det h)^{-1}\rho(h)$ is the projection onto the $\chi\circ\det$ isotypic subspace. Its trace is the character inner product on $H$. Using the parametrization above, first average over $b$, then take the average over $a$ weighted by $\chi(a)^{-1}$. The inner step is the Hall block average, and the outer step gives the skew function against the rank-one determinant character evaluated at $I_W$. If $a_\chi=x_\chi$ is not a root of $c$, the rank-one label $X-a_\chi$ does not divide $c$, so the skew function is identically zero. The projection's trace equals its rank, so the projection is zero. The original reflection sum acts as $|H|$ times this projection and vanishes on the irreducible component selected by $e_c$. After multiplying by $e_c$ every irreducible component is killed, so faithfulness of the regular representation gives the zero product. For an invalid label this follows immediately from $e_c=0$. [Rank-one skew vanishing](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l482-skew_detchar_labelchar_eq_zero) · [Lean source · Identifying the reflection average with the skew function](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=101#L90)

[Lean source](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=101#L77)

### L108 tupleIdem

Given a label $c_w$ at each place $w$, take $e_{c_w}$ in the group algebra of $\mathrm{GL}_n(k_w)$. Take their pure tensor and view it in the group algebra of the product group. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=108#L105)

### L112 isCentralProj_tupleIdem

The coefficients of each local $e_{c_w}$ are conjugacy-invariant character values, so the element is central. The group algebra involution fixes it because $\Xi_c(g^{-1})=\overline{\Xi_c(g)}$. By L66 it is idempotent, hence a central self-adjoint projection. Pure tensors take multiplication and involution factor by factor, so the tensor is also a central projection. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=113#L110)

### L117 tupleIdem_orthogonal

Each tensor is idempotent by L112. For two distinct label tuples, choose a place at which they differ. Multiplying the tensors multiplies the local factors at that place, and L66 makes that factor zero. The entire tensor product is zero. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=119#L115)

### L124 isCentralProj_sum_tupleIdem

Sum over a finite set of label tuples. By L117 the cross terms in the square vanish and the diagonal terms equal the original summands. Centrality and self-adjointness are preserved by summation. Hence the sum is a central self-adjoint projection. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=125#L121)
