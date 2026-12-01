# Unfolding Bessel periods under a theta lift

Let $Y,Y'$ grade $V,V'$, respectively, with string lengths $s,s-1$ and grades $\lambda,\lambda'$. Let $T:V\to V'$ be the standard string map, let $A_g,B_h$ be rational-coordinate matrices of the source and target group elements, and let $\omega(g,h)$ be the twisted Weil representation. Write $\beta$ for the Heisenberg bicharacter on the Hom space. We express the Bessel period of the theta kernel as an integral on a target quotient whose kernel uses only the constant term at $T$. [The standard map and its adjoint](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean#l37-gradingformadjoint_stringmap_mul_stringmap) · [Measure on the Bessel quotient](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l101-gradingbesselmeasure)

Under a unipotent change of variables, the character of the zero term is given by the determinant of the positive-degree diagonal block. [Transformation of the zero term along positive degrees](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l58-zeroterm_omega_of_inclmatrix)

## Which rational matrix terms can survive

### L35 Grading.Survives

Fix target weights $d$. For every source unipotent element $u$ such that $A_u-I$ raises grades by at least two and $W(A_u-I)$ has positive degree for the target weights $d$, require

$$
\beta(TA_u,T)=\beta(WA_u,W).
$$

The left side is the unipotent character of the generic function. The right side is the Heisenberg phase of the constant term at $W$. Equality lets the term survive this phase test in the period integral. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=38#L33)

### L43 Grading.eq_of_survives

Suppose $W$ passes the phase test of L35. Fix a column vector $v$ and a source index $k$. Suppose $v$ is supported in coordinates with $\lambda(q)\ge\max(1,2+\lambda(k))$, that $Wv$ vanishes in coordinates with $d(p)\le\max(\lambda(k),-1)$, and that

$$
d(p)+\lambda(q)\le0\quad\Longrightarrow\quad W_{p,k^\vee}v_q=0.
$$

For any adelic scalar $t$, take $x$ supported at $k^\vee$ with coordinate $\overline{j^{-1}(J^{-1})_{k,k^\vee}t}$. Use $v,x$ in the Eichler transformation $u$. Its matrix minus the identity equals

$$
A_u-I=v x^*J-(x+\eta v)v^*J,\qquad \eta=\tfrac12x^*Jx .
$$

Check the degrees of the three terms. The term $vx^*J$ is supported in input column $k$ and its output rows are at least two grades higher. The output grade of $xv^*J$ is $-\lambda(k)$ and its input grades are at most $-(2+\lambda(k))$. For $\eta vv^*J$, the output grades are at least one and the input grades at most minus one. Thus all three terms raise grades by at least two. After left multiplication by $W$, the output weights in the support of $Wv$ strictly exceed both $\lambda(k)$ and $-1$, so the two terms containing $Wv$ have positive degree. The last support condition gives positive degree for the term containing $Wx$. Thus $u$ can be used in L35. [Lean source · Eichler direction determined by $k$ and $t$](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=51#L43) · [Graded conditions for the Eichler transformation](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l91-gradingexists_eichlermap)

For any $Z:V\to V'$, put $Q=Z^*J'Z$ and expand $\operatorname{tr}(Z^\sharp Z A_u)$. The identity term of the trace and $\eta v^*Qv$ are self-adjoint. After multiplication by the skew-adjoint scalar $j/2$ they give $1$ under the standard additive character. The two cross terms are $x^*Qv-\overline{x^*Qv}$, so $\beta(ZA_u,Z)=\psi_E(jx^*Qv)$. Our choice of $x$ gives $jx^*Qv=t(Z^\sharp Z v)_k$. Applying L35 with $Z=T,W$ therefore yields

$$
\psi_E\!\left(t\,((T^\sharp T-W^\sharp W)v)_k\right)=1
\quad\text{for all }t.
$$

Nondegeneracy of the adelic additive pairing gives equality in coordinate $k$ after the two Gram operators are applied to $v$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=59#L50) · [The standard additive character and the self-adjoint part](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l20-stdaddchar_half) · [Nondegeneracy of the adelic additive pairing](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l79-eq_zero_of_forall_stdaddchar_eq_one)

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=59#L43)

### L65 Grading.exists_gradeOf_succ_isUnit_stringMap

Let $k$ be a nonnegative-grade target string index. Take the corresponding source index $a$ of grade $\lambda'(k)+1$. The coefficient $T_{ka}$ is a nonzero rational scalar and is thus a unit in the adeles. If $W$ agrees with $T$ in the negative-degree parts of the positive-grade columns, then $W_{\ell a}=T_{\ell a}$ whenever $\lambda'(\ell)\le\lambda'(k)$. Hence for a row vector $m$ supported within those grades,

$$
\sum_\ell m_\ell W_{\ell a}=m_k T_{ka}.
$$

This identity extracts the coefficient at $k$ from the matrix product. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=69#L62)

### L72 Grading.agreesWithT_mul_iff

Suppose $W$ agrees with $T$ in negative degree on positive-grade columns. If $g\in B_Y$, column $a$ of $A_g-I$ for positive grade has entries only in higher grades. When $\lambda'(b)<\lambda(a)$, those higher-grade intermediate indices $i$ satisfy $W_{bi}=T_{bi}=0$, since $T$ lowers the grade by just one. Thus $WA_g$ still agrees with $T$. If $h\in B_{Y'}$, the matrix $B_h$ never lowers grades, so $B_hWA_g$ and $B_hT$ agree at the entries in question. The image of $T$ lies in the string, and $B_h-I$ strictly raises grades in the string columns. Thus $(B_h-I)T$ has nonnegative degree, proving the forward implication.

Conversely, suppose $WA_g$ and $B_hWA_g$ both agree with $T$ in the specified entries. To check the Bessel condition on $h$, induct in decreasing grade on the nonnegative-grade target string column $k$. Fix a row with $\lambda'(b)\le\lambda'(k)$ and let $m$ be row $b$ of $B_h-I$. In grades greater than $\lambda'(k)$ only string indices can occur. The induction hypothesis makes $m$ zero there. Choose source column $a$ by L65, which gives $(mWA_g)_a=m_kT_{ka}$. Because $\lambda'(b)<\lambda(a)$, subtracting the two agreement conditions gives $(mWA_g)_a=0$. The coefficient $T_{ka}$ is a unit, so $m_k=0$. This proves all required entries of the Bessel condition on the target. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=79#L71) · [The Bessel action preserves agreement with the negative-degree part of $T$](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean#l28-gradinghasdegreege_zero_mul_stringmap_mul_sub)

### L81 Grading.hasDegreeGe_of_survives

Suppose $W$ agrees with $T$ in negative degree on positive-grade columns and passes the phase test for $d=\lambda'$. It remains to check entries with $\lambda(a)\le0$ and $\lambda'(b)<\lambda(a)$. Induct in increasing row grade $\lambda'(b)$. Put $k=b^\vee$, of grade $-\lambda'(b)>0$. By L65 choose source column $i$ with $\lambda(i)=1-\lambda'(b)$ and $T_{ki}$ a unit.

Apply L43 with $v=e_i$ and index $a^\vee$. Since $\lambda'(b)<\lambda(a)$, we have $\lambda(i)\ge 2-\lambda(a)$. For rows with $\lambda'(p)\le-\lambda(a)$, the positive-grade column condition determines $We_i$, and the only possible nonzero row $k$ is outside this range. The third support condition only tests $\lambda'(p)\le-\lambda(i)=\lambda'(b)-1$. In these lower rows the induction hypothesis gives $W_{pa}$ equal to $T_{pa}=0$, since the nonzero entries of $T$ lower the grade by exactly one. Thus L43 gives

$$
(T^\sharp T)_{a^\vee,i}=(W^\sharp W)_{a^\vee,i}.
$$

By the reversal formula for the adjoint and the same induction hypothesis, row $a^\vee$ of each of $W^\sharp$ and $T^\sharp$ vanishes in columns of grade greater than $\lambda'(k)$. Apply L65 to both sides to extract the coefficient at column $k$. Cancel the nonzero $T_{ki}$ to get $(W^\sharp)_{a^\vee,k}=(T^\sharp)_{a^\vee,k}$. The reversal formula converts this to $W_{ba}=T_{ba}$. This completes the induction over the negative-degree entries. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=87#L81)

### L92 Grading.exists_agreesWithT

Suppose $W$ is rational and passes the phase test with all target weights zero. First show that its positive-grade columns are independent. If $v$ is supported in positive grades and $Wv=0$, choose a nonzero coordinate $e_a$ of least grade. In L43 test the coordinate $e_{a+1}$, of grade $\lambda(e_a)-2$. The minimal grade condition gives the first support hypothesis. The second follows from $Wv=0$. The third follows because the target weights are zero and $v$ has support only in positive grades. Hence

$$
(T^\sharp T v)_{a+1}=(W^\sharp Wv)_{a+1}=0.
$$

The operator $T^\sharp T$ is a shift, so the left side is $v_a$ times a nonzero coefficient, a contradiction. Therefore the positive-grade columns of $W$ have a left inverse. The positive-grade columns of $T$ also have a left inverse because they map to different target string coordinates with nonzero coefficients. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=106#L92)

For positive-grade indices $i,q$, take $v=e_i$ and $k=q^\vee$ in L43. Here $\lambda(k)\le-1$, the target weights are zero, and all three support conditions hold. The resulting equality compares the $(q^\vee,i)$ entries of the two Gram operators. Multiplying by the corresponding pairing coefficient of $J$ compares entry $(q,i)$ of $T^*J'T$ and $W^*J'W$. Injectivity of the number field's embedding in the adeles gives equality of the Gram matrices of the two rational column frames. Witt extension gives a rational unitary element of the target taking every positive-grade column of $W$ to the corresponding column of $T$. Denote this rational point in the adelic group by $\delta$. Then $B_\delta W$ agrees with $T$ in the required entries. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=113#L107) · [Witt extension over the number field](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l58-spacewitt)

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=113#L92)

## Constant terms and Fourier projection

### L127 Space.mul_mem_ratMatrices

For rational points $g,h$ of the two spaces, the entries of $A_g,B_h$ are rational. If $W$ is rational, each entry of $B_hWA_g$ is a finite sum of products of rational entries. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=129#L127)

### L133 Space.ratParabolic

For target weights $d$, take the subgroup of rational points with matrices of degree at least zero. Its entry $(b,a)$ must be zero whenever $d(b)<d(a)$. This is the pullback of the block parabolic to the group of rational points. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=134#L131)

### L140 Grading.constTerm

Let $L_d$ be the matrix subspace spanned by the coordinates with $d(b)-\lambda(a)>0$. Apply the Heisenberg operator $\varrho(W)$ at $W$ to $f$, restrict to the frame coordinates of $L_d$, and average modulo the rational matrices in that subspace. Write $C_d(f;W)$ for the result. Coordinate projection obtains the same average by starting from the full matrix space. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=141#L138)

### L145 Grading.constTermAtT

For the Weil translate $\omega(g,h)f$, use target weights $d=\lambda'$ and take the constant term at $T$. This gives $C_{\lambda'}(\omega(g,h)f;T)$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=145#L143)

### L149 Grading.unfoldStep

For a fixed $x$ and source function $P$, define the target function by

$$
P'_x(h)=\int_{[B_Y]}P(rx)\,C_{\lambda'}(\omega(rx,h)f;T)\,dr .
$$

The measure is the rational quotient measure of the source Bessel subgroup. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=150#L147)

### L155 Countability of the rational matrix quotient

The entries of a rational matrix lie in a countable number field and there are finitely many entries. The rational matrices thus form a countable set. Their quotient by the subgroup of matrices of nonnegative degree is a surjective image of that set and remains countable. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source#L155)

### L160 Grading.exists_splitting_constTerm

Assume $d(b^\vee)=-d(b)$. The Hom Gram matrix pairs $(b,a)$ only with $(b^\vee,a^\vee)$. Their degrees are opposite, so the positive-degree subspace $L_d$ is totally isotropic. Take its coordinate inclusion matrix $k$, with coordinate projection as left inverse. The splitting theorem for isotropic frames gives a splitting $D$ with residual space $U$. Write $J_H$ for the Hom Gram matrix. The matrix $kk^*$ projects to positive degree, so

$$
J_H^{-1}kk^*J_H=P_-,
$$

where $P_-$ projects to the negative degrees. This follows entrywise because multiplication by $J_H$ exchanges paired coordinates up to nonzero factors. Rewriting the mean of L140 in the positive-degree coordinates gives the value at zero of the zero term in the splitting $D$, namely $\theta_U(D.\operatorname{zeroTerm}(\varrho(W)f))$. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=174#L160) · [Mean formula for the zero term in the split model](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l556-spacesplittingzeroterm "Starts at the first subsection for these definitions or lemmas")

### L176 Grading.constTerm_congr_rat

Evaluation of $\varrho(W)f$ at a positive-degree coordinate $r$ equals $\theta$ applied to $\varrho(r)\varrho(W)f$. Commuting the two Heisenberg operators contributes the factor $\beta(r,W)^2$. Since $W$ is rational, $\theta$ is invariant under $\varrho(W)$ on the left. Thus $C_d(f;W)$ is the average of $\beta(r,W)^2 f(r)$ along positive-degree coordinates, with $f(r)$ evaluated in Hom-frame coordinates.

If the rational matrices $W,W'$ differ by a matrix of nonnegative degree, that difference pairs to zero with every positive-degree $r$ under the Hom form, since paired degrees are opposite. Hence $\beta(r,W)^2=\beta(r,W')^2$ and the constant terms agree. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=182#L176)

### L185 Grading.constTerm_eq_homBicharacter_mul

If $Z=W-W'$ has positive degree, the operator $\varrho(Z)$ acts along the isotropic frame and leaves the zero term unchanged. We have $\varrho(Z)\varrho(W')=\beta(Z,W')\varrho(W)$ and $\beta(Z,W')=\beta(W,W')$. Substitute into the zero-term identity of L160 to obtain

$$
C_d(f;W')=\beta(W,W')\,C_d(f;W).
$$

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=189#L184)

### L191 Grading.hasSum_constTerm

Use the splitting $D$ of L160, writing $l$ for the frame paired with $k$ and satisfying $k^*J_H l=I$. Two rational matrices represent the same class modulo nonnegative degree precisely when they have the same negative projection $P_-$. Write a rational matrix $W$ as a coordinate vector and take $\xi=k^*J_H W$. Then $P_-(W-l\xi)=0$. Conversely, if $l\xi$ and $l\xi'$ have the same projection, multiply on the left by $k^*J_H$ to get $\xi=\xi'$. The quotient is therefore parametrized without repetitions by $l\xi$ for $\xi\in E^{\dim L_d}$.

By the representative change L176, $C_d(f;l\xi)$ is the value of $\theta_U$ on the split model's mixed term $f[\xi]$. Fourier inversion for the mixed terms gives the sum of these values as $\theta(f)=f(0)$. There is also a constant $M$ independent of $f$ with $\sum_\xi\|f[\xi]\|\le M\|f\|$. Multiplication by the operator norm of $\theta_U$ gives the required bound on the sum of absolute values. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=206#L191) · [Absolute-sum bound for mixed terms](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le) · [Fourier inversion for mixed terms](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm)

### L208 Grading.tsum_constTerm_agreesWithT

Suppose $d(b)\le\max(0,\lambda'(b))$. Let $\mathcal I$ be the set of entries $(b,a)$ where $\lambda(a)>\max(0,\lambda'(b))$. These entries have negative $d$-degree, so the entries of $W$ there depend only on its quotient class. They are precisely the entries tested for agreement of $W$ with $T$.

For a test matrix $Y:V'\to V$, keep only the entries $Y_{ab}$ corresponding to $\mathcal I$. Adelic matrix Fourier orthogonality says that the mean of $\psi_E(j\operatorname{tr}(Y(W-T)))$ over $Y$ modulo rational matrices is $1$ if $W,T$ agree on $\mathcal I$ and $0$ otherwise. The absolute-sum bound L191 permits multiplying the terms for all $W$ by these characters and averaging their sum. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=217#L208) · [Duality of rational and adelic matrix spaces](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l35-isdualfamily_ratmatrices)

Put $Z=Y^\sharp:V\to V'$. Taking adjoints reverses the paired coordinates, giving $Z$ positive degree. Heisenberg composition and L185 give

$$
C_d(\varrho(Z)f;W)=\beta(W,Z)^2 C_d(f;W)
=\psi_E(j\operatorname{tr}(YW)) C_d(f;W).
$$

Sum over all $W$ using L191 to get $(\varrho(Y^\sharp)f)(0)$. Divide by $\psi_E(j\operatorname{tr}(YT))$ and then average over $Y$ to obtain the sum over the classes that agree with $T$. This mean uses only the position set $\mathcal I$. All allowed weights therefore give the same mean. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=224#L217)

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=224#L208)

## Rational transformations and unipotent phases

### L230 Grading.constTerm_mul

Suppose $\gamma$ is a source rational Bessel point and $\delta$ is in the target rational parabolic. Alternatively, suppose $\gamma$ is source unipotent and $B_\delta-I$ strictly raises $d$-degree. Then

$$
C_d(\omega(\gamma g,\delta h)f;W)
=C_d(\omega(g,h)f;B_\delta^{-1}W A_\gamma).
$$

First show that $\omega(\gamma,\delta)$ fixes the value at zero of the zero term. In the rational case, $\gamma$, $\delta$, and their inverses preserve their respective filtrations. They induce a rational linear automorphism of the positive-degree Hom space $L_d$. The rational Weil action is compatible with this change of matrix coordinates. The normalized Haar mean on $L_d(\mathbb A)/L_d(E)$ is invariant under the resulting automorphism. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=244#L226)

In the unipotent case both $A_\gamma-I$ and $B_\delta-I$ strictly raise degree, and the inverses have the same property. Therefore the difference of the Hom action $Z\mapsto B_\delta Z A_\gamma^{-1}$ from the identity strictly raises degree. The action is the identity on $L_d^\perp/L_d$ and is upper unitriangular in decreasing degree on $L_d$, with determinant $1$. Both group elements also have determinant $1$. The parabolic formula for the split-model zero term therefore leaves it fixed, since the residual action and every determinant character are trivial.

Commute $\varrho(W)$ past $\omega(\gamma,\delta)$. Weil equivariance changes the translation matrix to $B_\delta^{-1}WA_\gamma$. The invariance of the zero-term value removes the outside operator $\omega(\gamma,\delta)$, proving the formula. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=252#L245) · [Matrix conjugation and the determinant factor in the split model](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l51-kadelic_mulvec "Starts at the first subsection for these definitions or lemmas")

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=252#L230)

### L254 Grading.IsGeneric.unipotent_mul_constTerm

Let $P$ obey the source generic character condition, and let $u$ satisfy both degree conditions of L35. Since $T^\sharp T=S_Y$, the character gives $P(ux)=\beta(TA_u,T)P(x)$. By L230 the new constant-term argument is $WA_u$, starting from $W$. The difference $WA_u-W$ has positive degree, so L185 gives $C_d(f;W)=\beta(WA_u,W)C_d(f;WA_u)$. Multiplying the identities gives

$$
P(ux)C_d(\omega(ug,h)f;W)
=\frac{\beta(TA_u,T)}{\beta(WA_u,W)}
\,P(x)C_d(\omega(g,h)f;W).
$$

The phase ratio lies on the unit circle and differs from $1$ whenever equality in L35 fails. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=261#L254)

### L265 Grading.constTermAtT_rat_mul

Take $\gamma,\delta$ to be source and target rational Bessel points. For $d=\lambda'$, the point $\delta$ belongs to the rational parabolic of L133. By L230 the constant-term matrix becomes $B_\delta^{-1}T A_\gamma$. This matrix is rational and its difference from $T$ has nonnegative degree. L176 leaves the constant-term value unchanged. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=269#L265)

### L277 Grading.isGeneric_unfoldStep

Assume $P$ is generic for the source and that $Y,Y'$ have the same constant $c$. Write $P'_x$ for the function in L149. View integration over $r$ as producing a functional to apply to $\omega(1,h)f$. For each fixed input, the integrand is continuous in the source variable. By L265 and the rational invariance of $P$, it is left invariant under the source rational Bessel points. Cocompactness makes it integrable for every input. The strong integral lemma for bounded operators on Banach spaces gives a continuous linear functional. Composing with $h\mapsto\omega(1,h)f$ makes $P'_x$ continuous. Target rational invariance in L265 also gives $P'_x(\delta h)=P'_x(h)$ for target rational Bessel points $\delta$. [Strong integral of a family of bounded operators](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=285#L271)

If $\delta$ is target unipotent and $B_\delta-I$ raises grades by at least two, then $B_\delta^{-1}-I$ does as well. Since $T$ lowers the grade by one, $B_\delta^{-1}T-T$ has positive degree. By L230 and L185 the integrand therefore acquires the factor $\beta(T,B_\delta^{-1}T)$. Using unitarity of $\delta$ and $TT^\sharp=S_{Y'}$, this phase equals

$$
\psi_E\!\left(\frac j2\operatorname{tr}(T^\sharp B_\delta T)\right)
=\psi_E\!\left(\frac j2\operatorname{tr}(S_{Y'}B_\delta)\right),
$$

This is precisely the target generic character. The factor can be taken outside the integral, so $P'_x$ satisfies the required target unipotent transformation law. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=290#L286)

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=290#L277)

## Absolute convergence, orbit cancellation, and unfolding

### L300 Action of the rational Bessel group and parabolic on matrix classes

A pair of rational points $(\gamma,\delta)$ acts on the quotient by $[W]\mapsto[B_\delta W A_\gamma^{-1}]$. Rationality follows from L127. Both side matrices have nonnegative degree, so any nonnegative-degree difference of representatives retains that property. The identity acts trivially and composition multiplies the two side matrices according to the group laws. This defines the group action. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=304#L300)

### L313 Grading.tsum_integral_eq_of_not_survives

Assume $d$ changes sign under reversal and $d\le\max(0,\lambda')$. Let $P$ be generic and let $y$ be continuous and left invariant under the target rational group. Put

$$
k_w(h,r)=P(rx)\,C_d(\omega(rx,h)\Phi;w)\,y(h),
$$

where $w$ is a rational matrix class. By L176 the kernel is independent of the choice of representative. L160 expresses the constant term as a composition of bounded linear maps with the strongly continuous Weil action, so each term is continuous. By L230 and rational invariance of the two factors,

$$
k_{(\gamma,\delta)\cdot w}(\delta h,\gamma r)=k_w(h,r).
$$

Agreement of the transformed class with $T$ can be tested using the matrix representative of L300, since a difference of nonnegative degree does not affect the positions in L208. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=330#L313)

For the absolute-sum bound uniform in $r$, translate by a source rational Bessel point to move $r$ into a fixed compact set of representatives. At the same time, for any target rational parabolic element $\delta$, replace $h$ by $\delta h$. Equivariance reindexes the chosen classes injectively. The quantity $\|P(rx)\omega(rx,1)\Phi\|$ is bounded uniformly on this compact set. Bound the remaining action by the operator norm of $\omega(1,\delta h)$ and apply the absolute-sum bound L191. This gives a constant $M$ such that for every subset $S$,

$$
\sum_{w\in S}|k_w(h,r)|\le M\,\|y(h)\omega(1,\delta h)\|_{\mathrm{op}}.
$$

With $h$ fixed and $\delta=1$, the bound is integrable over the finite source Bessel quotient. Hence summation and integration may be exchanged. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=336#L331)

Suppose $A\subseteq B$, the difference $B\setminus A$ is stable under the source rational Bessel group, and every class in it fails the test of L35. Split the difference into orbits of that group. The orbit unfolding writes the integral of one orbit as the integral on the quotient of the source Bessel group by the stabilizer of a representative $w$. Failure of the test produces a source unipotent element $u$ with a unit phase different from $1$. By L254 this phase is the multiplier of $k_w(h,r)$ when $r$ is multiplied on the left by $u$. The quotient-integral cancellation lemma for a nontrivial phase makes this stabilizer-quotient integral zero. Thus every orbit in the difference contributes zero, giving

$$
\sum_{w\in A}\int_{[B_Y]} k_w(h,r)\,dr
=\int_{[B_Y]}\sum_{w\in B} k_w(h,r)\,dr.
$$

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=349#L337) · [Orbit unfolding over a stabilizer quotient](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l132-integral_tsum_orbit) · [Cancellation of a quotient integral by a nontrivial phase](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l169-integral_quotmeasure_eq_zero_of_twist)

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=349#L313)

### L359 Grading.integral_besselGroup_unfold

Assume in addition that $y$ is rapidly decreasing. Write $\Gamma'$ for the full target rational group and $\Gamma'_B$ for the rational Bessel subgroup. For each $h$, the height bound gives $\delta_h\in\Gamma'$ such that $\|\omega(1,\delta_h h)\|$ grows at most as a fixed power of the height. Rapid decrease makes the product of $|y(h)|$ and this height power uniformly bounded. For $d=0$, the parabolic of L133 is the whole group $\Gamma'$, so L313 applies with $\delta_h$. The absolute sum is thus uniformly bounded in $h,r$. The source Bessel quotient and target full rational quotient both have finite measure, so the double integral, exchanges of summation and integration, and orbit unfolding have the necessary absolute integrability. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=375#L359) · [Height bound for the Weil kernel after rational translation](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height)

First use $d=0$. Let $A_0$ be the classes agreeing with $T$ and put $D=\Gamma'\cdot A_0$. L92 sends each class satisfying the phase test into $A_0$ by a rational target unitary element. Thus classes outside $D$ all fail the test. The complement of $D$ is stable under the source rational Bessel group, since L72 gives source invariance of $A_0$ and the two actions commute. Use L313 to remove the terms outside $D$. L191 identifies the sum over all matrix classes with the original theta kernel, so one may replace it by the sum over $D$ under the integral on $\Gamma'\backslash G'$.

For each $w\in A_0$, L72 says $\delta\cdot w\in A_0$ exactly when $\delta\in\Gamma'_B$. Therefore $A_0$ is a block in $D$, with stabilizer precisely $\Gamma'_B$. Block unfolding for the target rational action rewrites the integral of the sum over $D$ on $\Gamma'\backslash G'$ as the integral of the sum over $A_0$ on $\Gamma'_B\backslash G'$. It also gives integrability of the new integrand. [Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=380#L368) · [Unfolding a rational block in a quotient integral](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l106-integral_tsum_block)

Now use $d=\lambda'$. By L208 the sum over $A_0$ equals the sum over the agreement set $A_{\lambda'}$ for these new weights, since both equal the same Fourier mean. If a class in $A_{\lambda'}$ passes the test, L81 makes $W-T$ have nonnegative degree, so the class is $[T]$. The set $A_{\lambda'}\setminus\{[T]\}$ is stable under the source rational Bessel group. The agreement set is stable, and the degree formula for the standard map makes the action fix $[T]$. Use L313 again. The only remaining constant term is at $T$, and its source integral is $P'_x(h)y(h)$. Thus

$$
\int_{[B_Y]}P(rx)
\left(\int_{\Gamma'\backslash G'}\!
\theta(\omega(rx,h)\Phi)\,y(h)\,dh\right)dr
=\int_{\Gamma'_B\backslash G'} P'_x(h)y(h)\,dh.
$$

[Lean source · Comparing the two Fourier means and retaining the term at $T$](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=390#L376)

[Lean source](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=390#L359)
