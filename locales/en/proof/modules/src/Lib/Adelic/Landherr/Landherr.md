# The local–global principle for Hermitian forms

Write $A^*$ for the conjugate transpose, and use the subscript $\mathbb A$ for entrywise embedding in the adeles of $E$. Let $D_s$ be the rational diagonal matrix $\operatorname{diag}(s_i)$, with $s_i\in\{1,-1\}$. The standard adelic form $D$ equals $D_s$ at the infinite places and the identity matrix at the finite places. After the first lemma, assume that the CM field $E$ is stably unramified. [The standard adelic form and framed spaces](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l268-space)

### L20 exists_norm_eq_norm_one_add_mul

Regard $1\times1$ matrices as scalars. Given an adele $\sigma$, seek $a,b$ with $b=1+\sigma a$ and $\bar a a=\bar b b$. At an infinite place with $\sigma\ne1$, take $a=b=(1-\sigma)^{-1}$. If $\sigma=1$, take $a=-1/2,b=1/2$. This supplies the infinite components.

For the finite part $x$, use the placewise valuations to choose an idempotent $e$ such that

$$
d=(1-e)(1+x)+e\,x(1-x)
$$

divides both $1+x$ and $x(1-x)$ in the finite adele ring. Write $1+x=dp$ and $x(1-x)=dq$. The identity $(2-x)(1+x)-x(1-x)=2$ gives $d((2-x)p-q)=2$. Since $2$ is a unit in the finite adele ring, $d$ is a unit. Take

$$
a=d^{-1}(xe+\bar e-1),\qquad b=d^{-1}(x\bar e+1-e).
$$

The second parenthesis minus $x$ times the first is $d$, so $b=1+xa$. By $e^2=e$ and $\bar e^2=\bar e$, the cross terms in the product of each parenthesis with its conjugate vanish. Each product equals $x\bar x e\bar e+(1-e)(1-\bar e)$. Multiplying by $\bar d^{-1}d^{-1}$ gives equality of norms. Combine the infinite and finite components to obtain the two adeles. [Choosing a common generator by local valuations](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l27-isvaluationpair_ohat)

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=27#L20)

### L32 exists_form_eq_one

Assume $K^*=K$ and $z^*K_{\mathbb A}z=1$. For vectors over the field write $\langle u,v\rangle=u^*Kv$ and $Q(u)=\langle u,u\rangle\in E^+$. Let $T$ be a finite set of finite places. Positivity of the adelic form $Q$ at all infinite places and valuation $1$ at the places of $T\cup\bar T$ specify an open neighborhood of $z$ in the adelic column space. Additive strong approximation gives a field-valued column plus a finite adelic correction supported away from $T\cup\bar T$ in this neighborhood. The correction and its conjugate both vanish at the prescribed places, and there is no infinite correction, so the field-valued column satisfies the desired conditions. [Additive strong approximation for matrices](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean#l41-denserange_rat_matrix_add)

First take $T=\varnothing$ to find a field-valued vector $u$ with $p=Q(u)$ totally positive. The embeddings of the CM type of $E$ restrict to all real embeddings of $E^+$. In particular $p\ne0$. Let $S$ be the finite set of places at which $p$ fails to be a local unit. Approximate again at $S$ to obtain a field-valued vector $v$ such that $q=Q(v)$ is a unit at every place of $S\cup\bar S$. Set $B=(\langle u,v\rangle+\langle v,u\rangle)/2\in E^+$ and $\mu=pq-B^2$. The two-squares lemma over $E^+[J]/(J^2-\mu)$ gives

$$
(a_0+a_1J)^2+(b_0+b_1J)^2=p .
$$

Comparing the constant and $J$ coefficients gives $a_0^2+b_0^2+\mu(a_1^2+b_1^2)=p$ and $a_0a_1+b_0b_1=0$. This quadratic algebra has basis $1,J$, including when $\mu=0$. [Two squares from the local unit conditions](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FSumOfTwoSquares.lean#l14-exists_sq_add_sq_quadraticalgebra) · [Restriction of a CM type to the real subfield](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l28-bijective_cmtype_restrict)

Take $i^2=-1$ with $\bar i=-i$. Set $\alpha=a_0+ib_0$ and $\beta=ia_1-b_1$. The two identities give $\bar\alpha\alpha+\mu\bar\beta\beta=p$ and $\bar\alpha\beta=\bar\beta\alpha$. Put $v_0=v-(B/p)u$. Direct expansion gives

$$
Q(v_0)=\frac{\mu}{p},\qquad
\langle u,v_0\rangle+\langle v_0,u\rangle=0 .
$$

When expanding $Q(w)$ for $w=(\alpha/p)u+\beta v_0$, the cross terms cancel by the two conjugate symmetry relations. The remaining value is $(\bar\alpha\alpha+\mu\bar\beta\beta)/p=1$, so $w^*Kw=1$. [The square root $i$ in a stably unramified field](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80)

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=50#L32)

### L57 exists_rat_frame_of_adelic

Assume $J^*=J$ and that an adelic matrix $X$ satisfies $X^*J_{\mathbb A}X=\sum_{i\in I}s_iE_{ii}$. Induct on the finite set $I$, allowing $J,X$ to change in the induction step. For $I=\varnothing$ choose the zero matrix over the field.

Suppose the claim is proved for $I$ and add $j\notin I$. Put $c=s_j$ and $u=c e_j$, where $e_j$ is the $j$th standard column. By the new diagonal identity $(Xu)^*J_{\mathbb A}(Xu)=c$. Apply the representation of $1$ to $cJ$ to get a field-valued column $w$ with $w^*Jw=c$. In the adeles set

$$
P=uu^*,\qquad y=w^*J_{\mathbb A}X,\qquad
r=y(1-P),\qquad \sigma=yu .
$$

Use the scalar equal-norm lemma to obtain $b=1+\sigma a$ with $\bar a a=\bar b b$. Set $Y=X(1-P+uar)$ and $J'=J-cJww^*J$. Since $u^*u=1$ and $X^*J_{\mathbb A}X$ acts by $c$ on $u$, the two cross terms in the expansion of $Y^*J_{\mathbb A}Y$ vanish. The two identities are

$$
Y^*J_{\mathbb A}Y=\sum_{i\in I}s_iE_{ii}+c\,r^*\bar a a r,\qquad
w^*J_{\mathbb A}Y=b r .
$$

Subtract to get $Y^*J'_{\mathbb A}Y=\sum_{i\in I}s_iE_{ii}$. The matrix $J'$ is Hermitian, so induction gives a matrix $A$ over the field whose Gram matrix for $J'$ is that diagonal. Let $P_J=1-cww^*J$. The identity $w^*Jw=c$ gives $w^*JP_J=0$ and $P_J^*JP_J=J'$. The summands of the field-valued matrix $P_JA+w e_j^*$ are therefore orthogonal for $J$. Its Gram matrix is $\sum_{i\in I}s_iE_{ii}+cE_{jj}$, completing the induction. [Representing $1$ by a vector over the field](#l32-exists_form_eq_one) · [Equal norms for adelic scalars](#l20-exists_norm_eq_norm_one_add_mul)

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=75#L57)

### L82 Space.landherr

Let $V,W$ be framed unitary spaces with the same sign list $s$. Let $X_s$ be the adelic frame for the standard signed space, so $X_s^*(D_s)_{\mathbb A}X_s=D$. For $Y=V,W$, its frame $x_Y$ satisfies $x_Y^*(J_Y)_{\mathbb A}x_Y=D$, hence the Gram matrix of $x_Y X_s^{-1}$ for $J_Y$ is $(D_s)_{\mathbb A}$. Use the preceding lemma for the full index set to get a field-valued matrix $A_Y$ with $A_Y^*J_Y A_Y=D_s$. Since $D_s$ is invertible, determinants show that $A_Y$ is invertible. Then $a=A_V A_W^{-1}$ satisfies

$$
a^*J_V a=(A_W^{-1})^*D_s A_W^{-1}=J_W .
$$

[Frame of the standard signed space](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l203-signedspace) · [Obtaining a frame over the field from an adelic frame](#l57-exists_rat_frame_of_adelic)

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=86#L82)

### L91 Space.exists_eq_move

Take $a$ from the preceding lemma and set $g_0=x_V^{-1}a_{\mathbb A}x_W$. The frame Gram identities and $a^*J_Va=J_W$ give $g_0^*Dg_0=D$. Let $g$ be the adelic unitary element corresponding to $g_0$. Then $x_W=a_{\mathbb A}^{-1}x_Vg_0$. For any $\gamma\in U(J_W)(E)$, conjugating its matrix $x_W^{-1}\gamma_{\mathbb A}x_W$ in the coordinates of $W$ by $g_0$ gives $x_V^{-1}(a\gamma a^{-1})_{\mathbb A}x_V$. This is the embedding of the field-valued point $a\gamma a^{-1}$ in the coordinates of $V$, proving compatibility of the frame change with the action of the rational points. [Isometry over the number field](#l82-spacelandherr) · [Embedding rational group elements in frame coordinates](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l282-spaceratembed)

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=95#L91)
