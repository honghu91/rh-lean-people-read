# Idempotents, residues, and conjugation of finite adeles

Let $E$ be a number field with completion $E_w$ at each finite place $w$ and local ring of integers $\mathcal O_w$. Write $v_w$ for the multiplicative valuation and $\widehat{\mathcal O}_E=\prod_w\mathcal O_w$. The finite adele ring is the restricted product of the $E_w$ relative to the $\mathcal O_w$, with componentwise ring operations. [Components, integer rings and residue maps for the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l87-singleadele "Starts at the first subsection for these definitions or lemmas")

### L13 finAdele_add_apply

Addition is componentwise in the restricted product, giving $(x+y)_w=x_w+y_w$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L13)

### L15 finAdele_sub_apply

Subtraction is componentwise in the restricted product, giving $(x-y)_w=x_w-y_w$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L15)

### L17 finAdele_neg_apply

Additive inverse is componentwise in the restricted product, giving $(-x)_w=-x_w$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L17)

### L19 finAdele_one_apply

The family with component $1$ everywhere belongs to the restricted product and is the multiplicative identity, so $1_w=1$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L19)

### L21 finAdele_pow_apply

Projection to $E_w$ preserves the identity and multiplication, so $(x^k)_w=x_w^k$ for each $k\in\mathbb N$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L21)

### L23 finAdele_natCast_apply

Projection to $E_w$ preserves $0,1$ and addition, so the image of a natural number $k$ in the finite adeles has at $w$ the image of $k$ in $E_w$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L23)

### L25 finAdele_zero_apply

The family with component $0$ everywhere is the additive identity, giving $0_w=0$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L25)

### L27 v_inv

For a finite idele $x$, project $xx^{-1}=1$ to $E_w$ to obtain $x_w(x^{-1})_w=1$. Thus $x_w\ne0$ and $(x^{-1})_w=(x_w)^{-1}$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=28#L27)

### L31 idem

For any set $S$ of finite places, take $e_S$ with value $1$ on $S$ and $0$ elsewhere. Each component belongs to its $\mathcal O_w$, so $e_S$ defines a finite adele.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L31)

### L33 reduceAt_algebraMap

For $a\in\mathcal O_E$, the embedding of global integers into $\widehat{\mathcal O}_E$ takes $a$ at $w$ to its image in $\mathcal O_w$. Taking the residue then gives the natural map $\mathcal O_E\to\mathcal O_w/\mathfrak m_w$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L33)

### L35 idem_apply

By definition of $e_S$, we have $(e_S)_w=\mathbf 1_{w\in S}$ with indicator values in $E_w$. [Definition](#l31-idem)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L35)

### L37 idem_mem_Ô

Whether or not $w$ belongs to $S$, the value $(e_S)_w$ is either $0$ or $1$, with valuation at most $1$. Hence $e_S\in\widehat{\mathcal O}_E$. [Placewise integrality criterion](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l96-%C3%B4 "Starts at the first subsection for these definitions or lemmas")

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L37)

### L39 reduceAt_idem

If $w\in S$, the value of $e_S$ at $w$ is $1$ and its residue is $1$. If $w\notin S$, the component is $0$ and its residue is $0$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=40#L39)

### L42 idem_mul_self

For every $w$ the component $(e_S)_w$ lies in $\{0,1\}$, so $(e_S)_w^2=(e_S)_w$. Equality in every component gives $e_S^2=e_S$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L42)

### L44 idem_compl

For each $w$ the indicators of $S$ and $S^{\mathrm c}$ sum to $1$. Equality in each component gives $e_{S^{\mathrm c}}=1-e_S$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L44)

### L46 exists_idele_eq_uniformizer_zpow

Suppose the integer-valued function $d(w)$ has finite support and choose a uniformizer $\pi_w$ in each $E_w$. Set $x_w=(\pi_w^{-1})^{d(w)}$. Every component is nonzero, and outside the support of $d$ both $x_w$ and $x_w^{-1}$ equal $1$. Both families lie in the restricted product and multiply componentwise to $1$. Thus $x$ is a finite idele with the specified components.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=47#L46)

### L51 idem_of_mem

For $w\in S$, the indicator at $w$ takes value $1$. [Component formula](#l35-idem_apply)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L51)

### L53 idem_of_notMem

For $w\notin S$, the indicator at $w$ takes value $0$. [Component formula](#l35-idem_apply)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L53)

### L55 idem_mul_mem_Ô

The component $(e_Sx)_w$ equals $x_w$ if $w\in S$ and $0$ elsewhere. The latter components are integral, so $e_Sx\in\widehat{\mathcal O}_E$ exactly when $v_w(x_w)\le1$ for every $w\in S$. [Placewise integrality criterion](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l96-%C3%B4 "Starts at the first subsection for these definitions or lemmas")

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L55)

### L57 reduceAt_eq_zero

For $x\in\widehat{\mathcal O}_E$, the residue of $x$ at $w$ vanishes exactly when $x_w\in\mathfrak m_w$, which says $v_w(x_w)<1$. This also follows by comparing the residue with zero in the residue equality criterion. [Criterion for equality of residues](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l19-residue_eq_iff_valuation_sub_lt_one)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=58#L57)

### L60 isUnit_Ô

If $x$ is invertible in $\widehat{\mathcal O}_E$, both $x_w$ and its inverse belong to $\mathcal O_w$ for every place. Thus $v_w(x_w)\le1$ and $v_w(x_w)^{-1}\le1$, giving $v_w(x_w)=1$. Conversely, if all valuations are $1$, then $x_w\ne0$ and $x_w^{-1}\in\mathcal O_w$ for every $w$. The componentwise inverse belongs to $\widehat{\mathcal O}_E$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=61#L60)

### L65 Typeclass instance L65

Let $E$ be a CM field. Conjugation interchanges the components at $w$ and $\bar w$ and preserves the local valuation under the isomorphism of completions. Thus it preserves $\widehat{\mathcal O}_E$, and the involution on the finite adeles restricts to this subring. [Formula for the conjugate components and preservation of integrality](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l150-%E6%9C%89%E9%99%90%E9%98%BF%E4%BB%A3%E5%B0%94%E7%8E%AF%E7%9A%84%E5%85%B1%E8%BD%AD "Starts at the first subsection for these definitions or lemmas")

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L65)

### L67 coe_star_Ô

Conjugation of integral finite adeles is the restriction of conjugation on the ambient ring. Thus the inclusion commutes with conjugation. [Involution on the integral subring](#l65-类型类实例-l65)

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L67)

### L69 v_star_apply

Let $c_{\bar w,w}\colon E_{\bar w}\to E_w$ be the map induced by complex conjugation. The $w$ component of the conjugate is $c_{\bar w,w}(x_{\bar w})$. The local isomorphism preserves the multiplicative valuation, giving $v_w((\bar x)_w)=v_{\bar w}(x_{\bar w})$. [Conjugation preserves the local valuation](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l250-conjloc "Starts at the first subsection for these definitions or lemmas")

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L69)

### L71 q_star

The prime ideal of $\bar w$ is the inverse image of the prime ideal of $w$ under complex conjugation on $\mathcal O_E$. The ring automorphism induces an isomorphism of the residue fields, so $q_{\bar w}=q_w$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=72#L71)

### L74 star_idem

At place $w$, conjugation takes the component of $e_S$ at $\bar w$ and transports it to $E_w$. The local map preserves $0,1$, so that component is $\mathbf 1_{\bar w\in S}$. Equality componentwise gives $\overline{e_S}=e_{\{w:\bar w\in S\}}$.

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source#L74)

### L76 star_singleAdele

Assume $\bar u=w$ and let $z\in E_u$. Write $j_u(z)$ for the finite adele supported at $u$ with value $z$ there. Since $\bar w=u$, its conjugate at $w$ has value $c_{u,w}(z)$. For $v\ne w$ we have $\bar v\ne u$, so the conjugate component at $v$ is the local image of $0$. Thus $\overline{j_u(z)}=j_w(c_{u,w}(z))$. [Components of a single-place adele](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l87-singleadele "Starts at the first subsection for these definitions or lemmas")

[Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean&view=source&end=77#L76)
