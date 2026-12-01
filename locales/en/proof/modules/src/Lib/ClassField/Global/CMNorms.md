# CM norms, real signs, and splitting characters

Let $L$ be a CM field and $K=L^+$ its maximal real subfield. Write $\bar x$ for conjugation over $L/K$.

## Norms of finite adeles and infinite places

### L18 finAdeleIncl_adeleNorm_eq_mul_star

The norm of an element of $L$ in the quadratic extension is $y\bar y$. On the diagonal image of $L$, the finite adelic norm followed by inclusion back into the finite adeles of $L$ therefore equals $y\mapsto y\bar y$. Both maps are continuous. The diagonal image is dense and the target is Hausdorff, so the equality holds on all finite adeles. [Lean source · Compare the two maps on the dense diagonal image](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=20#L18)

### L28 bijective_cmType_restrict

Each real embedding $K\hookrightarrow\mathbb R$ has two complex extensions to $L$, interchanged by conjugation. Thus each real place has exactly one infinite place of $L$ above it. The CM type picks one representative of each conjugate pair, which restricts to the corresponding real embedding of $K$. The real embeddings of a totally real field are uniquely determined by their places, so restriction gives a bijection. [Lean source · Compare the infinite places and their chosen embeddings](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=30#L28)

## Three consequences of the Artin sign rule

### L35 exists_eq_principalIdele_mul_norm

Let $\chi$ be the quadratic Galois character cutting out $L/K$, and set $f=\chi\circ\operatorname{Art}$ on the finite idele group of $K$. Since $L$ is totally imaginary, $\chi$ is nontrivial on complex conjugation at every real place. The Artin sign rule gives, for $a\in K^\times$,

$$
f(a_f)=1
\quad\Longleftrightarrow\quad
\prod_{\tau:K\hookrightarrow\mathbb R}\tau(a)>0 ,
$$

where $a_f$ is the principal finite idele. The global norm theorem says that $b$ belongs to the kernel of $f$ exactly when $b=x_f N_{L/K}(z)$ for a totally positive $x\in K^\times$ and a finite idele $z$ of $L$. [Artin sign rule](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FArtinReciprocity.lean#l134-char_artinmap_principalidele_eq_one_iff) · [The global kernel consists of totally positive principal ideles times norms](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l62-char_artinmap_eq_one_iff) · [Lean source · Apply the sign rule to the CM type](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=50#L39)

**Decomposing a conjugation-invariant finite idele.** If $t$ is fixed by conjugation, Galois descent for finite adeles gives a preimage of $t$ in the finite adeles of $K$. Its inverse is fixed too, so the preimage $b$ is a finite idele of $K$. Take a prescribed family of signs $(s_v)$ at the infinite places whose product is $1$. If $f(b)=1$, choose $r_v=s_v$. If $f(b)=-1$, choose signs $r_v$ negative at exactly one place. To choose $a\in K^\times$ with signs $r_v$, use weak approximation at the infinite places of $L$ to find $y$ with the specified signs of $\operatorname{Re}\Phi_v(y)$. Take $a=\operatorname{Tr}_{L/K}(y)$, so $\Phi_v(a)=2\operatorname{Re}\Phi_v(y)$.

Now $f(a_f)=f(b)$, so $b/a_f$ is in the kernel of $f$. By the global norm theorem, $b/a_f=x_fN_{L/K}(z)$ with $x$ totally positive. After inclusion into the finite adeles of $L$, the norm becomes $z\bar z$, giving $t=(ax)_f z\bar z$. If $t=1$, then $b=1$ and the initial choice was $r_v=s_v$. Multiplication by the totally positive $x$ preserves these signs. [Galois descent for finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l150-mem_range_finadeleincl_iff) · [Lean source · Choose the signs by weak approximation and apply the norm theorem](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=68#L51)

**A norm identity forces a positive product of signs.** Suppose $a\in L^\times$ is fixed by conjugation and satisfies $a_f z\bar z=1$. Then $a\in K^\times$. Injectivity of the inclusion of finite ideles gives $a_fN_{L/K}(z)=1$ over $K$. Norms lie in the kernel of $f$, so $f(a_f)=1$. The sign rule then gives $\prod_v\Phi_v(a)>0$. [Lean source · Pull the norm identity back to $K$ by injectivity](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=70#L65)

**The splitting character at a conjugation-fixed place.** Let $w=\bar w$ and let $v$ be the place below it. The splitting character $\upsilon$ inverts under conjugation and is trivial on local units, so $\upsilon(\varpi_w)$ has square $1$. Suppose it equals $1$. A finite idele $b$ of $K$ supported at $v$ remains supported at $w$ after inclusion into $L$, since a conjugation-fixed place is the unique place above $v$ in this quadratic extension. Its $\upsilon$-value is therefore $1$.

By the first construction, write $b$ as $a_fN(z)$ with $a\in K^\times$. Since $\upsilon$ is trivial on $z\bar z$, the $\upsilon$-value of the included idele is $\upsilon(a_f)$. It is trivial on the full principal idele, and the archimedean character is the product of the phases. The phases here are real signs, whose inverses equal themselves. Thus $\upsilon(a_f)=\prod_\tau\operatorname{sgn}(\tau(a))$. Its value is $1$, so the product of the real embeddings is positive, giving $f(a_f)=1$ and then $f(b)=1$. The local Artin image is therefore in $\ker\chi$. This makes $v$ split completely in $L/K$, contrary to $w=\bar w$. Hence $\upsilon(\varpi_w)=-1$. [Local Artin image and the decomposition group](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l116-isplaceoverartinat_trivial_iff_decompgroup_le) · [Lean source · Use local units, signs, and decomposition groups to exclude the value $1$](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=78#L71)

[Lean source](/?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean&view=source&end=78#L35)
