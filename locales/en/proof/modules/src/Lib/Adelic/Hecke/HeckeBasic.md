# Abstract Hecke operators as finite coset sums

Let $\pi$ be a representation of $G$ on the $A$-module $W$, with $K\le G$. Choose a representative $r_q$ for each coset $q$ in $G/K$. Write $T_f$ for the operator defined by the coset sum of a function $f:G\to A$. If $v$ is fixed by $K$ and $f$ is right $K$-invariant, the value $f(r_q)\pi(r_q)v$ depends only on the coset. [Definitions of level spaces and Hecke actions](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l94-levelspace "Starts at the first subsection for these definitions or lemmas")

### L16 HasFiniteCosets

Require that only finitely many $q$ have $f(r_q)\ne0$. If $f$ is right $K$-invariant, this says that the support of $f$ is contained in a finite union of cosets $gK$. [Lean source · Finiteness on the chosen coset representatives](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=16#L14)

### L19 IsBiInvariant

In addition to the finiteness condition at L16, require $f(gk)=f(g)$ and $f(kg)=f(g)$ for $g\in G$ and $k\in K$. [Lean source · Combine finiteness and two-sided invariance](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=19#L18)

### L25 heckeFun_sum

Apply the defining sum for $T_f$ to $v$. Where $f(r_q)=0$, the operator term vanishes. Thus the sum is over $S_f=\{q:f(r_q)\ne0\}$, which is finite by L16, giving

$$
T_fv=\sum_{q\in S_f}f(r_q)\pi(r_q)v .
$$

[Lean source · Restrict the sum to its finite support](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=26#L25)

### L31 map_heckeFun

Suppose the linear map $L$ satisfies $L(\pi(g)v)=\pi'(g)L(v)$ on the orbit of the given vector. Move $L$ through the finite sum from L25 and use this identity on each orbit vector. The result is $T_f L(v)$ in the representation $\pi'$. [Lean source · Apply equivariance term by term](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=32#L31)

### L34 levelSpace_anti

If $K\subseteq K'$, any vector fixed by $K'$ is fixed by $K$. Thus the fixed space for the larger subgroup lies in that for the smaller one. [Lean source · Restrict the fixed-vector condition](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source#L34)

### L40 isBiInvariant_doubleCoset

For compact open $K$, the double coset $KgK$ is compact as a continuous image of a product of two compact spaces. Its image in the discrete quotient $G/K$ is finite. Multiplication by $K$ on either side preserves $KgK$, so its indicator satisfies L19. [Lean source · A compact double coset has finite image in the discrete quotient](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=45#L38)

### L54 heckeFun_eq_sum

Assume $f$ is right $K$-invariant and $v$ is fixed by $K$. Take a finite index set $S$ and elements $a_i$ such that the $a_iK$ for $i\in S$ are distinct and cover the support of $f$. This gives finiteness for $f$ as in L16. On each of these cosets replace $r_q$ by $a_i$, since right multiplication by $K$ preserves both the coefficient $f$ and the orbit vector $\pi(a_i)v$. All remaining terms vanish, giving $T_fv=\sum_{i\in S}f(a_i)\pi(a_i)v$. [Lean source · Replace the representatives in a finite coset cover](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=58#L49)

### L63 heckeFun_eq_sum_pullback

Keep $f$ right $K$-invariant and $v$ fixed by $K$. If $\theta:G'\to G$ satisfies $\theta(a)^{-1}\theta(b)\in K$ exactly when $a^{-1}b\in J$, it induces an injection $G'/J\to G/K$. Assume the nonzero cosets for $f$ are in this image and $f(\theta(r_q))$ vanishes off a finite set $S\subseteq G'/J$. Then the $\theta(r_q)$ for $q\in S$ meet the distinctness and covering conditions for the finite coset sum, giving $T_fv=\sum_{q\in S}f(\theta(r_q))\pi(\theta(r_q))v$. [Sum using any finite set of coset representatives](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l54-heckefun_eq_sum) · [Lean source · Pull the finite sum back along the coset injection](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=67#L60)

### L72 heckeFun_comp

A surjective homomorphism $a:G'\to G$ with $a^{-1}(K)=J$ induces a bijection $G'/J\to G/K$. Let $F=f\circ a$ be supported on finitely many of these cosets, and assume that on $v$ the actions agree as $\rho(g)v=\pi(a(g))v$. Elements of $J$ map into $K$, so $v$ is also fixed by $J$ in $\rho$. The formula from L63 shows that both sums have the same coefficients and orbit vectors under this correspondence, so the actions agree. [Lean source · Match cosets and their terms along a group surjection](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=74#L69)

### L78 apply_heckeFun

Left multiplication by $x$ gives the bijection $gK\mapsto xgK$ on $G/K$. It sends the finite support of $f$ to that of $f_x(g)=f(x^{-1}g)$. Taking $xr_q$ as representatives gives $f_x(xr_q)=f(r_q)$ and $\pi(xr_q)v=\pi(x)\pi(r_q)v$. Hence $T_{f_x}v=\pi(x)T_fv$. [Lean source · Reindex the nonzero cosets by left translation](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=80#L78)

### L87 heckeFun_heckeFun

Let $f$ be right $K$-invariant and $v$ be fixed by $K$. Each of $f$ and $f'$ is nonzero at only finitely many chosen representatives. Expand $T_{f'}$ as a finite sum and apply the left translation formula to each term. For the set $S_{f'}$ of nonzero cosets of $f'$, the resulting expression for $T_{f'}T_fv$ is [Left translation of the Hecke action](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l78-apply_heckefun)

$$
\sum_{q\in S_{f'}} f'(r_q)\,T_{g\mapsto f(r_q^{-1}g)}v
=T_{f' * f}v,\qquad
(f' * f)(g)=\sum_{q\in S_{f'}} f'(r_q)f(r_q^{-1}g).
$$

The exchange of sums involves only finitely many translations, each with finite coset support. [Lean source · Exchange the finite sums after translating](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=91#L82)

### L95 heckeFun_mem_levelSpace

If $\chi'(k)f(kg)=f(g)$ for $k\in K'$, substitute $k^{-1}g$ for the argument to obtain $f(k^{-1}g)=\chi'(k)f(g)$. L78 expresses $\pi(k)T_fv$ as the action of the left-translated function. The scalar comes out of the sum, giving $\pi(k)T_fv=\chi'(k)T_fv$. Thus the output belongs to the level space with character $\chi'$. [Lean source · Left covariance of the function gives the character condition on the output](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=96#L95)

### L100 IsBiInvariant.heckeFun_mem

Bi-invariance gives finiteness and right invariance, and supplies the left covariance condition in L95 with $K'=K$ and $\chi'=1$. Hence $T_f$ maps $K$-fixed vectors into the same fixed space. [Lean source · Specialize the level-space lemma to the trivial character](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=101#L100)
