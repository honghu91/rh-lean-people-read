# Adelic coordinates and the first minimum of a lattice

Write $X$ for the frame of the Hermitian space $V$ and $\xi_X=X^{-1}\xi$ for a vector's adelic coordinates in this frame. When its finite part is integral entrywise, $\xi$ belongs to the base lattice $L_V$. Let $\|\xi\|_V$ be the Euclidean norm of the archimedean coordinates and $\lambda(V)$ the first minimum truncated at $1$. [Vector coordinates, lattice, and height](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l67-spacearchcoords "Starts at the first subsection for these definitions or lemmas")

Minkowski's second theorem bounds the product of the lengths of a whole short basis. [Length-product bound by replacing one column](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l161-minkowski_second)

## Coordinates and lattice transformations

### L18 stdForm_dotProduct_fst

At an archimedean place $v$, the standard Hermitian form has diagonal sign matrix $J_s$. Taking an archimedean component is a ring homomorphism that respects conjugation and finite sums. Hence the component of $\bar a^{\mathsf T}J_{\rm std} b$ at $v$ is $\bar a_v^{\mathsf T}J_s b_v$. [Lean source · Evaluating the pairing entry by entry at infinity](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=19#L18)

### L21 eq_zero_of_vecAtPoint_fst

Suppose the frame coordinates of a rational vector $a$ vanish at one archimedean place. Multiply by the invertible frame $X_v$ there to obtain $\Phi_v(a)=0$. The field embedding is injective on each coordinate, hence $a=0$. [Lean source · Multiplying back by the frame at the given place](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=22#L21)

### L24 move_vecAtPoint

Moving the frame by $g$ gives $Xg$ with inverse $g^{-1}X^{-1}$. Thus the new coordinates are the old ones multiplied on the left by $g^{-1}$. [Lean source · Coordinates in the moved frame](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=25#L24)

### L27 exists_smul_mem_baseLattice

For a given $\xi$, there are finitely many adelic frame coordinates and each of their finite parts is nonintegral at only finitely many places. The common-denominator lemma gives a nonzero natural number $N$ such that the finite frame coordinates of $N\xi$ are all integral. Thus the scaled vector lies in $L_V$. [A common denominator for finitely many adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean source · Clearing denominators in the finite coordinates](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=28#L27)

### L30 le_firstMinimum_iff

The first minimum $\lambda(V)$ is the infimum of $\{1\}\cup\{\|y\|_V:y\in L_V,\ y\ne0\}$. The set is nonempty and bounded below by $0$. Thus $l\le\lambda(V)$ is equivalent to $l\le1$ and $l$ being at most the length of every nonzero lattice vector. [Lean source · Characterizing lower bounds of the first minimum](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=31#L30)

### L33 firstMinimum_le

Set $l=\lambda(V)$ in the preceding result. Every nonzero $y\in L_V$ then satisfies $\lambda(V)\le\|y\|_V$. [Lean source · Taking the lower bound to be the first minimum](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=34#L33)

### L37 firstMinimum_le_one

The set defining the infimum contains $1$, so $\lambda(V)\le1$. [Lean source · Upper bound from truncation](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source#L37)

### L42 mem_and_norm_le_of_vecAtPoint

Suppose $\xi_X=N k\eta_Y$ and $\|k_v\|_{\rm op}\le c$ at each archimedean place. If $Nk_f$ is integral entrywise and $\eta\in L_W$, every entry of $Nk_f(\eta_Y)_f$ is a finite sum of products of integral elements. Thus $\xi\in L_V$. At each archimedean place $\|(\xi_X)_v\|\le Nc\|(\eta_Y)_v\|$. Square this inequality, sum over $v$, and take square roots to get $\|\xi\|_V\le Nc\|\eta\|_W$. [Lean source · Integrality at finite places and the norm at infinity](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=48#L39)

### L54 exists_smul_mulVec_mem_latticeBall

By the compact-set denominator lemma, one positive integer $c$ clears the denominators of the finite matrices in the compact set $\Omega$. For a direct argument, each matrix belongs to an open set of the form $N^{-1}$ times the integral matrices. Take a common multiple of the denominators in a finite subcover. Let $x=g^{-1}\mathrm{ratEmbed}(\gamma)g'$ with $x_f\in\Omega$ and archimedean operator norms at most $R$. The moving-frame identity gives the coordinates of $c\gamma y$ in $Vg$ by applying $cx$ to the coordinates of $y$ in $Vg'$. By L42, if $y\in L_{Vg'}$, then $c\gamma y\in L_{Vg}$ and its length is at most $cR\|y\|_{Vg'}$. [Clearing denominators uniformly on a compact set](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l89-exists_natcast_smul_mem_of_iscompact) · [Lean source · Clearing denominators on a compact set and applying the norm estimate](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=62#L50)

## Definiteness and a positive lower bound

### L65 form_eq_zero_of_norm_mul_lt_one

If $a,b\in L_V$, their finite frame coordinates are integral. Hence $h(a,b)=\bar a^{\mathsf T}Jb$ is integral at all finite places, making it an algebraic integer. At every archimedean place $J_s$ is a sign matrix of operator norm at most $1$, so

$$
|\Phi_v(h(a,b))|
\le \|a_v\|\|b_v\|\le\|a\|_V\|b\|_V .
$$

If the right-hand side is below $1$, the absolute value under every complex embedding is below $1$, since conjugate embeddings have the same absolute value. The absolute norm of a nonzero algebraic integer is a positive integer. Thus $h(a,b)=0$. [Vanishing of an algebraic integer from bounds at all embeddings](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l18-eq_zero_of_norm_%CF%86) · [Lean source · Integrality of the pairing and bounds at the embeddings](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=70#L64)

### L72 eq_zero_of_isotropic_of_definite

When all signs agree, $h(\xi,\xi)_v=\pm\sum_i|(\xi_X)_{v i}|^2$ at any archimedean place. If $h(\xi,\xi)=0$, every summand is zero, so the entire frame vector at that place is zero. Injectivity of the coordinates gives $\xi=0$. The rank-zero case follows directly. [Lean source · Vanishing of each summand in the definite form](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=75#L72)

### L79 one_le_firstMinimum

In the definite case, if a nonzero lattice vector $y$ has length below $1$, apply the pairing bound to $a=b=y$ to get $h(y,y)=0$. Definiteness would force $y=0$. Each nonzero lattice vector therefore has length at least $1$. The infimum is at least $1$ and truncation makes it equal to $1$. [Lean source · Applying definiteness to the vanishing pairing](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=81#L77)

### L85 firstMinimum_pos

Choose a common denominator $N\ge1$ for the entries of $X_f$, and take $C=\max(1,N\max_v\|X_v\|_{\rm op})$. For $0\ne y\in L_V$, the standard finite coordinates of $Ny$ are $NX_f(y_X)_f$. They are integral and $Ny\ne0$. The standard space is positive definite, so $1\le\|Ny\|_{\rm std}$. The coordinate estimate gives $\|Ny\|_{\rm std}\le C\|y\|_V$, so $\|y\|_V\ge1/C$. Since $C\ge1$, the infimum characterization yields $\lambda(V)\ge1/C>0$. [Lean source · Mapping to the standard positive definite lattice for the lower bound](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=90#L83)
