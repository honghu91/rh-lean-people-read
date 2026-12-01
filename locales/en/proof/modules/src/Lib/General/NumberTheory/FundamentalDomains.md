# Existence and volumes of three fundamental domains

The archimedean coordinates of adelic lattices, graded unipotent coordinates, and skew-adjoint integers each require fundamental domains with unique representatives. The volume normalization is compatible with averaging adelic lattice point counts. [Fundamental domain of an adelic lattice](#l18-exists_fundamental_domain_classlattice)

## Adelic lattices and graded coordinates

### L18 exists_fundamental_domain_classLattice

Let $m\in\mathrm{GL}_n(\mathbb A_f)$ and assume all $t_{j,v}$ are nonzero. Put $L_{\rm rat}=\{\xi\in E^n:m\xi_f\in\mathcal O^n\}$ and let $L_\infty$ be its archimedean image scaled coordinatewise by $t_{j,v}$. A positive integer clears the finite denominators of both $m,m^{-1}$, so $L_{\rm rat}$ lies between two rational scalings of the standard integral lattice. Archimedean embedding and the nonzero coordinate scalings give a full lattice $L_\infty$. Choose the half-open parallelotope $F$ of a lattice basis. Each point has a unique translate by $L_\infty$ lying in $F$. [Lean source · Obtain a measurable strict fundamental domain from a lattice basis](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=37#L35)

Let $C$ have archimedean block $\operatorname{diag}(t_{j,v})$ and finite block $m$. For an adelic point $x$, the condition that $m(\xi_f+x_f)$ be integral picks a rational affine coset of $L_{\rm rat}$. The coset is nonempty because the finite condition defines a nonempty open coset and rational points are dense in the finite adeles. The archimedean components of $C(\xi+x)$ for these candidates $\xi$ therefore run over one coset of $L_\infty$. Precisely one lies in $F$. Apply the lattice point averaging formula to $F\times\mathcal O^n$ with the inverse frame $C^{-1}$ to obtain

$$
|\det C^{-1}|_{\mathbb A}\operatorname{vol}(F)\operatorname{vol}(\mathcal O)^n=1 .
$$

The finite determinant modulus is $\mathrm{genIndex}(\det m)^{-1}$ and the archimedean one is $\prod_v|\prod_j t_{j,v}|^2$. This gives

$$
\operatorname{vol}(F)
=\frac{\prod_v|\prod_j t_{j,v}|^2}
{\mathrm{genIndex}(\det m)\operatorname{vol}(\mathcal O)^n}.
$$

[Averaging the translated lattice point count](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l27-lintegral_encard_rat_points) · [Lean source · The finite coset and the unique archimedean representative give count one](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=35#L18)

[Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=37#L18)

### L42 Filling.existsUnique_mul_mem_box

Let a finite family of coordinates $c_i:G\to V_i$ separate the elements of the group, with natural-number degrees $\deg i$. For an element $\gamma$ of the subgroup $\Gamma$ whose lower-degree coordinates agree with those of the identity, right multiplication by it shifts coordinate $i$ by $c_i(\gamma)\in L_i$. Applying this to $\gamma=1$ gives $c_i(1)=0$. Assume also that each shift in $L_i$ is realized by some $\gamma$ whose other coordinates of the same or lower degree are zero. Let $F_i$ be strict fundamental domains for the $L_i$. [Lean source · State the graded coordinate and shift hypotheses](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=46#L39)

Process the coordinates in order of increasing degree. For the current coordinate, choose the unique $L_i$ shift into $F_i$, then multiply on the right by an element realizing the shift. The coordinates already processed stay fixed since that element is zero in the other coordinates of the same or lower degree. After finitely many steps every coordinate of $x\gamma$ lies in the required box. [Lean source · Move one coordinate at a time into its fundamental domain](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=51#L49)

If both $\gamma,\gamma'$ work, set $\delta=\gamma^{-1}\gamma'$. Induct on the degree and assume the lower-degree coordinates of $\delta$ vanish. Then $c_i(x\gamma')=c_i(\delta)+c_i(x\gamma)$ with $c_i(\delta)\in L_i$. Both coordinate values lie in $F_i$, so the strict fundamental domain forces $c_i(\delta)=0$. After all the coordinates vanish, injectivity gives $\delta=1$, hence $\gamma=\gamma'$. [Lean source · Uniqueness of the shifts gives uniqueness in the group](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=49#L46)

[Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=51#L42)

## The real lattice of skew-adjoint integers

### L56 Filling.exists_fundamental_domain_im_skew

Suppose $E$ is stably unramified, meaning it contains a primitive $5040$th root of unity. Take an integral unit $\epsilon$ with $\epsilon^2=-1$ and $\bar\epsilon=-\epsilon$. The skew-adjoint integers are exactly $\epsilon\mathcal O_{E^+}$ because division by the unit $\epsilon$ gives an integer fixed by conjugation. At each chosen complex embedding $\Phi_v(\epsilon)=\pm i$. Thus $s\mapsto(t_v\operatorname{Im}\Phi_v(s))_v$ is the embedding of the integer lattice of the real subfield followed by diagonal scaling with absolute factors $|t_v|$. [Construct the integral unit from stable unramifiedness](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [Lean source · Identify the skew-adjoint lattice using a square root of minus one](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=68#L53)

The lattice of integers of the real subfield has covolume $\sqrt{|D_{E^+}|}$, and $|D_E|=|D_{E^+}|^2$. Thus after scaling, the fundamental domain has volume $(\prod_v|t_v|)|D_E|^{1/4}$. Each $t_v$ is nonzero, so the scaling is an invertible linear map and transports both existence and uniqueness of the strict fundamental representatives. [Lean source · Compute the volume by the discriminant and diagonal change of variables](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=74#L69)

[Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=74#L56)
