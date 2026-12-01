# Graded groups in orthonormal coordinates and the coordinates of columns

Suppose the grading of $Y$ is compatible with the filling data. Match the string indices $0,\ldots,2o$ with $e_0,\ldots,e_{o-1},z,e_{o-1}^*,\ldots,e_0^*$ in that order and keep the original indices for the degree-zero block $X_0$. This requires changing the coordinates both for the group action and for the representation vectors used as columns. [Equivalence of the standard index sets](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l16-shapebesselindexequiv) · [Compatibility of the grading with the filling data](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l26-fillingfits)

The real Bessel systems needed for the coordinate change are constructed using discrete series and truncation. [Construction of the real Bessel systems](/proof/notes?file=src%2FNew%2FFilling%2FFillingData.lean#l56-dataexists_besselsystem)

The column coordinates become the coefficients of a Poincaré series. Its inner product is a sum of amplitudes restricted by finite congruence conditions. [Inner product expansion for the Poincaré series](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l177-petersson_poincare)

## Finite and archimedean coordinates of graded matrices

### L19 mem_unipotent_iff

Under this index correspondence, $\mathrm{grade}(i)=2o-2\,\mathrm{level}(i)$. This also holds on $X_0$, where $\mathrm{level}=o$. The requirement that $g-I$ strictly raise degree is therefore equivalent to allowing its nonzero entries only from higher levels to lower levels. This is the upper unitriangular condition for $\mathcal U$. For the Bessel subgroup, the test involves only the nonnegative-degree string columns, those indexed by $e_a$ and $z$. In these columns, entries in rows of degree at most the column degree must equal the identity entries. This is the frame condition for $\mathcal S$. Hence the two subgroups correspond to $\mathcal U,\mathcal S$. [Definitions of the graded subgroups](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l44-gradinggradeof "Starts at the first subsection for these definitions or lemmas") · [Lean source · Compare the subgroup conditions entry by entry](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=21#L19)

### L23 adelicToFin_adelicEquiv_inclX

In rational frame coordinates, $Y.\mathrm{inclX}(a)$ acts by the $X_0$ block of $a$ and the identity on the string. Passing to the finite components and changing to the lattice basis gives the block inclusion $\mathrm{inclHFin}(a_f)$, which uses the same block matrix and basis. [Lean source · Compare the finite matrices of the two inclusions](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=25#L23)

### L27 finiteEquiv_inclX

The map $\mathrm{finiteEquiv}$ changes the finite component to its lattice coordinates and adds conjugation by $\mathrm{inclHFin}(\eta)$. Since $\eta$ is central in $U(X_0)(\mathbb A_f)$, it commutes with every $a_f$, and the inclusions commute as well. Hence conjugation fixes the preceding result $\mathrm{inclHFin}(a_f)$. [Lean source · Centrality of $\eta$ cancels the conjugation](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=28#L27)

### L30 adelicToInf_inclX

At each infinite place the original matrix acts by $a_v$ on the $X_0$ block and by the identity on the string. The archimedean frame uses scale $1$ on $X_0$, while the identity on the string commutes with its scaling. Thus the transformed matrix still acts by $a_v$ on $X_0$ and fixes the other basis vectors, giving $\mathrm{toBesselH}(a_v)$. [Lean source · Compare the archimedean matrices block by block](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=34#L30)

## Coordinate isomorphism from Weyl representations to Bessel columns

### L38 weylBesselEquiv

At each infinite place let $W_v$ be the full Bessel function. The Bessel condition gives mutually inverse matrices $M_v,M'_v$ with $M_v$ carrying its value vector into Weyl coordinates. The equivariance identity is

$$
M_v W_v(g_v y_v)=S_v(g_v^{\mathsf T})^{\mathsf T}M_v W_v(y_v).
$$

Take the Kronecker products of the local matrices and rearrange the product indices to obtain mutually inverse $M,M'$. The function $W$ is the tensor of the local $W_v$. Multiplying the local equivariance identities gives $M W(g y)=S(g^{\mathsf T})^{\mathsf T}M W(y)$, where $S$ is the tensor of the local Schur matrices. [The Bessel condition gives the local matrices and equivariance identities](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FBesselExistence.lean#l21-fillingisbessel) · [Lean source · Form the Kronecker product and its inverse](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=43#L38)

Pair column coefficients with vectors of function values using the bilinear dot product. Put $A=M^{\mathsf T}$, acting on the coefficients. Then

$$
(A v)\cdot W(g y)
=v^{\mathsf T}M W(g y)
=\bigl(A S(g^{\mathsf T})v\bigr)\cdot W(y).
$$

Thus $A$ is the required linear isomorphism, with inverse $(M')^{\mathsf T}$. [Lean source · Move the Schur action to the coefficients in the dot product](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=46#L44)

[Lean source](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=46#L38)

### L51 columnCoords

All class stabilizers at the column level are trivial. Evaluation at class representatives therefore identifies the algebraic forms with the space that assigns a Weyl coefficient vector to each class. Apply $A$ to each vector to express it in Bessel coordinates. Combine the two indices $(c,i)$ into $\mathrm{Classes}\times\mathrm{BesselCoord}$ to obtain a finite-dimensional Euclidean space. Each step is an invertible linear map, and their composite is the column coordinate isomorphism. [Evaluation at class representatives with trivial stabilizers](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l109-freelevelequiv) · [Lean source · Compose evaluation, coordinate change, and reindexing](/?file=src%2FNew%2FFilling%2FColumnCoords.lean&view=source&end=53#L48)
