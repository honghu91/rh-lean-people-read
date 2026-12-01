# Adelic frames and their rational Gram matrices

Let $E$ be a number field. Assume that $E$ is CM when conjugation is used. Let the sign function $s$ take values in $\{1,-1\}$. The standard adelic form $D=\operatorname{stdForm}(E,s)$ is diagonal, with diagonal $s$ at each infinite place and the identity matrix at each finite place. Write $J_{\mathbb A}$ for the entrywise adelic image of $J$. [Definition of the standard form](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l126-stdform)

### L15 stdForm_mul_self

Multiplying diagonal matrices multiplies their diagonal entries pointwise. At the infinite places the squares are $s_i^2=1$, and at the finite places they are $1^2=1$. Thus $D^2=1$.

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=16#L15)

### L19 stdForm_one

If every sign is $1$, the matrix $D$ is the identity at every place, so $D=1$.

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L19)

### L21 isUnit_stdForm

Since $D^2=1$, the matrix $D$ is invertible with inverse $D$. [The square of the standard form](#l15-stdform_mul_self)

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L21)

### L28 stdForm_conjTranspose

The conjugate transpose of a diagonal matrix conjugates its diagonal entries. The entries $\pm1$ at infinity are real and the entries $1$ at the finite places are also fixed by conjugation, so $D^*=D$.

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L28)

### L30 conjTranspose_map_toAdele

The diagonal embedding $E\hookrightarrow\mathbb A_E$ commutes with conjugation. Applying it entrywise also commutes with interchanging the row and column indices, so $(A_{\mathbb A})^*=(A^*)_{\mathbb A}$.

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=31#L30)

### L33 Space.map_J

Let the framed space $(J,X)$ satisfy $X^*J_{\mathbb A}X=D$. Multiplying this equality on the left by $(X^{-1})^*$ and on the right by $X^{-1}$ yields $J_{\mathbb A}=(X^{-1})^*DX^{-1}$. [The Gram identity of a framed space](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l268-space)

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=34#L33)

### L37 Space.isUnit_J

The formula expresses $J_{\mathbb A}$ as a product of three invertible matrices, so its determinant is a unit in the adele ring. This determinant is the image of $\det J$, and hence $\det J\ne0$. Since $E$ is a field, $J$ is invertible. [Factorization over $\mathbb A$ in the chosen frame](#l33-spacemap_j)

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L37)

### L39 Space.map_J_inv_mul_map_J

The matrix $J$ is invertible over $E$. Applying the adelic embedding entrywise to $J^{-1}J=1$ gives $(J^{-1})_{\mathbb A}J_{\mathbb A}=1$. [Invertibility of the rational Gram matrix](#l37-spaceisunit_j)

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=40#L39)

### L42 Space.map_J_inv

Since $D^{-1}=D$, take the inverse of each of the three factors of $J_{\mathbb A}=(X^{-1})^*DX^{-1}$ in reverse order to get $(J^{-1})_{\mathbb A}=XDX^*$. [The square of the standard form](#l15-stdform_mul_self) · [Factorization in the chosen frame](#l33-spacemap_j)

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=43#L42)

### L46 Space.isHermitian_J

Take the conjugate transpose of $J_{\mathbb A}=(X^{-1})^*DX^{-1}$. The identity $D^*=D$ gives $J_{\mathbb A}$ again. Since conjugate transpose commutes with the entrywise adelic embedding and that embedding is injective, $J^*=J$. [Conjugate transpose of the standard form](#l28-stdform_conjtranspose) · [Compatibility of the adelic embedding with conjugate transpose](#l30-conjtranspose_map_toadele)

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source&end=47#L46)

### L49 Space.conjTranspose_J

The preceding lemma shows that $J$ is Hermitian, which says precisely $J^*=J$. [The rational Gram matrix is Hermitian](#l46-spaceishermitian_j)

[Lean source](/?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceGram.lean&view=source#L49)
