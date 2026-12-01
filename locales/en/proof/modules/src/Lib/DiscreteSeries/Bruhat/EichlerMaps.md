# Eichler transformations and principal minors of frame matrices

### L19 eichlerMap

Let $h(v,w)=v^*Jw$, with vectors $x,u$ and scalar $\varsigma$. The Eichler matrix is $I+xu^*J-(u+\varsigma x)x^*J$, the identity with two outer-product corrections. [Lean source · the defining outer products](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=19#L18)

### L26 eichlerMap_mulVec

On applying the matrix to $v$, the outer product $xu^*J$ gives $h(u,v)x$ and the other term gives $h(x,v)(u+\varsigma x)$. Thus

$$
E(v)=v+h(u,v)x-h(x,v)(u+\varsigma x).
$$

[Lean source · applying the outer products to the vector](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=27#L26)

### L29 exists_unitary_eq_eichlerMap

Suppose $J$ is Hermitian, $h(x,x)=h(u,x)=0$, and $\varsigma+\bar\varsigma=h(u,u)$. Write $a(v)=h(u,v)$ and $b(v)=h(x,v)$. Substitute $E(v)=v+(a(v)-\varsigma b(v))x-b(v)u$ into $h(Ev,Ew)$. Among the terms linear in the corrections, the ones involving $a(v),a(w)$ cancel and leave $-(\varsigma+\bar\varsigma)\overline{b(v)}b(w)$. Pairing the two corrections contributes only $h(u,u)\overline{b(v)}b(w)$. These contributions cancel. Thus $E$ preserves $h$. [Lean source · expansion and Hermitian symmetry](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=32#L29)

Also $b(Ev)=b(v)$ and $a(Ev)=a(v)-h(u,u)b(v)$. Apply the Eichler transformation with parameters $-u,\bar\varsigma$ to this image. Substitution gives $v+(h(u,u)-\varsigma-\bar\varsigma)b(v)x=v$. Interchanging the two parameter pairs gives the identity for the other composition too, proving that the matrix is invertible and $E$ belongs to the unitary group. [Lean source · the inverse with the opposite vector and conjugate scalar](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=32#L30)

### L34 Filling.leadingMinor_frameGram_besselU_mul

Put $Z=T.\operatorname{frameGram}(\gamma)$. Multiplication by $u^{-1},u'$ on the left and right, respectively, gives a new frame matrix $A(u)^*ZA(u')$ with upper unitriangular matrices $A(u),A(u')$ on the frame. Their first $l$ columns are supported in the first $l$ rows. The leading $l$-dimensional block of the product is thus the product of the three leading $l$-dimensional blocks. Each triangular block and its conjugate transpose have determinant $1$, so the leading minor is preserved. [Two-sided translation formula for the frame](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l187-framegram_inv_mul_mul) · [Lean source · restricting to the principal blocks and taking determinants](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=42#L34)

### L44 Filling.frameGram_eq_frameImage

Write $F$ for the columns of the original frame and $\gamma F$ for their transforms under $\gamma$. The $(i,j)$ entry of $F^*J(\gamma F)$ is exactly $h(f_i,\gamma f_j)$, which is the definition of the frame Gram matrix entry. [Lean source · entrywise expansion](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=45#L44)

### L47 Filling.frameGram_inv

For the isometry $\gamma$, use $h(f_i,\gamma^{-1}f_j)=h(\gamma f_i,f_j)=\overline{h(f_j,\gamma f_i)}$. Hence the frame matrix for the inverse is the conjugate transpose of the original matrix. [Lean source · isometry and Hermitian symmetry](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=48#L47)

### L51 exists_mulVec_eq_single_det

Take $y$ to be the last column of $\operatorname{adj}(Z)$. By $Z\operatorname{adj}(Z)=\det(Z)I$, the vector $Zy$ is supported at its last coordinate with value $\det Z$. The last entry of $y$ is the last diagonal cofactor, with positive sign. It is precisely the principal minor obtained by deleting the last row and column. [Lean source · last column of the adjugate and its cofactor](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean&view=source&end=53#L50)
