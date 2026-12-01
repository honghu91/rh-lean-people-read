# Cartan embeddings for a Weyl lattice and its dual

The ordinary Cartan matrix records, row by row, the coordinates of products of standard basis polynomials in the basis for the summed weight. Composing in the second tensor factor with the duality from complementary minors gives an integral isometric embedding into the tensor product. [Proof for the ordinary Cartan map](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l109-polyrepcomulmatrix_isometry_and_equivariant) · [Integral duality isometry](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l102-exists_dual_isometry)

### L15 mixedWeight

Let $m=|n|$. For each index $\tau$, put $\kappa_-^\vee(\tau,h)=\kappa_-(\tau,m-h)$, using truncated subtraction in the natural numbers. The mixed shape is $\ell=\kappa_+ + \kappa_-^\vee$. For the heights $0<h<m$ used for columns, the reflection sends a column height to its complementary height. [Lean source · definition](/?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean&view=source&end=15#L13)

### L20 PolyRep.MixedCartanEmbedding

The structure records an integer matrix $M$ from $\Delta_\ell$ to $\Delta_{\kappa_+}\otimes\Delta_{\kappa_-}$, the existence of an integral left inverse, and the Gram identity $M^{\mathsf T}(G_{\kappa_+}\otimes G_{\kappa_-})M=G_\ell$. Over any field of characteristic zero it must send the evaluation vector at the identity to $e_{\kappa_+}(I)\otimes e_{\kappa_-}(w_0)$, where $w_0$ is the reversal permutation. The equivariance identity is

$$
(S_{\kappa_+}(g)\otimes S_{\kappa_-}(g^{-\mathsf T}))M
=\left(\prod_\tau \det(g_\tau)^{-d_\tau}\right)M S_\ell(g),
\qquad d_\tau=\sum_{0<h<m}\kappa_-(\tau,h).
$$

[Lean source · definition](/?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean&view=source&end=29#L17)

### L34 nonempty_mixedCartanEmbedding

Let $C$ be the ordinary Cartan map for the shapes $\kappa_+,\kappa_-^\vee$, and let $J:\Delta_{\kappa_-^\vee}\to\Delta_{\kappa_-}$ be the integral duality isometry. Set $M=(I\otimes J)C$. If $D$ is an integral left inverse of $C$, then $D(I\otimes J^{-1})$ is an integral left inverse of $M$. Likewise, $J^{\mathsf T}G_{\kappa_-}J=G_{\kappa_-^\vee}$ and the Gram identity for $C$ imply the Gram identity for $M$. [Integral left inverse for the ordinary Cartan map](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l119-polyrephasleftinv_comulmatrix)

The map $C$ sends $e_\ell(I)$ to a tensor product of evaluation vectors at the identity, and $J$ sends the second factor to the evaluation vector at the reversal permutation matrix. Equivariance of the ordinary Cartan map moves $S_\ell(g)$ to the two tensor factors. Using $S_{\kappa_-}(g^{-\mathsf T})J=(\prod_\tau\det(g_\tau)^{-d_\tau})J S_{\kappa_-^\vee}(g)$ now gives the required twisted equivariance. These matrices over the target field are obtained by base change from the integral matrices. [Lean source · construction](/?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean&view=source&end=43#L31)

### L47 mixedCartan

Choose an embedding from the nonempty type in L34. Its matrix and all its properties are retained as fields of the structure. [Lean source · definition](/?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean&view=source&end=47#L45)
