# One-column coordinates and their Jacobian in the Cayley chart

Fix a coordinate $k_0$ and put it first. For a skew-Hermitian matrix, extract that column together with its diagonal real parameter. The remaining block is still skew-Hermitian. This decomposition is used to compute both the total mass of the compact unitary group and the Jacobian of the column map. [Real coordinate formulas for skew-Hermitian matrices](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSkewCoordinates.lean)

### L14 Haar.val_ne_and_ne_val

Each remaining index belongs to the subtype $\{i:i\ne k_0\}$, so it differs from $k_0$ in either order. [Lean source · reading the inequalities from the subtype](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=14#L13)

### L18 skewColumnEquiv

Send the real matrix $y$ to $(t,w,\eta)$, where $t=y_{k_0k_0}$, $w$ is column $k_0$ of $S(y)$ with the diagonal entry omitted, and $\eta$ is the remaining block of real coordinates. For each pair $y_{ik_0},y_{k_0i}$, taking the real and imaginary parts of $w_i$ is an orthogonal change of real coordinates. The remaining coordinates are permuted. The input can be recovered from the output, so this map and its inverse are real-linear isomorphisms preserving Lebesgue measure. The name `skewColumnEquiv` denotes the direction from $(t,w,\eta)$ back to $y$. [A measure-preserving linear equivalence from Gaussian normalization](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l88-hasgaussianintegralexists_measurepreserving_equiv) · [Lean source · using the sum of coordinate squares and the dimension](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=22#L16)

### L24 skewColumnEquiv_spec

The isomorphism just constructed preserves measure. By definition its inverse recovers from $y$ the designated diagonal coordinate, the skew-Hermitian column, and the remaining block of the real matrix. [Lean source · measure preservation and the inverse formula](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=25#L24)

### L27 skewOfReal_skewColumnEquiv

In coordinates $(t,w,\eta)$ the corresponding skew-Hermitian matrix is

$$
S=
\begin{pmatrix}
it&-w^*\\
w&S(\eta)
\end{pmatrix}.
$$

The inverse coordinate formula gives the upper-left entry and the lower-left column. The skew-Hermitian condition gives the upper-right row. The lower-right block uses the original real coordinate map. [Lean source · expanding the four blocks of the skew-Hermitian matrix](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=30#L27)

### L34 cayleyChart_col_injective

Take $J=I$ and $\eta=0$. For the corresponding Cayley element $g$, the matrix $D=I-S/2$ is nonsingular. The Cayley formula gives $v=(g+I)e_{k_0}/2=D^{-1}e_{k_0}$, so $v$ can be read from column $k_0$ of $g$. Write $Dv=e_{k_0}$ in block form to obtain

$$
v_{\rm rest}=\tfrac12w v_{k_0},\qquad
(1-it/2)v_{k_0}+\tfrac12w^*v_{\rm rest}=1.
$$

Together the two equations rule out $v_{k_0}=0$. First recover the column by $w=2v_{\rm rest}/v_{k_0}$, then use the second equation to recover $t$ uniquely. The column map is therefore injective. [Nonsingularity of the Cayley denominator](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l54-det_cayleydenom_one_ne_zero) · [Lean source · recovering the column coordinates from the inverse matrix](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=40#L32)

### L45 abs_det_logDerivU_col_eq_cayleyDensity

Keep $\eta=0$. Split the skew-Hermitian space into the column-coordinate subspace $E$ and the remaining-block subspace $O$. The full logarithmic derivative of the Cayley chart is $A:S'\mapsto D^{-*}S'D^{-1}$. The desired absolute determinant is that of the block $A_{EE}$ of $A$ from $E$ to $E$. [The logarithmic derivative of the Cayley chart](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l73-logderivu_cayleychart)

The inverse is $A^{-1}(S')=D^*S'D$. For $S'$ supported in the block $O$, the lower-right block of $D^*S'D$ remains the original block because the lower-right block of $D$ is $I$. Hence $(A^{-1})_{OO}=I$. Define $T$ to equal $A$ on $E$ and the identity on $O$. The block-triangular determinant formula gives $\det T=\det A_{EE}$. Now $A^{-1}T$ is the identity on $E$ and its block from $O$ to $O$ is also the identity. Thus $\det(A^{-1}T)=1$, and therefore $\det A_{EE}=\det A$.

Write $N$ for the matrix size. The absolute determinant of the full congruence transformation is $|\det D^{-1}|^{2N}$, the Cayley density for $J=I$. The column coordinates therefore have the same absolute Jacobian. [Absolute determinant of the congruence transformation](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l39-abs_det_skew_congruence) · [Determinant of a block-triangular map](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l50-haardet_eq_mul_of_block_triangular) · [Lean source · evaluating the column Jacobian using the identity block of the inverse congruence](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean&view=source&end=55#L42)
