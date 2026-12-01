# Jacobian, injectivity, and neighborhood bounds for the open-cell chart

Write $n=o+1$, $k=\dim X_0$, and $r=k+2o+1$. Let $F=(e_0,\ldots,e_{o-1},z)$ and $F'=(e_0^*,\ldots,e_{o-1}^*,x_{k_0})$, and let $W'$ be the orthogonal complement of the designated vector $x_{k_0}$ in $X_0$. Write $\gamma_Z$ for the frame section. For invertible $Z$, the discriminant is $\mathfrak g(Z)=|\det Z|^2\delta(Z)$ with $\delta(Z)=1-|(Z^{-1})_{oo}|^2$. [Explicit section matrix and open-cell conditions](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean)

### L15 openCellChart

Let $h_\theta$ be the element of the positive definite unitary group obtained from Cayley coordinates supported on row and column $k_0$, and let $h_\eta$ be the element obtained from all Cayley coordinates. Let $u(q)$ and $u(q')$ be frame-fixing unipotent elements. The open-cell chart is

$$
\Phi(Z,\theta,q,\eta,q')=u(q)h_\theta\,\gamma_Z\,(u(q')h_\eta)^{-1}.
$$

On the left the chart uses a single Cayley column. On the right it uses the full coordinates. [Lean source · Combining two stabilizer factors with the open-cell section](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=17#L13)

### L30 chartCoords

Use the blocks $F,F',W'$. For a skew-Hermitian matrix, first take the mixed block $(F')^*SF$ as a complex matrix of order $n$. After extracting this block, the $F\oplus W'$ side supplies the column of $z$ and the unipotent coordinates attached to the $e_a$. The $F'\oplus W'$ side supplies the full positive definite unitary and unipotent coordinates. The internal block on $W'$ is used only on the latter side. Reordering these entries and changing the sign on the right gives real-linear coordinates with the same parameter space as the chart. [Lean source · Extracting the mixed, Cayley, and unipotent blocks](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=34#L27)

### L38 besselTangent

Write $W$ and $D_0$ for the standard columns of $X_0$ and the columns $e_a^*$ respectively. Let $S(c)$ be the skew-Hermitian matrix with real coordinates $c$. Define

$$
\mathcal T(\eta,b,c)
=(W\eta+D_0 b)W^*+(D_0 S(c)-Wb^*)D_0^*.
$$

Here $\eta$ occupies the internal block of $X_0$, $b$ the mixed block between $X_0$ and the dual isotropic space, and $c$ the internal block of that dual space. This real-linear map expresses the positive definite unitary and unipotent tangent parameters as a matrix. For skew-Hermitian $\eta$ the resulting matrix is skew-Hermitian and annihilates every column of $F$. [Lean source · Inserting the three blocks in the tangent matrix](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=41#L36)

### L43 logDerivU_unipotentOf_mul_embedH

Let $\ell(g)=g^*J_1\,dg$ be the logarithmic derivative in skew-Hermitian matrix form. Write $q=(b,c)$ and take $N=J_1\mathcal T(0,b,c)$. The block formulas give $u(q)=I+N+\frac12N^2$ with $N^3=0$. On differentiation in the parameter direction, products of three of these strictly block upper-triangular matrices vanish, so

$$
u(q)^{-1}du(q)=dN+\tfrac12(dN\,N-N\,dN).
$$

The commutator contributes only to the central block. After multiplication by $J_1$ it gives the block $\frac12(b\,db^*-db\,b^*)$. Thus the unipotent parameters of $\ell(u(q))$ are $db$ and $dc$ with the real coordinates of that skew-Hermitian block added to the latter. The product rule for $u(q)h$ gives $\ell(u(q)h)=h^*\ell(u(q))h+\ell(h)$. Because $h$ acts only on $X_0$, the mixed block becomes $db\,h$, the central block is unchanged, and the positive definite unitary block is the Cayley logarithmic derivative of $h$. Together these give $\mathcal T$ evaluated at the three tangent parameters. [Product rule for the logarithmic derivative](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l32-logderivu_mul) · [Lean source · Differentiating the finite exponential and the Cayley factor](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=53#L43)

### L55 exists_symm_eq_chartCoords_skewOfReal

Each diagonal entry of a skew-Hermitian matrix contributes one real coordinate. For a pair of transposed off-diagonal entries, $\mathrm{skewOfReal}$ sends the two real coordinates $(a,b)$ to the complex coordinate $((a-b)+i(a+b))/\sqrt2$ by an area-preserving orthogonal transformation in two real dimensions. The map $\mathrm{chartCoords}$ uses each independent coordinate once. It takes the mixed block $F'{}^*SF$ in complex coordinates and uses the same real coordinates on the remaining skew-Hermitian blocks. The specified Cayley column is split into its real diagonal coordinate and its complex off-diagonal coordinates by the same rule. Permutations and changes of sign preserve Lebesgue measure. Thus the coordinate change is a measure-preserving real-linear isomorphism, and we take its inverse as $e$. [Two-dimensional change of coordinates for skew-Hermitian matrices](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l27-skewofreal "Starts at the first subsection for these definitions or lemmas") · [Lean source · Comparing squared coordinate norms and real dimensions](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=61#L55)

### L67 openCellChart_jacobian

For $Z\in\Omega$ all factors are differentiable. Write $\Phi=L\gamma_Z R^{-1}$ with $L=u(q)h_\theta$ and $R=u(q')h_\eta$. At a fixed point of the parameter space the product and inverse rules give

$$
R^*\ell(\Phi)R=\gamma_Z^*\ell(L)\gamma_Z
+\gamma_Z^*J_1\,d\gamma_Z-\ell(R).
$$

The two stabilizer factors fix $F$, so $\ell(L)$ and $\ell(R)$ annihilate $F$. Use one more invertible change of basis to separate their tangent contributions. Let $\Delta=D(\delta(Z)^{-1/2})$, $Y=Y(Z,Z^*)$, and $Y'=Y(Z^*,Z)$. In the $(F,F',W')$ coordinates take

$$
K=
\begin{pmatrix} Z^{-1}\Delta&Y'\Delta&0\\0&I&0\\0&0&I\end{pmatrix}.
$$

The explicit section formula gives

$$
\gamma_Z K=
\begin{pmatrix}
Y\Delta&(Z^*)^{-1}\Delta&0\\
I&0&0\\
0&0&I
\end{pmatrix}.
$$

Since the image of $K-I$ lies in $F$, we have $K^*\ell(R)K=\ell(R)$. The matrix $\ell(L)$ annihilates $F$, so $(\gamma_Z K)^*\ell(L)(\gamma_Z K)$ retains only the block originally on $F'\oplus W'$ and moves it to $F\oplus W'$. [Action of the section on the original and complementary frames](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l48-sectionmatrix) · [Lean source · The change of basis $K$ separates the two stabilizer tangent blocks](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=95#L71)

Apply $\mathrm{chartCoords}$ to the transformed tangent matrix, beginning with the mixed block $(F')^*(\,\cdot\,)F$. Neither stabilizer contributes to this block. For the section term the block formulas give $KF=FZ^{-1}\Delta$ and $\gamma_Z KF'=F(Z^*)^{-1}\Delta$. Multiply by the corresponding factors on both sides and differentiate $F^*J_1\gamma_Z F=Z$ to obtain

$$
(F')^*K^*\gamma_Z^*J_1(d\gamma_Z)K F
=\Delta Z^{-1}(dZ)Z^{-1}\Delta .
$$

Next read the coordinates on $F\oplus W'$ while reserving the internal block of $W'$ for the other side. Only the left stabilizer parameters $\theta,q$ and possible contributions from $dZ$ occur here. Read all remaining coordinates on $F'\oplus W'$ last, with the right stabilizer tangent term appearing with a minus sign. In this order the derivative is block lower triangular. [Lean source · Differentiate $F^*J_1\gamma_Z F=Z$ to identify the first mixed block](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=114#L105) · [Lean source · Computing the determinant in three blocks](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=104#L96)

Set $a=|\det(Z^{-1}\Delta)|=\mathfrak g(Z)^{-1/2}$. On the mixed block, multiplication on the left by $\Delta Z^{-1}$ and on the right by $Z^{-1}\Delta$ acts on complex matrices of order $n$, with real absolute determinant $a^{4n}$. In each stabilizer block the mixed unipotent parameter is right-multiplied by a unitary matrix, and the central parameter receives only a linear term in the mixed parameter. The determinant therefore has absolute value one in these unipotent directions. The remaining Cayley column and full Cayley derivatives give $\mathrm{cayleyDensity}(1,(\theta,0))$ and $\mathrm{cayleyDensity}(1,\eta)$ respectively. The first density uses the identification for the designated column. [Tangent Jacobian for a Cayley column](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean#l45-abs_det_logderivu_col_eq_cayleydensity) · [Tangent Jacobian for the full Cayley chart](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l128-abs_det_logderivu_cayleychart) · [Lean source · Separating the two Cayley densities from the mixed-block determinant](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=104#L96)

Finally the congruence $S\mapsto(RK)^*S(RK)$ on skew-Hermitian matrices has real Jacobian $|\det(RK)|^{2r}=a^{2r}$. The matrix $R$ preserves the nondegenerate Hermitian form, so $|\det R|=1$, and the first diagonal block of $K$ gives its absolute determinant. Dividing out the congruence Jacobian leaves $a^{4n-2r}=a^{-2(k-1)}=\mathfrak g(Z)^{k-1}$ from the mixed block. Thus the chart Jacobian is the discriminant to the power $k-1$ multiplied by the two Cayley densities. [Jacobian of congruence on skew-Hermitian matrices](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FLogDerivative.lean#l39-abs_det_skew_congruence) · [Lean source · Cancelling the change-of-basis determinant and simplifying the power of the discriminant](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=104#L89)

[Lean source](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=114#L67)

### L117 openCellChart_injOn

Let $g=u(q)h_\theta\gamma_Z(u(q')h_\eta)^{-1}$ be a point in the image of the open-cell chart. Since both stabilizer factors fix $F$, the frame Gram matrix of $g$ recovers $Z$. Put $\Delta=D(\delta(Z)^{-1/2})$. The section formula gives

$$
gFZ^{-1}\Delta-FY\Delta=u(q)h_\theta F',
$$

Here $Y=Y(Z,Z^*)$. The first $o$ columns on the right are $u(q)e_a^*$ because $h_\theta$ fixes these columns. Their $X_0$ components give the mixed unipotent parameter. The skew-Hermitian part of the isotropic row block gives the central parameter, so $q$ is determined. Remove $u(q)$ to read the last column $h_\theta x_{k_0}$. Injectivity of the Cayley column recovers $\theta$, after which $g$ determines the right stabilizer $u(q')h_\eta$. Its block from $X_0$ to $X_0$ is $h_\eta$, so full Cayley injectivity recovers $\eta$. Remove $h_\eta$ and recover $q'$ from the unipotent element's action on the dual columns. All coordinates are therefore uniquely determined by $g$. [Injectivity of the full Cayley chart](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FCompactDualMeasure.lean#l86-cayleychart_injon) · [The designated Cayley column determines its parameters](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean#l34-cayleychart_col_injective) · [Lean source · Recovering the left parameters from the frame and then the right factor](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=131#L116)

### L138 mem_openCell_and_bounds_of_near

Assume $M\ge8n$, $\mathfrak g(Z)\ge M^{-1}$, and $|Z_{ab}|\le M^2$ for all entries. Let $P\ge M^{9n}$ and $\|Z'-Z\|<P^{-6}$. Throughout the open unit ball about $Z$, each entry differs from its center value by less than one, so every entry has absolute value at most $M^3$. Any square submatrix of order $\ell$ has operator norm at most $\ell^2 M^3\le M^5$, so its determinant has absolute value at most $M^{5\ell}\le M^{5n}$. Apply the local Lipschitz estimate for holomorphic functions to the squared leading minor $D_\ell^2$, then use the reverse triangle inequality to obtain

$$
\left||D_\ell(Z')|^2-|D_\ell(Z)|^2\right|
\le 2M^{10n}P^{-6}\le M^{-1}/4 .
$$

Take the full determinant and the leading minor of the preceding order. Their squared absolute values differ by the frame discriminant, so

$$
\mathfrak g(Z')\ge\mathfrak g(Z)-M^{-1}/2\ge\mathfrak g(Z)/2>0.
$$

[Local Lipschitz estimate for a bounded holomorphic function](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l87-norm_sub_le_of_holomorphic_bdd) · [Lean source · Bounding variation of the two squared determinant moduli](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=153#L135)

Thus $Z'$ lies in the open cell. Since $\delta(Z')\le1$ and $\mathfrak g(Z')=|\det Z'|^2\delta(Z')$, we have $|\det Z'|\ge(2M)^{-1/2}\ge M^{-1}$. Also $|\det Z'|\le M^{5n}$, so $\delta(Z')^{-1/2}\le M^{5n+1}\le P$. Each adjugate entry is a signed minor of order at most $n-1$, giving $\|(Z')^{-1}\|\le n^2M^{5(n-1)}M\le P$. The entrywise bound also gives $\|Z'\|\le M^5\le P$. These are the three norm bounds on the neighborhood. [Factorization of the discriminant into a determinant and the corner defect](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l57-gramdiscreal_eq) · [Lean source · Bounds on the inverse and the corner defect from the determinant lower bound](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=163#L154)

[Lean source](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=163#L138)

### L165 euclidean_enorm_sq_eq_sum

The norm in finite-dimensional complex Euclidean space is the square root of the sum of the squared coordinate moduli. Squaring the extended nonnegative norm gives $\|u\|_{\rm e}^2=\sum_i |u_i|_{\rm e}^2$. [Lean source · Expanding the Euclidean norm](/?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean&view=source&end=166#L165)
