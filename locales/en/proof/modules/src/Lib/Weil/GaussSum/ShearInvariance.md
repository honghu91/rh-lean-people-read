# Standard row and column data, local Gauss sums, and shears

Let $F$ satisfy the semilocal field conditions, with compact open integer ring $\mathcal O$ and a topologically nilpotent $\varpi$ in that ring. Require $\varpi$ to be invertible in $F$. The main example is a finite product of nonarchimedean local fields, where $\varpi$ is a tuple of uniformizers. Write $\chi_{\rm inv}(x)$ for $\chi(x)^{-1}$ on integral units and zero elsewhere. [Semilocal field and tame character hypotheses](/proof/notes?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean#l47-semilocalfield "Starts at the first subsection for these definitions or lemmas")

### L22 TameLocalChar.invOnUnits_unif_mul_add

For $s\in\mathcal O$, adding $\varpi s$ preserves integrality of $x$. If $x$ is integral, its residue class is unchanged. The inverse tame character, extended by zero at nonunits, depends only on the residue class, so $\chi_{\rm inv}(x+\varpi s)=\chi_{\rm inv}(x)$. If $x$ is nonintegral both sides vanish. [Lean source · The two integrality cases](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=25#L22)

### L27 TameLocalChar.norm_eq_one

An integral unit has residue class of finite order in the unit group of the finite residue ring. By tameness its value under $\chi$ is the character value of that class. A positive integer power is therefore $1$, so its modulus is $1$. [Lean source · The character modulus from the finite residue unit group](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=29#L27)

### L31 TameLocalChar.isLocallyConstant_invOnUnits

The ideal $\varpi\mathcal O$ is an open neighborhood of zero. By L22, $\chi_{\rm inv}$ is constant on every coset of this ideal and hence locally constant at each point. [Proof · Periodicity of the inverse character extended by zero](#l22-tamelocalcharinvonunits_unif_mul_add) · [Lean source · An open ideal supplies the neighborhoods](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=34#L31)

### L36 invOnUnits_mul

Let $x,y\in\mathcal O$. In the commutative ring $\mathcal O$, the product $xy$ is a unit exactly when both $x,y$ are units. In that case use multiplicativity of the inverse character. Otherwise both $\chi_{\rm inv}(xy)$ and $\chi_{\rm inv}(x)\chi_{\rm inv}(y)$ are zero. [Lean source · Units of a product in the integer ring](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=38#L36)

### L46 stdColDatum

Fix a row matrix $s$. For a column matrix $Y$, if $Y$ is integral apply $\chi_{\rm inv}$ to the determinant of the square matrix $sY$. For nonintegral $Y$ the value is zero. Even for integral $Y$, nonvanishing requires $\det(sY)$ to be an integral unit. [Lean source · Standard column data and the integral indicator](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=46#L44)

### L50 stdRowDatum

Stack the fixed rows $s$ and the variable rows $X$ and reorder them by the given bijection to obtain $[s;X]_e$. Apply the standard column datum with fixed matrix the identity. For a square matrix in $\operatorname{GL}_n(\mathcal O)$ the value is $\chi(\det[s;X]_e)^{-1}$. It is zero outside this group. [Lean source · Standard row data from the reordered stack](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=50#L48)

### L54 isPrimitiveMatrix_iff_isIntegralUnit_det

If an integral square matrix $A$ has an integral left inverse $B$, take determinants in $BA=I$ to see that $\det(A)$ is an integral unit. Conversely, for unit determinant $\det(A)$ the adjugate is integral and $\det(A)^{-1}\operatorname{adj}(A)$ is an integral left inverse. Thus primitivity of a square matrix is equivalent to integrality and unit determinant. [Lean source · Determinants and the adjugate construction](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=57#L52)

### L62 Membership.mem.transpose_mem_schwartzBruhat

Matrix transpose is a continuous linear reindexing with continuous inverse, so it preserves local constancy and compact support. If the transformed function is nonzero at a matrix, its transpose is in the nonzero set of the original function and has a left inverse. This is the transformed support condition. [Lean source · Transporting Schwartz–Bruhat conditions through transpose](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=63#L61)

### L65 schwartzBruhat.of_support_primitive

Suppose $\Psi$ is locally constant and each matrix where it is nonzero is primitive. Primitive matrices are integral, so the closure of its nonzero set lies in the compact closed set of integral matrices. The support of $\Psi$ is therefore compact. Primitivity also supplies a left inverse wherever it is nonzero, giving the remaining Schwartz–Bruhat condition. [Lean source · Compact integral matrices and left inverses on the nonzero set](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=67#L65)

### L69 invOnUnits_eq_mul_of_unit

If $t$ is an integral unit, multiplication by $t$ or its integral inverse preserves the integral-unit condition. For an integral unit $x$, the identity $\chi(xt)^{-1}=\chi(x)^{-1}\chi(t)^{-1}$ gives the claim after multiplying by $\chi(t)$. When $x$ is outside the integral units, both sides vanish. [Lean source · Canceling the character of an integral unit](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=70#L69)

### L72 isIntMatrix_of_stdColDatum_ne_zero

Suppose $s$ is integral and the standard column datum is nonzero at $Y$. The integral indicator makes $Y$ integral, hence $sY$ integral. Nonvanishing of the extended inverse character makes $\det(sY)$ a unit. By L54, $sY$ has an integral left inverse. [Proof · The determinant criterion for primitivity](#l54-isprimitivematrix_iff_isintegralunit_det) · [Lean source · Reading off integrality and the unit determinant from nonvanishing](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=74#L72)

### L76 isPrimitiveMatrix_of_stdColDatum_ne_zero

By L72, $Y$ is integral, and $sY$ has an integral left inverse $R$. Composing the left inverse of $sY$ with $s$ the integral matrix $Rs$ with $(Rs)Y=I$, so $Y$ is primitive. [Lean source · Composing the left inverse with the fixed rows](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=78#L76)

### L80 isPartner_stdRowDatum_stdColDatum

Assume $s$ is integral. If the standard row datum is nonzero at $X$, the stacked matrix $[s;X]_e$ is integrally invertible. Take its inverse $k$. Then $X$ is the last row block of $k^{-1}$. If the standard column datum is nonzero at $Y$, L76 makes $Y$ primitive. Integral frame completion writes $Y$ as the first column block of an integrally invertible $k$.

For any integrally invertible $k$, take $X$ and $Y$ to be these two blocks. In $[s;X]_e k$, the last row block of the inverse gives lower blocks $(0,I)$, while the upper-left block is $sY$. Hence $\det([s;X]_e)\det k=\det(sY)$. Since $\det k$ is a unit, the two data have the same nonvanishing condition. When nonzero, the inverse character gives $\Phi_s(X)=\chi(\det k)\Psi_s(Y)$. These are the three conditions for partner data. [Proof · Support and character conditions for partner data](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean#l27-ispartner) · [Lean source · Verifying the row and column relation by determinants](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=86#L80)

### L90 stdColDatum_mem_schwartzBruhat

For integral $s$, the map $Y\mapsto\det(sY)$ is continuous. Its composition with the locally constant $\chi_{\rm inv}$ is locally constant. The integral matrices form a clopen set, so its indicator preserves local constancy. By L76 every nonzero input is primitive. L65 now gives a Schwartz–Bruhat function whose nonzero matrices have left inverses. [Lean source · Local constancy and primitive support](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=93#L90)

### L98 stdRowDatum_mem

Compose the standard column datum for the identity matrix with $X\mapsto[s;X]_e$. This map is continuous, giving local constancy. At a nonzero input, the stacked matrix is integrally invertible, so $X$ is integral and the support is contained in the compact integral matrices. The corresponding column block of the inverse in $\operatorname{GL}_n(\mathcal O)$ gives a right inverse of $X$. Thus the row datum is Schwartz–Bruhat with $X^{\mathsf T}$ left invertible on its nonzero set. [Lean source · A right inverse from the stacked matrix](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=101#L95)

### L107 IntegralFrame

An integral frame consists of three column blocks $(K,I,L)$ and three row blocks $(K',I',L')$. Both assembled matrices have integral entries and they are mutually inverse. The row blocks therefore read off the coordinates corresponding to the column blocks. [Lean source · The frame and its dual row blocks](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=110#L105)

### L115 submatrix_id_mul

Select the rows of $M$ by $f$ and right multiply by $N$. Each resulting entry is the dot product of the chosen original row and a column of $N$. This is the same as selecting rows by $f$ after forming $MN$. [Lean source · Row selection commutes with this matrix multiplication](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=116#L114)

### L123 exists_local_gauss_sum

Let $\psi$ be an additive character of conductor the integer ring, and $\chi$ a tame character, so that its inverse extended by zero descends to a primitive character on the residue ring. Normalize $\operatorname{vol}(\mathcal O)=1$ and put $Q=|\mathcal O/\varpi\mathcal O|$. We evaluate

$$
J(t)=\int_{\mathcal O}\chi_{\rm inv}(x)\psi(tx)\,dx.
$$

If $\varpi t\in\mathcal O$, the integrand depends only on the residue class of $x$. This follows for the multiplicative factor from tameness and for the additive factor from integrality of $\varpi t$ and the conductor of $\psi$. Each residue coset has volume $Q^{-1}$, so $J(t)$ is the rank-one residue-ring Gauss sum times $Q^{-1}$. If the residue parameter $\overline{\varpi t}$ is a unit, this sum is the Gauss sum at parameter $1$ times $\chi(\varpi t)$. At a nonunit it vanishes. The squared modulus at parameter $1$ is $Q$. Dividing that Gauss sum by $Q$ gives a constant $\gamma$ satisfying $|\gamma|^2=Q^{-1}$.

If $\varpi t\notin\mathcal O$, the conductor condition gives an $s\in\mathcal O$ with $\psi(t\varpi s)\ne1$. Translate the integral by $x\mapsto x+\varpi s$. This preserves $\chi_{\rm inv}$ and multiplies the integral by the nontrivial character value, forcing $J(t)=0$. Together, the two cases give $J(t)=\gamma\chi(\varpi t)$ when $\varpi t$ is an integral unit and zero otherwise. [Proof · Residue-ring Gauss sums and their vanishing and modulus](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l73-matrix_gauss_sum) · [Lean source · Integrating over residue classes and translating the nonintegral case](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=145#L118)

### L147 IntegralFrame.blocks_spec

Read integrality of the frame and its inverse block by block. Their product is the identity, so a matching row and column block multiply to the corresponding identity and all other pairings are zero. [Lean source · Block identities of the inverse matrices](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=150#L147)

### L153 IntegralFrame.stdDatum

Given a function $G$ and a matrix $Y$, use the two column blocks to form $(YK\mid YI)$ and apply $G$ if $Y$ is integral. For nonintegral input the value is zero. [Lean source · Frame-coordinate data with the integral indicator](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=154#L152)

### L159 shear_invariant

Let $s$ be integral and take a column $u$ and row $r$ with $su=ru=0$. Put $\Psi_0=\operatorname{stdColDatum}(\chi,s)$ and $\Psi_1(Y)=\Psi_0(Y+urY)$. Suppose both functions belong to $M$ and the functional $\Lambda$ is invariant under precomposition by each $Y\mapsto Y+uzsY$.

For an integral matrix $t$, use the shear $\tau_t(Y)=Y+u(rt)(sY)$. Its inverse is $\tau_{-t}$ since $su=0$. For fixed $\Psi\in M$, average the pullbacks over the normalized Haar measure on integral matrices $t$. This family of functions is locally constant on a compact parameter set, so the average is a finite linear combination. By hypothesis each term has value $\Lambda(\Psi)$ under $\Lambda$, and so does the average. [Proof · Averaging a locally constant family on a compact set](/proof/notes?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean#l37-integral_mem_of_islocallyconstant) · [Lean source · Applying the locally constant averaging formula](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=170#L159)

Fix $Y$. If $\Psi_0$ vanishes on the whole fiber $Y+u\rho$, both averages are zero. Otherwise choose $\rho$ with nonzero value at $Y_0=Y+u\rho$. By L72, $Y_0$ is integral and $Q=sY_0=sY$ has an integral left inverse. The matrix $Q$ is square, so $Q^{-1}$ is integral. Put $t_0=Y_0Q^{-1}$. Then $t_0$ is integral and $rt_0(sY)=rY_0=rY$. The identity $ru=0$ also gives $r\tau_t(Y)=rY$. Therefore

$$
\Psi_1(\tau_t(Y))=\Psi_0(\tau_{t+t_0}(Y)).
$$

The Haar average of the additive group of integral matrices is invariant under $t\mapsto t+t_0$, so the two averages agree pointwise. Apply $\Lambda$ to obtain $\Lambda(\Psi_1)=\Lambda(\Psi_0)$. [Lean source · An integral translation preserving Haar measure in each nonzero fiber](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=174#L171)

[Lean source](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=174#L159)
