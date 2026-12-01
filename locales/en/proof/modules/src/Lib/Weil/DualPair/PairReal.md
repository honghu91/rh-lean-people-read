# Real dual-pair actions, polynomial substitution, and adelic factorization

Write $s,s'$ for the source and target signatures and $n,n'$ for their dimensions. At the archimedean place $w$, the source unitary element $x_w$ and target unitary element $y_w$ act on the matrix $Z$ by $Z\mapsto y_wZx_w^{-1}$. [Real dual-pair action on matrices](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l67-pairhom)

### L24 PairFock

The sign at position $(i,j)$ of a Hom matrix is $s'_i s_j$. Repeat these signs at every archimedean place and take the Fock space on the indices $(w,i,j)$. [Lean source · Repeating the Hom signatures at all archimedean places](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=24#L23)

### L30 pairHomInf

At each archimedean place use the real dual-pair action of $(x_w,y_w)$, then put the operators on the diagonal blocks of one matrix. Every local action is a group homomorphism and the block diagonal embedding preserves multiplication, so their composite is a homomorphism. [Block diagonal embedding of the signed unitary groups](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l185-blocku) · [Lean source · Composing the dual-pair actions over the archimedean places](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=31#L28)

### L35 realPairWeil

For integer weight families $\gamma_w,\gamma'_w$, define

$$
\Omega_{\gamma,\gamma'}(x,y)
=\left(\prod_w(\det y_w)^{\gamma_w}(\det x_w)^{-\gamma'_w}\right)
\omega_0\big(\operatorname{pairHomInf}(x,y)\big).
$$

The integer powers of the determinants are scalar characters and commute with the Weil operators. Thus the twist remains a group representation. [Lean source · Twisting the representation by the archimedean determinant characters](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=37#L33)

### L39 continuous_realPairWeil

Evaluation at each archimedean place, inversion, Kronecker product, and finite block concatenation are continuous, so $\operatorname{pairHomInf}$ is continuous. Apply joint continuity of the Weil action and multiply by the continuous integer powers of the nonzero determinants. Thus $(x,y,v)\mapsto\Omega_{\gamma,\gamma'}(x,y)v$ is continuous. [Lean source · Continuity of the matrix action, Weil operators, and scalar characters](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=43#L39)

### L47 det_eq_prod_principalMinor

The matrix $u$ commutes with the sign matrix, so its entries between coordinates of unlike sign vanish. Ordering by sign gives a block diagonal matrix, with determinant the product of the positive and negative principal minors. An empty block has determinant $1$. [Lean source · Block determinant for the sign decomposition](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=49#L47)

### L54 realPairWeil_polyVector

Suppose each $x_w,y_w$ is block diagonal for its signature. These blocks are ordinary unitary matrices, so the induced matrix $M=\operatorname{pairHomInf}(x,y)$ preserves the Euclidean norm and the signs. Thus $M$ preserves the Gaussian. Change variables in the Weil integral and use the vacuum reproducing identity to write $\omega_0(M)v_P$ as $\Delta_0(M)v_P(M^{-1}\cdot)$.

For a variable $X_{w,a,b}$ with $s'_a=s_b$, the holomorphic coordinate takes the conjugate. The unitary identity $\overline{(M^{-1})_{(a,b),(i,j)}}=M_{(i,j),(a,b)}$ gives the substitution $\sum_{i,j}(y_w)_{ia}(x_w^{-1})_{bj}X_{w,i,j}$. If $s'_a\ne s_b$, the holomorphic coordinate uses the original value, giving $\sum_{i,j}(y_w^{-1})_{ai}(x_w)_{jb}X_{w,i,j}$. Substitute these linear forms for all variables to get the polynomial $Q$. The Gaussian factor is preserved. [Holomorphic coordinates by sign](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l40-holcoord_eq) · [Lean source · Changing variables by the inverse compact group action and identifying the substitutions](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=75#L54)

Let $n_\sigma=\#\{j:s_j=\sigma\}$ and $n'_\sigma=\#\{i:s'_i=\sigma\}$, and write $D_\sigma$ for the determinant on the sign block. The negative Hom coordinates pair a target sign $\sigma$ with source sign $-\sigma$. The corresponding matrix block is $y_{w,\sigma}\otimes(x_{w,-\sigma}^{-1})^{\mathsf T}$ and has determinant $D_\sigma(y_w)^{n_{-\sigma}}D_{-\sigma}(x_w)^{-n'_\sigma}$. The determinants have modulus one, so conjugation in $\Delta_0$ negates the exponents. Including the character in L35 gives

$$
\Omega_{\gamma,\gamma'}(x,y)v_P
=\left(\prod_{w,\sigma}D_\sigma(y_w)^{\gamma_w-n_{-\sigma}}\,
D_\sigma(x_w)^{n'_{-\sigma}-\gamma'_w}\right)v_Q.
$$

[Principal minors of a Kronecker product](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l151-principalminor_kronecker_one) · [Lean source · Decomposing the negative-coordinate multiplier into sign block determinants](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=75#L63)

### L88 pairThetaKer

Take the adelic dual-pair representation $\omega_{a,b}$ with its characters and the theta functional $\theta$ of the Hom space. The action of the product group is continuous and the theta functional is invariant under rational points. These operations and properties constitute the theta kernel datum. [Invariance under rational points of the dual pair](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l173-pairweil_of_mem_gamma) · [Lean source · Constructing the kernel from the Weil operators and theta functional](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=89#L86)

### L97 pairWeil_integrated

Suppose $a,b$ have archimedean weights $\gamma,\gamma'$, and $I(v,f)$ is the result of integration against real Fock vector $v$ on adelic datum $f$. The archimedean and finite factorization of the Weil action sends the real factor to $\omega_0(\operatorname{pairHomInf}(x,y))v$ for a purely archimedean group element and keeps the second argument unchanged. The two characters there are the determinant powers in L35, giving

$$
\omega_{a,b}((x,1),(y,1)) I(v,f)= I(\Omega_{\gamma,\gamma'}(x,y)v,f).
$$

[Factorization of the Weil action with archimedean integration](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l91-spaceomega_integrated) · [Lean source · Evaluating the characters and Weil operator on the archimedean factor](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=99#L94)

### L101 pairWeil_integrated_fin

For a purely finite group element $(k,k')$, the real Weil operator is the identity. The finite Weil operator and scalar characters act on $f$. Hence $\omega_{a,b}(k,k')I(v,f)=I(v,\omega_{a,b}(k,k')f)$. [Lean source · Moving the finite action to the second argument of integration](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=102#L101)

### L106 pairWeil_integrated_right

When the source archimedean group element is $1$, the source factor is $b(\det1)^{-1}=1$. The only weight needed is $\gamma$ for the target character $a$, giving $\omega_{a,b}(1,(h,1))I(v,f)=I(\Omega_{\gamma,0}(1,h)v,f)$. [Lean source · Restricting to the archimedean action of the second group](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=107#L106)

### L109 pairWeil_integrated_all

Factor a general adelic pair into a purely archimedean pair and a purely finite pair. The representation law composes their operators, and L97 and L101 move them to the respective arguments of the integral. This gives

$$
\omega_{a,b}((x,k),(y,k'))I(v,f)
=I(\Omega_{\gamma,\gamma'}(x,y)v,\omega_{a,b}(k,k')f).
$$

[Lean source · Composing the purely archimedean and purely finite formulas](/?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean&view=source&end=112#L109)
