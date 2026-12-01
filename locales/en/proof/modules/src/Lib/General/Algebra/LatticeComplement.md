# Primitive bases of finite adelic lattices and discriminants of orthogonal complements

Let $R\subset A$ be a compact open integral subring of an adele ring. The main example is $R=\widehat{\mathcal O}_E\subset\mathbb A_{E,f}=A$. Write $[a]$ for the generalized index of a scalar. For invertible $a$, this is the reciprocal of the factor by which multiplication by $a$ scales additive Haar measure. An integral column matrix is primitive if it has an integral left inverse. [Measure definition of generalized index](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l72-genindex "Starts at the first subsection for these definitions or lemmas") · [Preimage lattices and integral column lattices](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l94-denomindex "Starts at the first subsection for these definitions or lemmas")

The generalized index in a discriminant can also be expressed through a lattice quotient cardinality or as the pushforward factor for Haar measure. [Proof notes · Haar modulus and relative index](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean) · [Proof notes · Change of variables for adelic matrices](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean)

### L13 isAdelic_Ô

For a CM number field containing a primitive $5040$th root of unity, the integral finite adeles form a compact open subring stable under conjugation by the local integrality conditions. The finite adeles and this subring form a valuation pair. The roots of unity lemma provides integral elements $i,\tau$ with $i^2=-1$, $\bar i=-i$ and $\tau+\bar\tau=1$. Embed them diagonally and take an integral finite adele unit $u$ with $\bar u u=-1$. These give the remaining conditions for the adelic structure. [Lemma · The valuation pair of integral adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l27-isvaluationpair_ohat) · [Lemma · Obtain $i,\tau$ from roots of unity](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [Lemma · Integral adele unit of norm $-1$](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l180-weilnormnegone "Starts at the first subsection for these definitions or lemmas") · [Lean source · Assemble the adelic structure](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=16#L13)

### L22 genIndex_algebraMap

Let $x\in E$. If $x\ne0$, its finite diagonal image is a principal idele. The product formula for local absolute values gives the finite idele absolute value $|\operatorname{Nm}_{E/\mathbb Q}(x)|^{-1}$. The generalized index is its reciprocal, so $[x_f]=|\operatorname{Nm}(x)|$. If $x=0$, the generalized index and the field norm both vanish. [Lemma · Principal idele absolute value and generalized index](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l38-finideleabs_principalidele "Starts at the first subsection for these definitions or lemmas") · [Lean source · Treat zero and apply the product formula](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=24#L22)

### L26 genIndex_natCast

For a CM field with $f$ infinite places we have $[E:\mathbb Q]=2f$. A natural number $m$ has image $m$ under every embedding, giving $\operatorname{Nm}_{E/\mathbb Q}(m)=m^{2f}$. Substitution in the preceding identity gives $[m_f]=(m^f)^2$. [Lean source · Substitute the field norm of a natural number](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=29#L26)

### L31 Filling.submoduleIndex_dvd_of_le

Let $P$ be a linear map of modules over the integral ring with $D\subseteq P^{-1}(K)$ and $K'\subseteq P(M)+K$. Then $M/(M\cap D)$ surjects onto $(P(M)+K)/K$, and $K'/(K'\cap K)$ injects into $(P(M)+K)/K$. If the first quotient is finite, the order of its homomorphic image divides its order, and the order of the subgroup divides the image order by Lagrange's theorem. Thus $[K':K'\cap K]\mid[M:M\cap D]$. If the first quotient is infinite, the right side is zero by convention and the divisibility holds as well. [Lean source · Interpret the two relative indices as quotient orders](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=36#L31)

### L38 ne_zero_and_le_of_dvd

For natural numbers with $b\ne0$ and $a\mid b$, write $b=a d$. A nonzero product gives $a,d$ nonzero, hence $d\ge1$ and $a\le b$. [Lean source · Bound a divisor by its nonzero multiple](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=39#L38)

### L49 genIndex_det_conj

Multiplicativity of the determinant gives

$$
\det(J^* HJ)=\overline{\det J}\,\det H\,\det J.
$$

Multiplicativity and conjugation invariance of the generalized index give $[\det(J^*HJ)]=[\det H][\det J]^2$. The index is defined on nonunits too, so this holds for singular matrices. [Lean source · Expand the determinant and use multiplicativity of the index](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=51#L48)

### L53 genIndex_det_conj_of_isIntMatrix

Suppose $n$ and $l$ are integral matrices inverse to one another, so $n\in\mathrm{GL}(R)$. Both directions preserve the integral vector lattice, giving $[\det n]=1$. Substitute $n$ for $J$ in the preceding identity to obtain $[\det(n^*Hn)]=[\det H]$. [An integral invertible change of basis has generalized index one](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l92-genindex_det_eq_one) · [Lean source · Substitute the integral change of basis into the Gram determinant](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=58#L53)

### L60 exists_isPrimitiveMatrix_mul_fromBlocks

Suppose $m$ has a left inverse and split the column indices of $m$ into two blocks. Give weights $0,1$ to the two blocks and apply the Hermite primitive basis lemma for a valuation pair. It gives an invertible block upper triangular $B$ for which $mB$ is primitive. Invertibility of $B$ and the zero lower-left block imply that both diagonal blocks are invertible. Thus $B=\begin{pmatrix}a&z\\0&e\end{pmatrix}$ with $a,e$ invertible. This change of basis preserves the span of the first block of columns. [Lemma · Make the matrix primitive by a triangular change with column weights](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean source · Split the two diagonal blocks of the change of basis](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=64#L60)

### L68 exists_preimageLattice_eq_colLattice

If $m$ is left invertible, choose an invertible $a$ so that $ma$ is primitive, and take an integral left inverse $r$ of that product. If $mv$ is integral then $a^{-1}v=r(mv)$ is integral, so $v\in aR^s$. Conversely, if $v=aw$ with $w$ integral then $mv=(ma)w$ is integral. Thus the integral lattice preimage of $m$ is exactly $aR^s$, with $ma$ also primitive. [Lean source · Use the integral left inverse to prove both inclusions](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=71#L66)

### L76 Filling.jacobi_perp_discriminant

Let $J$ be a Hermitian matrix invertible over the integral ring with integral inverse, $F$ an integral column matrix and $n$ a primitive column matrix. Assume $F^*Jn=0$ and that the two column counts add up to the ambient dimension. For an additional matrix $p$ of $\ell$ columns and an invertible scalar $c$, put

$$
\mathcal M=(F\mid p)^*J(F\mid p)+
\begin{pmatrix}0&0\\0&c I_{\ell}\end{pmatrix}.
$$

Assume $F$ is left invertible or $[\det\mathcal M]\ne0$. The latter makes $\mathcal M$ invertible. Its first block of columns is $(F\mid p)^*JF$. Multiplying on the left by $\mathcal M^{-1}$ and projecting to the first block of coordinates gives a left inverse to $F$. Since $F$ has a left inverse in either case, choose $a$ with $Fa$ primitive and the integral lattice preimage of $F$ equal to $aR^s$, where $s$ is the number of columns of $F$. Integrality of $F$ gives $R^s\subseteq aR^s$. Write $i=[aR^s:R^s]$, so $i=[\det a]^{-1}$. [Lean source · Obtain a left inverse using the bordered matrix, then take a primitive basis](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=91#L73)

Take integral left inverses $r$ for $Fa$ and $l$ for $n$. Set $P=(Fa)^*J$ and $Q=J^{-1}r^*$. Then $PQ=I$ and $Pn=0$, giving

$$
\begin{pmatrix}P\\l-lQP\end{pmatrix}(Q\mid n)=I.
$$

The column counts are complementary, so $W=(Q\mid n)$ is square. Its integral left inverse is also a right inverse, and $W\in\mathrm{GL}(R)$. Moreover $W^*JFa=\binom{I}{0}$. If $n^*Ju=0$ then $W^*Ju$ has only its first block of coordinates. Thus $u=Fa(Q^*Ju)$. This proves that the orthogonal complement of $n$ is contained in the column space of $F$. [Lean source · Build a unimodular basis and express the orthogonal complement](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=97#L91)

To compute the discriminant, compare two block eliminations of the same determinant. Consider the matrix

$$
\mathcal B=
\begin{pmatrix}
J^{-1}&Fa&p\\
(Fa)^*&0&0\\
p^*&0&-c I_\ell
\end{pmatrix}.
$$

Eliminate $J^{-1}$ first to get $[\det\mathcal B]=[\det a]^2[\det\mathcal M]$. Indeed $[\det J^{-1}]=1$ and the remaining block is $-\mathcal M$ after the change of basis by $a$ on its first block. Eliminating $-cI_\ell$ first gives

$$
[\det\mathcal B]=[c]^\ell\left[\det
\begin{pmatrix}J^{-1}+c^{-1}pp^*&Fa\\ (Fa)^*&0\end{pmatrix}\right].
$$

In the latter matrix change the first block of coordinates by the integral invertible matrix $JW$. Its new upper-left block is $W^*(J+c^{-1}Jpp^*J)W$ and its off-diagonal block is $\binom{I}{0}$. Expanding along this identity block leaves the determinant of $n^*(J+c^{-1}Jpp^*J)n$ up to a sign of generalized index $1$. Comparing the two expressions and substituting $i=[\det a]^{-1}$ yields

$$
[\det(n^*(J+c^{-1}Jpp^*J)n)]\, i^2 [c]^\ell=[\det\mathcal M].
$$

[Lean source · Compare the bordered determinant and the corrected complement determinant after integral change of basis](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=102#L93)

[Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean&view=source&end=102#L76)
