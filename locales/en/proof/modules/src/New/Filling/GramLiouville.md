# Bases, discriminants, and relative indices of sublattices

Write $\widehat{\mathcal O}$ for the integral finite adeles and $[a]$ for the generalized index of a finite idele $a$. We choose a primitive lattice basis in a specified subspace and use the Gram determinant of integral columns to bound the index of their image lattice.

### L18 Filling.finAdeleMat

For a rational matrix $M$, apply the embedding $E\hookrightarrow\mathbb A_{E,f}$ entrywise to obtain the finite adelic matrix $M_f$. [Lean source · Use the diagonal embedding entrywise](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=18#L16)

### L20 Filling.finAdeleMat_conjTranspose

The embedding into the finite adeles commutes with conjugation, and transposition only exchanges indices. Thus $(M^*)_f=(M_f)^*$. [Lean source · Commute the diagonal embedding with conjugate transpose](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=20#L20)

### L22 Filling.map_conjTranspose

A complex embedding of a CM field sends its conjugation to complex conjugation. For any $\Phi:E\hookrightarrow\mathbb C$ this gives $\Phi((M^*)_{ij})=\overline{\Phi(M_{ji})}$ entrywise. [Lean source · Complex embedding preserves conjugate transpose](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=22#L22)

### L25 Filling.finAdeleMat_smul

The diagonal embedding at the finite places is a ring homomorphism, so it preserves multiplication entrywise. Thus $(aM)_f=a_f M_f$. [Lean source · Finite adelic image of scalar multiplication](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=26#L24)

### L28 Filling.mul_eq_zero_of_range_le_ker

If the column span of $Y$ is contained in the kernel of $A$, then each column of $AY$ is $A$ applied to a column of $Y$, hence is zero. [Lean source · Apply the kernel condition to the columns](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=29#L28)

### L33 Filling.exists_basis_extend_ker

Suppose $AX$ is invertible and the columns of $X$ lie in the subspace $L$. Put $C=(AX)^{-1}A$, so $CX=I$. Every $v\in L$ has the unique decomposition

$$
v=X(Cv)+(v-XCv),\qquad v-XCv\in L\cap\ker A .
$$

In fact $A(v-XCv)=0$, and if $Xb\in\ker A$ then $AXb=0$ forces $b=0$. Let $Y$ have as its columns a basis of $L\cap\ker A$. Then the columns of $(X,Y)$ form a basis of $L$ and $AY=0$. If $P$ is a left inverse of $Y$, stacking $C$ above $P(I-XC)$ gives a left inverse of $(X,Y)$. [Lean source · Project onto the span of the columns of $X$ and choose a complementary basis](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=40#L31)

### L49 Filling.sublatticeBasis

Assume the base field is stably unramified, $H$ has a left inverse, and $V$ is an $s$-dimensional rational subspace. Choose a rational basis matrix $Y$. Since $Y_f$ and $H$ have left inverses, so does $HY_f$. The adelic lattice preimage lemma gives an invertible matrix $a$ with

$$
\{b:HY_f b\text{ integral}\}=a\widehat{\mathcal O}^{\,s},
\qquad HY_fa\text{ primitive}.
$$

Take $m=Y_fa$ as the lattice basis. Primitivity here means that the column matrix is integral and has an integral left inverse. [Primitive matrices and the preimage of an integral lattice](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l68-exists_preimagelattice_eq_collattice) · [Lean source · Choose a basis attaining primitivity](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=54#L47)

### L58 Filling.sublatticeDisc

For the lattice basis $m$ chosen above, define the sublattice discriminant $d=\sqrt{[\det(m^*m)]}$. This Gram matrix for the standard Hermitian form supplies the finite-place discriminant calculation. [Lean source · Take the square root of the generalized index of the Gram determinant](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=59#L56)

### L64 Filling.sublatticeDisc_mul_index_sq_le

Let $m=Y_fa$ be the basis with $s$ columns just chosen. Suppose the columns of $X$ lie in $V$ and $w$ is an invertible finite adelic matrix. Since $Y$ is a basis, write $X=YB$. Then $X_fw=mA$ for $A=a^{-1}B_fw$. The given index $D$ of the adjusted Gram determinant satisfies

$$
D=[\det((mA)^*(mA))]=d^2[\det A]^2.
$$

Since $D\ne0$, the determinant of $A$ is an idele and $d>0$. [Index of a Gram determinant under a conjugate-transpose basis change](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l49-genindex_det_conj) · [Lean source · Rewrite in the chosen basis with a coefficient matrix](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=75#L64)

By hypothesis $HmA$ is integral. Multiply on the left by an integral left inverse of $Hm$ to see that $A$ is integral. Thus $[\widehat{\mathcal O}^{\,s}:A\widehat{\mathcal O}^{\,s}]=[\det A]$. Let $W$ be the integral column span of $Y_0 Hm$, where $Y_0$ is the given evaluation matrix. The columns of $Y_0 HmA$ lie in the submodule $K$. Hence the surjection $\widehat{\mathcal O}^{\,s}\to W/(K\cap W)$ induced by $Y_0 Hm$ kills $A\widehat{\mathcal O}^{\,s}$ and factors through the quotient by it. Thus $i=[W:K\cap W]$ is finite and $1\le i\le[\det A]$. The Gram index identity now gives $(di)^2\le D$. [Index of an integral column lattice equals the determinant index](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean#l38-submoduleindex_collattice_intvectors) · [Lean source · Bound the relative index using the source column lattice](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=79#L74)

[Lean source](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=79#L64)
