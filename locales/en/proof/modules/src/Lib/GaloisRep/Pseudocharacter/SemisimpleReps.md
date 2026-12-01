# Semisimple matrix algebras, traces, and restriction

### L20 PiMat

PiMat is the finite product $\prod_i M_{d_i}(k)$. Its $i$th factor consists of square matrices indexed by $\operatorname{Fin}(d_i)$. [Lean source · Product of matrix rings](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source#L20)

### L24 blockDiagonalAlgHom

Map a family of matrices to its block-diagonal matrix, with blocks indexed by the factors. Blockwise calculation shows that this preserves addition, multiplication, and the identity. A constant scalar in the source goes to the same scalar times the full identity matrix. Thus this is an $R$-algebra homomorphism. [Lean source · The block-diagonal algebra homomorphism](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=26#L24)

### L30 piMatrixUnit

The element $\mathrm{piMatrixUnit}(i,a,b)$ has value $1$ at entry $(a,b)$ of factor $i$ and zero elsewhere. When the row and column indices are omitted, use $a=b=0$. [Lean source · A matrix unit in one factor](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source#L30)

### L32 sum_piMatrixUnit

In factor $i$, all the matrix units from other factors project to zero, and $\sum_a E_{aa}$ is the identity matrix in this factor. The sum is therefore the identity of the product. [Lean source · Summing the diagonal matrix units](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=33#L32)

### L38 trace_of_idempotent

View the idempotent matrix $p$ as a linear map. It projects onto its image. The trace of a projection equals the dimension of its image, and the trace agrees with that of its matrix. Hence $\operatorname{tr}p=\operatorname{rank}p$ in $k$. Characteristic zero makes the natural-number map into $k$ injective, so trace zero is equivalent to rank zero, and thus to $p=0$. [Lean source · The trace and rank of an idempotent](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=39#L38)

### L44 isIdempotentElem_map_piMatrixUnit

The matrix unit $E^i_{00}$ squares to itself. An algebra homomorphism preserves multiplication, giving the idempotence of its image by IsIdempotentElem.map. [Lean source · Idempotence is preserved by algebra maps](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=45#L44)

### L48 IsTraceNondeg.of_span_piMat

Suppose $s(G)$ spans the product algebra and $f'(s(g))=r(g)$. Let $x$ lie in the span of $r(G)$ with $\operatorname{tr}(x r(g))=0$ for every $g$. The image of $f'$ contains this span, so write $x=f'(a)$. Semisimplicity gives an idempotent $c$ such that $a,c$ generate the same left ideal, so $c=ba$ and $a=dc$ for some multipliers. The spanning hypothesis extends the trace equalities to $\operatorname{tr}(x f'(z))=0$ for every product-algebra element. At $z=b$, cyclicity gives $\operatorname{tr}(f'(c))=\operatorname{tr}(x f'(b))=0$. The idempotent $f'(c)$ is therefore zero, and $a=dc$ gives $x=0$. [Trace and rank of an idempotent](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l38-trace_of_idempotent) · [Lean source · Passing from the trace annihilator to the zero matrix](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=53#L48)

### L55 exists_rep_of_trace

Suppose $s(G)$ spans the product matrix algebra. Let $\tau$ be a cyclic linear form with $\tau(1)=|n|$ whose values $\tau(E^i_{00})$ are images of natural numbers. Write $\tau(E^i_{00})=m_i$ with $m_i\in\mathbb N$. Apply $\tau(ab)=\tau(ba)$ to $E^i_{a0},E^i_{0b}$. It gives $\tau(E^i_{ab})$ equal to $m_i$ when $a=b$ and zero otherwise. Matrix units are a basis, so $\tau=\sum_i m_i\operatorname{tr}_i$. Take the block-diagonal algebra map with $m_i$ copies of block $i$. The trace of the identity and characteristic zero give total dimension $\sum_i m_i d_i$ equal to $|n|$, so reindex by $n$. Compose with $s$. A group element and its inverse map to inverse matrices, yielding the representation. Its trace is the value of $\tau$ on $s(G)$, and the preceding lemma gives the nondegenerate trace pairing. [A spanning matrix algebra gives trace nondegeneracy](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l48-istracenondegof_span_pimat) · [Lean source · Constructing a representation from a cyclic trace form](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=64#L55)

### L68 intertwiner

For matrices $U_i$, define the intertwiner as $\sum_i\sum_a f(E^i_{a0})U_i f'(E^i_{0a})$. [Lean source · Matrix-unit formula for the intertwiner](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=69#L68)

### L75 intertwiner_mul_piMatrixUnit

Use matrix-unit multiplication $E^j_{uv}E^i_{ab}=\delta_{ij}\delta_{va}E^i_{ub}$, with zero for unmatched indices. Right multiplication by $f'(E^i_{ab})$ keeps only the summand in block $i$ of index $a$, giving $f(E^i_{a0})U_i f'(E^i_{0b})$. Left multiplication by $f(E^i_{ab})$ keeps the term in block $i$ of index $b$ and gives the same result. [Lean source · Multiplication on either side by a matrix unit](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=79#L75)

### L81 mul_intertwiner

Expand an arbitrary $z$ in the matrix-unit basis of the product. The two sides are $k$-linear in $z$, and the matrix-unit identity proves equality on each basis element, hence on $z$. [Lean source · Extending the intertwining relation by linearity](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=83#L81)

### L85 exists_piMat_retract

Write $A_i=f(E^i_{00}),B_i=f'(E^i_{00})$. The rank inequality gives an injection $J_i\colon\operatorname{im}B_i\to\operatorname{im}A_i$. By projectivity of vector spaces, lift $J_i$ along $A_i\colon k^N\twoheadrightarrow\operatorname{im}A_i$ to $U_i\colon\operatorname{im}B_i\to k^N$. Choose a linear left inverse $L_i\colon k^N\to\operatorname{im}B_i$ for the inclusion of $J_i$ into $k^N$. Construct $P$ by intertwining with $U_iB_i$ and $Q$ by exchanging $f,f'$ and intertwining with $L_i$ followed by inclusion into $k^n$. The general intertwiner identity gives the required relation for $P$.

In each summand of $QP$, use the matrix-unit intertwiner identity to replace $Q f(E^i_{a0})$ by $f'(E^i_{a0})L_i A_i$. Use $A_i U_i=J_i$ and $L_iJ_i=1$. The operator $B_i$ is the identity on the image of $f'(E^i_{0a})$, so the term reduces to $f'(E^i_{aa})$. Summing over $i,a$ gives $QP=1$ by the sum of diagonal matrix units. [Lean source · Computing the product of the two intertwiners](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=94#L85)

### L100 HasSemiprimeSpan

HasSemiprimeSpan requires that for every $x$ in the $k$-linear span of $\rho(G)$, the equalities $x\rho(g)x=0$ for all $g$ imply $x=0$. [Lean source · The semiprime-span condition](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source#L100)

### L105 exists_wedderburn

Let $A$ be the $k$-subalgebra generated by $\rho(f(H))$. The image contains the identity and is closed under multiplication, so its linear span is the underlying subspace of $A$. Since it lies in $B$, the subalgebra is finite-dimensional. Normality of $f(H)$ makes conjugation by each $\rho(g)$ and its inverse preserve $A$.

If the Jacobson radical $J$ of $A$ is nonzero, finite-dimensionality gives a minimal nonzero left ideal $L$ contained in $J$. Nakayama gives $JL\subsetneq L$, so minimality of $L$ implies $JL=0$. For $x\in L$, conjugation preserves the radical, so $\rho(g)^{-1}x\rho(g)\in J$ and $\rho(g)^{-1}x\rho(g)x=0$. Multiply on the left by $\rho(g)$, giving $x\rho(g)x=0$ for every $g$. Since $x$ lies in the span of $\rho(G)$, the semiprime-span condition gives $x=0$, contrary to the nonzero ideal $L$.

A finite-dimensional algebra with zero Jacobson radical is semisimple. Over the algebraically closed field $k$, Artin–Wedderburn identifies $A$ with a finite product of matrix algebras of nonzero block sizes. Regard $\rho\circ f$ as taking values in $A$ and transport it through the isomorphism to obtain $s$, whose image spans the product. Compose the inverse isomorphism with $A\hookrightarrow B$ to obtain the injective algebra map $F$. Each nonzero matrix unit $E^i_{00}$ has nonzero image, and $F(s(g))=\rho(f(g))$. [Lean source · The semisimple matrix decomposition](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=122#L105)

### L127 IsTraceNondeg.hasSemiprimeSpan

Let $x$ lie in the span of $r(G)$ with $x r(g)x=0$ for all $g$. Then $(x r(g))^2=0$, so nilpotence gives $\operatorname{tr}(x r(g))=0$. The nondegenerate trace pairing gives $x=0$. [Lean source · Trace zero for the square-zero matrices](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=129#L127)

### L134 IsTraceNondeg.comp

Over an algebraically closed field of characteristic zero, suppose the trace pairing of the matrix representation $r$ is nondegenerate and $f(H)$ is normal. The image span is semiprime. The Wedderburn decomposition writes $r\circ f$ as $F\circ s$, with $s(H)$ spanning a finite product of matrix algebras. Apply the trace nondegeneracy lemma to that factorization. [Matrix-algebra decomposition for a normal restriction](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l105-exists_wedderburn) · [Trace nondegeneracy from the product algebra](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l48-istracenondegof_span_pimat) · [Lean source · Trace nondegeneracy on the normal restriction](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=137#L134)

### L144 IsTraceNondeg.exists_conj_of_trace_eq

Let $k$ be algebraically closed of characteristic zero and $B$ finite-dimensional. Suppose $r$ has nondegenerate trace pairing, $\rho$ has semiprime span, and $r(g)$ and $\phi(\rho(g))$ have equal traces for every element. In $M_n(k)\times B$ take the paired group image $(r(g),\rho(g))$. Its span projects to the two spans. Each projection satisfies the semiprime condition, so the paired span does as well. Apply the Wedderburn decomposition with the identity group map to obtain a common product matrix algebra, a spanning group image $s$, and matrix-algebra maps $f_1,f_2$ that take $s(g)$ to $r(g)$ and $\phi(\rho(g))$ respectively.

The traces agree on $s(g)$ and hence on the entire product by linearity. For each $E^i_{00}$ the two images are idempotents, so characteristic zero converts equal traces into equal ranks. The intertwiner lemma gives $P,Q$ with $QP=1$ and $f_1(z)P=Pf_2(z)$ for every product-algebra element $z$. Since $P,Q$ are square matrices of the same finite size, $PQ=1$ as well, so $P$ is invertible. Setting $z=s(g)$ gives conjugacy of the representations. [Intertwiners from the comparison of ranks](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l85-exists_pimat_retract) · [Lean source · From equal trace to conjugacy](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=153#L144)

### L159 IsTraceNondeg.continuous_of_trace

In the finite-dimensional space $V=\operatorname{span}_k r(G)$, set $\lambda_a(x)=\operatorname{tr}(x r(a))$. Trace nondegeneracy says the intersection of the kernels of the $\lambda_a$ is zero, hence contained in the kernel of every coordinate functional. The finite-dimensional span criterion therefore writes the restriction of each matrix coordinate to $V$ as a finite linear combination of the $\lambda_a$. At $x=r(g)$ we have $\lambda_a(r(g))=\operatorname{tr}(r(ga))$, which is continuous by right translation and continuity of the given trace. Linear combinations give continuity of every matrix entry and hence of the matrix-valued map. The induced topology gives continuity of the representation $r$. [Lean source · Recovering continuity from the trace](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=165#L159)
