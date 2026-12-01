# Relative length, relation modules, and Fitting ideals

### L25 DVR

The discrete valuation ring structure combines the integral domain condition with IsDiscreteValuationRing. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L25)

### L28 QuotSpan

Define QuotSpan $a$ as the quotient ring $O/(a)$ by the principal ideal $(a)$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L28)

### L32 PadicIntegerRing

The structure records a $\mathbb Z_\ell$-algebra structure on $O$ and requires $O$ to be a discrete valuation ring of characteristic zero, finite free over $\mathbb Z_\ell$, with finite quotients by nonzero ideals. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=33#L32)

### L35 Typeclass instance L35

Since $a\ne0$, the principal ideal $(a)$ is nonzero. Apply the finiteness field of Ring.HasFiniteQuotients to this ideal. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L35)

### L39 relEval

For a finitely supported matrix-valued function $f$, relation evaluation is the map $c\mapsto\sum_g f(g)c(g)$. Bilinearity of the matrix action and linearity of finite sums make this an $O$-linear map. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L39)

### L43 obeying

The functions satisfying the relations in $R$ form the intersection of the kernels of the relation evaluation maps for $f\in R$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L43)

### L47 mapRel

Apply $e$ entrywise to the matrices of $f$. The zero matrix maps to zero, so the resulting function is supported inside the finite support of $f$ and is finitely supported. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L47)

### L51 relationsOn

Define the relations of $Z$ to be the finitely supported matrix-valued functions whose evaluations on every $z\in Z$ are zero vectors. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L51)

### L54 relLength

Pull back $T$ to the submodule $S\cap T$ in $S$. The relative length is the $A$-module length of $S/(S\cap T)$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L54)

### L56 relLength_ker

Restrict the domain of $f$ to $S$. The kernel is $S\cap\ker f$ and the image is $f(S)$. The linear equivalence quotKerEquivRange identifies the quotient by that kernel with the image, so their lengths are equal. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=57#L56)

### L59 relLength_eq_length_map_mkQ

Apply L56 to the quotient map $M\to M/T$, whose kernel is $T$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=60#L59)

### L62 relLength_comap

Compose $f$ with $M'\to M'/T'$. Its kernel is $f^{-1}(T')$, and the image of $S$ is the image of $f(S)$ in the quotient. Apply L56 and L59 to the two lengths. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=63#L62)

### L65 relLength_iInf_le

The quotient maps define $S/(S\cap\bigcap_i T_i)\to\prod_i M/T_i$, with each target factor restricted to the image of $S$. If every coordinate is zero, the representative lies in all $T_i$, so the map is injective. Use monotonicity under injection and additivity of length for this finite product, then use L59 to express the lengths of the images as relative lengths. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=67#L65)

### L69 relLength_add_length_inf

The inclusion and quotient maps give the short exact sequence $0\to S\cap T\to S\to S/(S\cap T)\to0$. Apply length_eq_add_of_exact and commute the summands. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=71#L69)

### L73 relLength_bot

The identity map has zero kernel and maps $S$ to itself. Take the identity in L56. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=74#L73)

### L78 smul_quot_eq_zero_of_dvd

If $a\mid p$, the image of $p$ in $O/(a)$ is zero. Thus $p$ kills every element of the quotient. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=79#L78)

### L81 nsmul_quot_eq_zero

Repeated addition by a natural number agrees with multiplication by the corresponding scalar. Apply L78 with the divisibility hypothesis for $\ell^M$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=82#L81)

### L84 mem_obeying

Expand obeying as an intersection of kernels. Membership means lying in the evaluation kernel for every $f\in R$, equivalently that every evaluation is zero. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L84)

### L86 comp_mem_obeying_iff

Move $\phi$ past the finite sum of matrix actions. For every relation and output coordinate, first mapping $c$ into $B'$ and then evaluating agrees with evaluating in $B$ and applying $\phi$. Apply L84 to test for zero coordinatewise. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=87#L86)

### L89 comp_mem_obeying

If $z\in Z$, every relation evaluates to zero on $z$ by the definition of relationsOn. By L86 the images of the coordinates in $O/(a)$ still satisfy every relation. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=90#L89)

### L94 cocycleRels

For every pair $g,h$, take the finitely supported relation $\delta_{gh}I-\delta_g I-\delta_h\rho(g)$. Its evaluation is $c(gh)-c(g)-\rho(g)c(h)$. The definition collects all such relations. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=95#L94)

### L97 mem_obeying_cocycleRels

Use L84 and L94. For each $g,h$, vanishing of the corresponding evaluation is exactly the cocycle identity. Conversely every relation in the set comes from such a pair. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=98#L97)

### L100 relLength_le_of_inj

Put $U=S\cap f^{-1}(T')$. The second hypothesis gives $U\subseteq S\cap T$, so $S/U$ surjects onto $S/(S\cap T)$. The first hypothesis gives the induced map from $S/U$ to $S'/(S'\cap T')$. By the definition of $U$ the induced map is injective. Apply monotonicity of length to the surjection and the injection. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=102#L100)

### L104 relLength_mono

Use the identity map in L100. The inclusion $S\subseteq S'$ supplies the first condition, and $T'\subseteq T$ supplies the second. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=105#L104)

### L107 relLength_eq_zero

A module has length zero exactly when it is zero. For $S/(S\cap T)$ this says $S=S\cap T$, or equivalently $S\subseteq T$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L107)

### L109 length_mono

Take both submodules that are quotiented out to be zero in L104, then apply L73. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L109)

### L111 length_le_of_le_map

By L109, $\operatorname{length}T'\le\operatorname{length}f(S)$. By L56 the right side is $\operatorname{relLength}(S,\ker f)$, which is at most $\operatorname{length}S$ by L69. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=112#L111)

### L118 length_obeying_relationsOn_le

Suppose $Z$ is finitely generated and fix a coordinate $i$. Let $\mathcal F$ be the module of finitely supported matrix-valued functions. Define $\phi:\mathcal F\to\operatorname{Hom}_O(Z,O)$ by sending $f$ to $z\mapsto(\operatorname{relEval}(f,z))_i$. Each solution $c$ of the relations defines the $B$-valued linear form $f\mapsto(\operatorname{relEval}(f,c))_i$. If $f\in\ker\phi$, left multiplication of each matrix of $f$ by $E_{ii}$ gives a relation of $Z$. Only coordinate $i$ of the evaluation on $Z$ can be nonzero, and this coordinate is zero. Applying that relation to $c$ shows that the linear form kills $\ker\phi$ and therefore factors through $\mathcal F/\ker\phi$. Evaluation on $\delta_g E_{ij}$ recovers $c(g)_j$. The module of solutions is thus contained in the image of $\operatorname{Hom}_O(\mathcal F/\ker\phi,B)$ under the map given by those evaluations.

The quotient $\mathcal F/\ker\phi$ is isomorphic to $\operatorname{im}\phi$. The latter is finite free and its rank is at most that of $\operatorname{Hom}_O(Z,O)$, which is $\operatorname{rank}_O Z$. Here $Z$ is torsion-free as a submodule of functions with free values, and over the discrete valuation ring finite torsion-free modules are free. After choosing a basis, $\operatorname{Hom}_O(\mathcal F/\ker\phi,B)$ is the corresponding product of copies of $B$. Its length is $\operatorname{rank}_O(\operatorname{im}\phi)\operatorname{length}_O B$. Apply L111 to the evaluation image and use the rank bound. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=125#L118)

### L127 length_quot_span_eq_addVal

Use Ring.ord_eq_addVal on the length of $O/(a)$ to obtain the normalized additive valuation $\operatorname{addVal}_O(a)$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=128#L127)

### L130 addVal_prod

The valuation $\operatorname{addVal}_O$ takes multiplication to addition. Apply map_prod to the finite product. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=131#L130)

### L136 length_ker_le_addVal_det

Use Smith normal form to diagonalize $M$ by invertible matrices, with diagonal entries $a_i$. The transformations remain invertible over $O/(p)$, so the kernel identifies with the product of the coordinatewise annihilators of $a_i$. Each annihilator in $O/(p)$ is principal because its preimage ideal in $O$ is principal. Choose a generator. Since $a_i$ kills it, the annihilator is a quotient of $O/(a_i)$. By L127 its length is at most $\operatorname{addVal}_O(a_i)$. Sum the coordinate lengths and apply L130. The determinant changes by a unit under the invertible transformations, yielding the desired bound. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=145#L136)

### L150 length_le_of_detecting_points

Evaluate $z$ at the points $q_i$ and use $e$ to view the result as a vector in $(O/(p))^m$. The detection hypothesis makes this map injective on $Z$. Every coordinate is killed by $n_i$, so the image is in the kernel of $\operatorname{diag}(n_i)$. Apply L136 and the product formula for a diagonal determinant. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=155#L150)

### L160 exists_matrix_addVal_det_le_length

Since $a\ne0$, multiplication by $a$ embeds $O^n$ in $L$. Also $L\subseteq O^n$, so $L$ is free of rank $n$. Use a basis as the rows of $M$. Express the vectors $ae_i$ in this basis to obtain a coefficient matrix $N$ with $NM=aI$. Both determinants are nonzero. Invert $M$ over the fraction field to get $MN=aI$, an equality over $O$ as well. Let $S$ be the image of the column action of $N$ on $(O/(a))^n$. A row vector $v$ pairs to zero with $S$ exactly when every coordinate of $vN$ is divisible by $a$. If $v=uM$, then $vN=au$. Conversely, if $vN=au$, then $(v-uM)N=0$, and $\det N\ne0$ gives $v=uM$. Thus the annihilator of $S$ is exactly $L$.

On $(O/(a))^n$, length is the sum of the length of the kernel of $N$ and the length of the image $S$. The total is $n\operatorname{addVal}_O(a)$, and L136 bounds the kernel length by $\operatorname{addVal}_O(\det N)$. Since $MN=aI$, the total is also $\operatorname{addVal}_O(\det M)+\operatorname{addVal}_O(\det N)$. Cancel the finite valuation $\operatorname{addVal}_O(\det N)$ to get the stated inequality. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=176#L160)

### L187 Lift.relLength_trans

In $V/L''$ let $U,T$ be the images of $L,L'$, respectively. By L59 and L69, $\operatorname{relLength}(L,L'')=\operatorname{length}U\le\operatorname{relLength}(U,T)+\operatorname{length}T$. By L62, the first term is $\operatorname{relLength}(L,L'+L'')$, bounded by $m$ using L104. The second term is at most $n$ by L59. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=189#L187)

### L194 Lift.relLength_le_of_relations

Induct on $t$. For $t=0$, the hypothesis gives $L\subseteq L'$, so the relative length is zero. At $t+1$, put $T=\{x\in L:px\in L'\}$. Then $p^tL\subseteq T$. Given $x_j\in L$ with $px_j\in T$, apply the hypothesis to $px_j$ to obtain a combination $\sum_j a_jpx_j\in L'$ with a coefficient equal to $1$. Thus $\sum_j a_jx_j\in T$. Induction gives $\operatorname{relLength}(L,T)\le tm$.

The quotient $T/(T\cap L')$ is killed by $p$ and is therefore an $\mathbb F_p$-vector space. Choose any $m+1$ vectors in it and lift them to $T$. The hypothesis gives a relation modulo $L'$ having a coefficient equal to $1$. Its reduction is still a nontrivial relation. The dimension is therefore at most $m$, and its $\mathbb Z_p$-length is also at most $m$. Combine the bounds by L187. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=207#L194)

### L215 fittingIdeal

Take the ideal generated by the determinants of square matrices all of whose rows belong to $N$. This is the zeroth Fitting ideal of $R^\iota/N$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L215)

### L219 fittingIdeal.sup_smul_top_le

For a matrix defining a generator on the left, write each row as a vector in $N$ plus a vector in $I R^\iota$. Modulo $I$, the determinant is that of the matrix retaining only the $N$ part of each row. Its image in the quotient ring therefore comes from $\operatorname{Fitt}(N)$, and the original determinant lies in $\operatorname{Fitt}(N)+I$. Apply this to all generators. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=223#L219)

### L226 fittingIdeal.mul_mem_of_smul_mem

Write each row as $n_i+a_iv$, with $n_i\in N$. Expand the determinant by multilinearity in the rows. If a term selects at least two rows $a_iv$, pull out the scalars and the repeated rows give zero. If it selects exactly one such row, multiply the external $r$ into it. Since $rv\in N$, all rows of that determinant are in $N$. If none is selected, the rows are all $n_i$, so its determinant belongs to $\operatorname{Fitt}(N)$ and remains there after multiplication by $r$. Sum the terms and extend the result to the generated ideal. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=233#L226)

### L237 fittingIdeal.triangle

Induct on the maximum element of the finite index set. For the empty set take $K=N$. Otherwise remove the maximum $j$. Induction gives $K_0\supseteq N$ containing the earlier $v_i$, with its Fitting ideal multiplied by the product of the earlier $r_i$ lying in $\operatorname{Fitt}(N)$. The hypothesis gives $r_jv_j\in K_0$. Set $K=K_0+Rv_j$. By L226, multiplication by $r_j$ takes $\operatorname{Fitt}(K)$ into $\operatorname{Fitt}(K_0)$. Multiplying by the earlier product and rearranging gives the result. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=242#L237)

### L248 formsMod

Take the $O$-linear maps $\Psi$ from $O^n$ to $O/(p)$ vanishing on $\Phi^{-1}(N)$. Evaluate each map on the vectors $z_g$. The resulting functions form the image submodule formsMod, with the unit-type component treated as a single coordinate. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=249#L248)

### L256 mem_of_forall_form_eq_zero

Put $L=\Phi^{-1}(N)$, which contains $pO^n$ by hypothesis. L160 gives $S\subseteq(O/(p))^n$ whose annihilator under the pairing is exactly $L$. Every $w\in S$ gives a functional $\Psi_w(v)=\sum_j v_jw_j$ that vanishes on $L$. The hypothesis gives $\Psi_w(v)=0$ for all $w$. By the annihilator characterization, $v\in L$, that is, $\Phi(v)\in N$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=260#L256)

### L265 fittingIdeal.exists_cost_le_relLength

Write $\mathcal B_N=\mathrm{formsMod}(\Phi,z,N,p)$ and write $\bar{\mathcal B}_N$ for its image in the quotient of the function module by $V$. Its length is the relative length in the claim. Use Noetherian induction on $N$. If the annihilation condition on all $\Psi$ already implies $\Phi(v)\in N$, take $K=N,c=1$. Otherwise choose $v$ satisfying the annihilation condition with $\Phi(v)\notin N$. Since $p\Phi(v)\in N$, follow the irreducible factorization of $p$ to the first step at which membership holds. This gives $a\in O$ and a uniformizer $\varpi$ with $\Phi(av)\notin N$ and $\Phi(\varpi av)\in N$. Put $N_1=N+R\Phi(av)$. Then $N_1$ strictly contains $N$.

The inclusion $\bar{\mathcal B}_{N_1}\subseteq\bar{\mathcal B}_N$ is strict. If it were an equality, for every $\Psi$ annihilating $\Phi^{-1}(N)$ one could choose $\Psi'$ annihilating $\Phi^{-1}(N_1)$ such that $(\Psi-\Psi')\circ z\in V$. By the annihilation hypothesis on $v$, this implies $(\Psi-\Psi')(av)=0$. Because $\Phi(av)\in N_1$, also $\Psi'(av)=0$. Thus all the forms $\Psi$ kill $av$, and L256 gives $\Phi(av)\in N$, a contradiction. Order.height_add_one_le applied to the strict inclusion gives $\operatorname{length}\bar{\mathcal B}_{N_1}+1\le\operatorname{length}\bar{\mathcal B}_N$.

Induction on $N_1$ gives $K\supseteq N_1$ and $c_1$ with the required annihilation condition. Since $\varpi\Phi(av)\in N$, L226 shows that $\varpi$ multiplies $\operatorname{Fitt}(N_1)$ into $\operatorname{Fitt}(N)$. Take $c=c_1\varpi$. It has the required action, and its valuation $\operatorname{addVal}_O(c_1)+1$ is at most $\operatorname{length}\bar{\mathcal B}_N$ by induction and the strict-inclusion length inequality. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=280#L265)
