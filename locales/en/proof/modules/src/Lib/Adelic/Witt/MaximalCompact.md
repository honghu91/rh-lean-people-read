# Block embeddings and adelic compact subgroups of unitary groups

### L14 U.inl

Send $a\in U(\operatorname{diag}\varepsilon)$ to $\operatorname{diag}(a,I)$. The sign matrix for the direct sum is $\operatorname{diag}(\operatorname{diag}\varepsilon,\operatorname{diag}\eta)$. The preservation identity and the multiplication law hold block by block, giving a homomorphism into the unitary group of the direct sum. [Lean source](/?file=src%2FLib%2FAdelic%2FWitt%2FMaximalCompact.lean&view=source&end=15#L14)

### L21 maxCompact

At each infinite place take the subgroup of ordinary unitary matrices preserving the given signature form. At the finite adeles take the integral subgroup $K_f$. The direct product of these factors defines $K_\infty K_f$. [Lean source](/?file=src%2FLib%2FAdelic%2FWitt%2FMaximalCompact.lean&view=source#L21)

### L25 isCompact_maxCompact

Each infinite factor is a closed subgroup of the ordinary unitary group, cut out by preservation of the signature form, so it is compact. Their product is compact. The integral finite-adelic subgroup $K_f$ is compact as well, so the product of the two compact sets is compact. [Compactness at the infinite places](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l53-maxcompactu "Starts at the first subsection for these definitions or lemmas") · [Compactness of the finite integral subgroup](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l195-iscompact_kf) · [Lean source](/?file=src%2FLib%2FAdelic%2FWitt%2FMaximalCompact.lean&view=source&end=26#L25)
