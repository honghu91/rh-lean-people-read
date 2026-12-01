# Membership conditions for Selmer cocycles

### L17 mem_selmerModule_iff

Expand `selmerModule` as the intersection of the submodule defined by the relations with the submodule of locally constant functions. Separate the relations according to their sources. The cocycle relations give $c(gh)=c(g)+\rho(g)c(h)$. At each $g\in\mathrm{inertiaAbove}(S^{\mathrm c})$, the one-point relation requires $c(g)=0$. The remaining relations say $c\in\mathrm{obeying}(L,B)$. Together with local constancy, these conditions are equivalent to the original membership condition. [Definition of the Selmer module](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l76-selmermodule) · [Membership criterion for the cocycle relations](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l97-mem_obeying_cocyclerels) · [Lean source](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerMembership.lean&view=source&end=19#L17)

### L23 selmerModule_mono

Expand both membership conditions by L17. The cocycle identity and local constancy follow from the original hypothesis. Since $K\subseteq L$, satisfying the relations of $L$ implies those of $K$. For a place $v\notin T$, if $v\notin S$, its inertia values vanish by the original unramified condition. If $v\in S$, then $v\in S\setminus T$, and they vanish by the additional hypothesis. Thus $c$ satisfies all target conditions. [Lean source](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerMembership.lean&view=source&end=25#L23)
