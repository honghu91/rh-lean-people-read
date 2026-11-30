# Selmer 余循环、辅助素处与分裂处的提升

### L20 IsTameGeneratorFor

要求 $\gamma$ 属于 $A$ 的惯性群。再要求存在 $K$ 的一致化元 $\pi$ 和其一个 $m$ 次根 $y$，使 $\gamma(y)/y$ 等于 `rootPowHom` 所选的原始 $m$ 次单位根。源码在单位的加法记号中写这条等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=21#L20)

### L26 exists_isTameGeneratorFor

先取底域一致化元 $\pi$，在 $\Omega$ 中取 $y^m=\pi$。将 $y$ 乘给定的原始 $m$ 次单位根 $\zeta$，仍是 $\pi$ 的 $m$ 次根。对分解群固定域的局部结构应用惯性作用引理，得到某个惯性元素把 $y$ 送到 $\zeta y$。此元素满足 L20 的两项条件。 [一致化元的存在](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l134-isplaceoverexists_uniformiser) · [惯性在一致化元的根上的作用](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean#l66-islocalgaloisexists_inertia_smul_eq_of_pow_eq) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=30#L26)

### L34 PlaceAboveS

取 $N$ 的赋值小于 $1$ 的所有有限赋值环，并与 $\Omega$ 的无限处作不交并。已有的无限处给非空实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source#L34)

### L36 类型类实例 L36

有限分支由搬运赋值环来作用。$g$ 固定整数 $N$，用 `val_smul_lt_one` 可见条件 $A(N)<1$ 被保持。无限分支沿 $G$ 到 $\Omega$ 自同构群的同态拉回其自然作用。两分支各自满足群作用等式，因此给不交并上的作用。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=37#L36)

### L39 类型类实例 L39

令 $gQ$ 把轨道 $[x]$ 送到 $[gx]$。若 $x'=qx$ 且 $g'Q=gQ$，则 $g'x'=(g' q g^{-1})(gx)$，而正规性保证 $g' q g^{-1}\in Q$，所以两个选择给同一轨道。单位元与乘积的作用等式沿用原来的 $G$ 作用。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=42#L39)

### L46 DiscreteModule.Z1.eq_zero_on_decompGroup

连续余循环的零点集合是开子群，因余循环恒等式而对乘积和逆封闭，因取值空间离散而开。假设它包含该处的惯性和一个算术 Frobenius，故它包含整个分解群。 [由惯性和 Frobenius 确定分解群的包含关系](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l193-isplaceoverdecompgroup_le) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=48#L46)

### L52 selmerZ1

先取连续一次余循环。与三个子模相交，分别要求在 $S\cup P$ 外各处的惯性上为零，在每个 $v\in S$ 限制到 $\operatorname{Dec}(A_v)$ 后属于给定的 $L_v$，以及每个复共轭的值为零。限制是线性的，其他条件也是求值为零，故可以这样取子模。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=53#L52)

### L58 selmerZ1.finite_unramified_cocycles

由作用的连续性及 $V$ 有限，取在 $V$ 上作用平凡的开正规子群。再与模 $3$ 圆分特征的核相交，记结果为 $U$。$U$ 中无复共轭，因为复共轭在 $\mu_3$ 上作用为反演。令 $F=\Omega^U$。在 $F$ 的有限处中，取有限集 $T$ 包含 $S$ 上方各处，并使有限伊代尔群由主伊代尔与在 $T$ 外为单位的伊代尔生成。

对每个所考察的余循环，记录它在 $\Gamma/U$ 各选定代表的逆元上的值，以及在每个 $w\in T$ 所选处分解群（在 $U$ 内）上的限制。第一组记录取值于有限集合，每项局部记录也只有有限种。若两个余循环记录相同，差 $z$ 的两组记录均为零。它在 $U$ 上是连续同态，因为 $U$ 平凡作用于系数。该同态在 $T$ 的分解群上为零，在 $T$ 外的惯性也为零，因为底处不在 $S$，并且 $U$ 中无复共轭。由整体判零引理，$z|_U=0$。对任何 $g$，取其陪集代表 $r$，则 $z(r^{-1})=z(r^{-1}g)=0$。余循环等式及 $r^{-1}$ 作用可逆，故 $z(g)=0$。这样得到到有限记录集的单射。 [局部余循环的有限性](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean#l141-islocalgaloisfinite_z1_local) · [由局部条件判定整体同态为零](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l72-qzchareq_zero_of_unramified_off) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=73#L58)

### L78 sUnits

在所有满足 $A(N)=1$ 的处 $A$，要求单位的像属于赋值环的单位群。这些单位群写为加法子模。对常值函数的线性映射取该逐处分量条件的逆像，得到 $N$ 单位子模。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=79#L78)

### L82 fixedSUnits

把 L78 的 $N$ 单位子模和 $U$ 不动子模相交，得到固定域上的 $N$ 单位。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source#L82)

### L86 fixedSUnitsRep

若 $y$ 在每个 $A(N)=1$ 的处为单位，则 $g y$ 也满足此条件，因为可以把 $A$ 拉回到 $g^{-1}A$，且 $g$ 固定 $N$。$U$ 正规又保证 $g y$ 仍为 $U$ 固定。因此可限制原表示到 L82 的子模。$U$ 在该子模上平凡，故作用下降到 $G/U$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=89#L86)

### L94 SplitPlaces

这个结构记录不同的辅助有限处 $v_i$，它们都在 $N$ 外。每处附上一个上方的处 $A_i$ 和属于 $U$ 的算术 Frobenius $\phi_i$。同时要求 $m\mid N$、$U$ 固定 $\mu_m$、$N$ 外的惯性均包含在 $U$，且 $I$ 恰为 $N$ 外且非辅助处的各惯性的并。最后要求对 $K$ 与 $\Omega^U$ 之间的每个数域，其有限伊代尔由主伊代尔与 $N$ 外为单位的伊代尔生成。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=109#L94)

### L113 ofBase_mem_sUnits

若 $x$ 的像是 $\Omega$ 的 $N$ 单位，对 $K$ 的每个 $N$ 外有限处选一个上方处，再把赋值为 $1$ 的条件沿嵌入读回去，得 $x$ 在该处是单位。反过来，给 $A(N)=1$ 的任一处。若 $A(x)=1$ 已得结论。否则 $A$ 的赋值在 $K$ 上非平凡，故它落在某个底处 $v$ 上方。$A(N)=1$ 意味着 $v$ 在 $N$ 外，因此 $x$ 是 $v$ 的单位，拉回得到 $A(x)=1$，矛盾。于是第一种情形总成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=118#L113)

### L122 SplitPlaces.FrobeniiDetectRoots

若 $y^m$ 是 L82 的固定域 $N$ 单位，且每个选定的 $\phi_i$ 固定 $y$，此条件要求 $U$ 的每个元素都固定 $y$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=123#L122)

### L125 mem_sUnits_of_nsmul_mem

对任何 $A(N)=1$ 的处，$y=r^m$ 的赋值为 $1$。因为 $m>0$，有序赋值群中正数的 $m$ 次幂等于 $1$ 意味着该数等于 $1$，故 $r$ 在所有这些处为单位。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=126#L125)

### L128 SplitPlaces.decompGroup_le

同一底处上的上方处由 $G$ 传递作用。用搬运 $A_i$ 到 $B$ 的元素共轭 $\phi_i$，得到 $B$ 的 Frobenius，因 $U$ 正规它仍属于 $U$。题设给 $B$ 的惯性也在 $U$ 内，而 $U$ 开，故该处的分解群包含在 $U$ 中。 [由惯性和 Frobenius 确定分解群的包含关系](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l193-isplaceoverdecompgroup_le) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=130#L128)

### L134 SplitPlaces.liftToSubgroup

令 $F=\Omega^B$，用 $\sigma(x)$ 代表 $x\in G/B$。对 $(i,x)$ 取 $A_{i,x}=\sigma(x)^{-1}A_i$，并取它在 $F$ 上下方的处 $w_{i,x}$。它在 $v_i$ 上方，故也在 $N$ 外。若 $w_{i,x}=w_{j,y}$，下推到 $K$ 并用原 $v_i$ 的单射性，得到 $i=j$。同一 $F$ 处的两个上方处可用 $t\in B$ 互相搬运。选方向使 $tA_{i,x}=A_{i,y}$，则 $t\sigma(x)^{-1}\sigma(y)$ 稳定 $A_{i,y}$。由 L128，该稳定子群在 $U\subseteq B$ 中，消去 $t$ 得 $\sigma(x)^{-1}\sigma(y)\in B$，故 $x=y$。

由于分解群包含在 $B$，由 `ramification_in_tower`，$w_{i,x}$ 与 $v_i$ 的剩余域基数相同。相应的 Frobenius 取 $\sigma(x)^{-1}\phi_i\sigma(x)$，它属于 $U$，所以在 $B$ 内的 $Q$ 中。模 $m$ 条件采用给定的 $Q$ 固定 $\mu_m$，整除条件沿用原来条件。

对于惯性条件，$K$ 上未被选中的 $N$ 外处的任何 $F$ 上方处仍未被选中。反过来，若 $w$ 在某个 $v_i$ 上方，取其上的处 $C$，用 $a\in G$ 将 $C$ 搬到 $A_i$。选择 $aB$ 的代表，则 $\sigma(aB)^{-1}a\in B$ 把 $C$ 搬到 $A_{i,aB}$。因 $B$ 固定 $F$，$w=w_{i,aB}$。因此在 $B$ 中，未选处的惯性并恰为 $I$ 的逆像，且 $N$ 外惯性仍在 $U$ 的像内，因而在 $Q$ 中。最后，$F$ 与 $\Omega^Q$ 之间的数域也介于 $K$ 与 $\Omega^U$ 之间，因为 $Q$ 包含原 $U$。所以沿用原先主伊代尔与单位伊代尔生成的条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=151#L134)

### L155 SplitPlaces.mem_and_conj_mem

给 $g\in I$，取见证的 $N$ 外未选处 $w$ 和上方赋值环 $A$。由该处惯性包含于 $U$ 得 $g\in U$。对任意 $t$，$t^{-1}gt$ 属于 $t^{-1}A$ 的惯性，而 $t^{-1}A$ 仍在 $w$ 上方。由 $I$ 的成员判据，此共轭元素仍在 $I$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean&view=source&end=157#L155)
