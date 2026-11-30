# 全局 Artin 映射与范数

### L17 artinMap_surjective

在有限伊代尔群取 $H=U_0\ker(\operatorname{Art})$，其中 $U_0$ 是各处均为单位的伊代尔。$H$ 开，且包含所有全正主伊代尔，因为全正元素的有限 Artin 像为 $1$。含全正主伊代尔的开子群具有有限指数。于是全局 Artin 像是有限多个 $\operatorname{Art}(U_0)$ 的平移的并。$U_0$ 紧，故此像在拓扑阿贝尔化中闭。

根据 `mem_of_forall_abelianLift` 的对偶判据，只须证明每个在该闭像上平凡的连续 $\mathbb Q/\mathbb Z$ 特征 $\psi$ 都平凡。令 $V=\ker\psi$，其固定域为 $L$。因为 $\psi$ 杀掉每个局部 Artin 像，局部互反律给处处的分解群包含于 $V$。所以 $L/K$ 在所有有限处完全分裂，每个底处上方与底处同范数的处数就是 $[L:K]$。另一方面，`hasPrimeDensity_card_degree_one` 给这个逐处计数的素数密度为 $1$。以常值 $[L:K]$ 使用密度比较得 $[L:K]\le1$。故 $V$ 指数为 $1$，$\psi$ 平凡，遂由对偶判据得到满射性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=31#L17)

### L37 exists_char_of_isCyclic

在有限循环群 $\operatorname{Gal}(L/K)$ 上取到 $\mathbb Q/\mathbb Z$ 的忠实特征，将一个生成元送到群阶倒数的类。沿限制映射 $G_K\to\operatorname{Gal}(L/K)$ 拉回，所得特征连续。其核就是逐点固定 $L$ 的元素，因为原特征忠实。因此该核在 $\Omega$ 上给出 $G_L$ 所需的 Galois 结构。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=41#L37)

### L46 hasse_norm

将 $L$ 与 $K$ 相容地嵌入 $\Omega$，用 L37 取切出该循环扩张的特征 $\chi$。由 `cyclicClass_eq_zero_iff_norm`，只须证 $x$ 的循环类为零。在有限处 $v$，$x$ 在局部范数的闭包中，由 `abelianLift_artinAt_of_mem_closure`，其局部 Artin 符号经 $\chi$ 为零，所以局部循环类为零。在实处，全正性给循环类的实限制为零。由 Albert–Brauer–Hasse–Noether 的局部检测，将这些零限制合并得到全局类为零。因此 $x$ 是 $L^\times$ 中元素的范数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=53#L46)

### L56 index_ker_char_artinMap

沿 L17 的满射 Artin 映射拉回 $\chi$ 在阿贝尔化上的核，指数不变。沿 Galois 群到其拓扑阿贝尔化的满射拉回同一核，得到 $\ker\chi$，指数同样不变。由固定域对应，这个核的指数等于 $[L:K]$，即所求。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=58#L56)

### L62 char_artinMap_eq_one_iff

令 $W$ 为全正主伊代尔与从 $L$ 取范数的有限伊代尔的乘积子群。全正主伊代尔被 Artin 映射杀掉，范数的 Artin 像也被 $\chi$ 杀掉，故 $W$ 包含在 $\chi\circ\operatorname{Art}_K$ 的核中。

为见 $W$ 开，取充分靠近 $1$ 的有限伊代尔 $a$，使其处处为单位且每个局部 Artin 符号经 $\chi$ 平凡。局部范数互反律给每个局部单处伊代尔为某一上方局部元素的范数。因底处输入为单位，局部范数的赋值公式表明所选的上方原像也是单位。因此每个单处分量都属于 $L$ 的单位伊代尔群的范数像。该像紧而闭，且单处分量的有限乘积趋近 $a$，所以 $a$ 也属于该像。这给 $W$ 的一个开单位邻域。

对 $W$ 用 `second_inequality`，得其指数至多 $[L:K]$。L56 给所含核的指数恰为 $[L:K]$，故两个子群相等，因为真包含会使有限指数严格变小。展开 $W$ 的成员条件就是所求的正元素乘范数的分解。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=73#L62)
