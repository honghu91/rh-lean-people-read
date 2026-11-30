# 全局 Artin 映射与范数

### L17 artinMap_surjective

在有限伊代尔群取 $H=U_0\ker(\operatorname{Art})$，其中 $U_0$ 是各处均为单位的伊代尔群。$H$ 开，且包含所有全正主伊代尔，因为全正元素的有限 Artin 像为 $1$。含全正主伊代尔的开子群具有有限指数。选取它的有限多个陪集代表，便知全局 Artin 像是有限多个 $\operatorname{Art}(U_0)$ 的平移的并。$U_0$ 紧，Artin 映射连续，故此像在 Hausdorff 的拓扑阿贝尔化中闭。 [全正主伊代尔的 Artin 符号](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FArtinReciprocity.lean#l127-artinmap_principalidele) · [开伊代尔子群的有限指数](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l74-finiteindex_idele_subgroup_of_isopen)

根据 `mem_of_forall_abelianLift` 的对偶判据，只须证明每个在该闭像上平凡的连续 $\mathbb Q/\mathbb Z$ 特征 $\psi$ 都平凡。令 $V=\ker\psi$，其固定域为 $L$。核开且在绝对 Galois 群中指数有限，所以该固定域是有限扩张。因为 $\psi$ 消去每个局部 Artin 像，局部互反律给出每个有限位的分解群包含于 $V$。所以 $L/K$ 在所有有限处完全分裂，每个底处上方与底处同范数的处数就是 $[L:K]$。另一方面，`hasPrimeDensity_card_degree_one` 给这个计数函数的素数密度为 $1$。以常值 $[L:K]$ 使用密度比较得 $[L:K]\le1$。故 $V$ 指数为 $1$，$\psi$ 平凡，遂由对偶判据得到满射性。 [由连续特征检测闭子群](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FArtinDefs.lean#l47-qzcharmem_of_forall_abelianlift) · [从局部 Artin 像得到分解群的包含](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l116-isplaceoverartinat_trivial_iff_decompgroup_le) · [相对次数一的素数密度](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l279-hasprimedensity_card_degree_one) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=31#L17)

### L37 exists_char_of_isCyclic

在有限循环群 $\operatorname{Gal}(L/K)$ 上取到 $\mathbb Q/\mathbb Z$ 的忠实特征，将一个生成元送到群阶倒数的类。沿限制映射 $G_K\to\operatorname{Gal}(L/K)$ 拉回，所得特征连续。其核就是逐点固定 $L$ 的元素，因为原特征忠实。因此该核在 $\Omega$ 上给出 $G_L$ 所需的 Galois 结构。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=41#L37)

### L46 hasse_norm

设 $x$ 是全正的非零元素，在每个有限处的像都属于全局范数在该处的闭包。将 $L$ 与 $K$ 相容地嵌入 $\Omega$，用 L37 取切出该循环扩张的特征 $\chi$。由 `cyclicClass_eq_zero_iff_norm`，只须证 $x$ 的循环类为零。在有限处 $v$，将上述闭包条件代入 `abelianLift_artinAt_of_mem_closure`，得其局部 Artin 符号经 $\chi$ 为零，所以局部循环类为零。全正性给出一个包含所有复共轭的开子群，使该类在其上的限制为零。由 Albert–Brauer–Hasse–Noether 的局部检测得到全局类为零。因此 $x$ 是 $L^\times$ 中元素的范数。 [切出循环扩张的特征](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l37-exists_char_of_iscyclic) · [循环类为零等价于范数条件](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean#l164-cyclicclass_eq_zero_iff_norm) · [有限位的范数闭包给出平凡符号](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l196-abelianlift_artinat_of_mem_closure) · [有限位 Artin 符号与局部循环类](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l182-isplaceoverabelianlift_artinat_eq_one_iff) · [全正性给出包含所有复共轭的开子群](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean#l275-istotallypositiveexists_resh2_cyclicclass_eq_zero) · [Albert–Brauer–Hasse–Noether 定理](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l229-albert_brauer_hasse_noether) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=53#L46)

### L56 index_ker_char_artinMap

沿 L17 的满射 Artin 映射拉回 $\chi$ 在阿贝尔化上的核，指数不变。沿 Galois 群到其拓扑阿贝尔化的满射拉回同一核，得到 $\ker\chi$，指数同样不变。由固定域对应，这个核的指数等于 $[L:K]$，即所求。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=58#L56)

### L62 char_artinMap_eq_one_iff

令 $W$ 为全正主伊代尔与从 $L$ 取范数的有限伊代尔的乘积子群。全正主伊代尔被 Artin 映射消去，范数的 Artin 像也被 $\chi$ 消去，故 $W$ 包含在 $\chi\circ\operatorname{Art}_K$ 的核中。 [范数伊代尔的全局符号](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l204-abelianlift_artinmap_adelenorm)

为见 $W$ 开，取充分靠近 $1$ 的有限伊代尔 $a$，使其处处为单位且每个局部 Artin 符号经 $\chi$ 平凡。局部范数互反律给每个局部单处伊代尔为某一上方局部元素的范数。因底处输入为单位，局部范数的赋值公式表明所选的上方原像也是单位。因此每个单处分量都属于 $L$ 的单位伊代尔群的范数像。该像紧而闭，且单处分量的有限乘积趋近 $a$，所以 $a$ 也属于该像。这给 $W$ 的一个开单位邻域。 [单位附近所有局部特征值同时平凡](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l138-qzchareventually_artinat_eq_one) · [局部符号平凡时构造范数原像](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l210-exists_localnorm_of_abelianlift_artinat) · [用单处分量判断闭子群的成员条件](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l84-mem_of_locidele_mem)

对 $W$ 用 `second_inequality`，得其指数至多 $[L:K]$。L56 给包含 $W$ 的核的指数恰为 $[L:K]$，故两个子群相等，因为真包含会使有限指数严格变小。展开 $W$ 的成员条件就是所求的正元素乘范数的分解。 [类域论第二不等式](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l64-second_inequality) · [Artin 特征核的指数](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l56-index_ker_char_artinmap) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean&view=source&end=73#L62)
