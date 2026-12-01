# 基变换的主同余水平

### L20 IsStepUnramifiedAt

IsStepUnramifiedAt 要求对每个在 $w$ 上方的 $u$，都有某个 Galois 元素不属于 $u$ 的惯性群，而且当局部单位 $x$ 的乘法赋值为 $1$ 时，嵌入 $E$ 的有限伊代尔群的局部范数被 $\mu$ 送到 $1$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=21#L20)

### L25 intAdeleMap

在有限阿代尔上取 adeleMap。积分性引理说明它将积分有限阿代尔送到积分有限阿代尔，因而可限制为整数子环之间的环同态。 [阿代尔映射保持整性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l92-adelemap_mem_ohat) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=26#L25)

### L28 intAdeleMap_iterate

以迭代次数归纳。零次两边都是恒等。后继步对上一步的值再应用 $f$ 诱导的阿代尔映射，限制到整数子环不改底层值。环自同态的乘方按复合定义，故与右侧一致。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=29#L28)

### L32 notMem_inertia_of_comap_ne

若 $\sigma$ 在 $u$ 的惯性群中，则对每个整数 $x$，$\sigma(x)-x$ 属于该素理想。用理想加法的封闭性，$\sigma(x)$ 属于该理想当且仅当 $x$ 属于它。由理想外延性，拉回有限处 $u.\mathrm{comap}(\sigma)$ 等于 $u$，与假设矛盾。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=33#L32)

### L37 exists_isTameAtLevel_intAdeleMap

由 IsStep 取迹为一的整数 $e$。整数环上的 Galois 作用忠实，故非恒等的 $\sigma$ 移动某整数 $x$。令 $C$ 为 $(\sigma x-x)$ 所生成理想的绝对范数，因理想非零而有 $C\ne0$。设 $d=[E':E]$。$\sigma^i$（$0\le i<d$）穷尽 Galois 群，故 $e$ 的轨道和恰是迹 $1$，给出温和性所需的迹同余。$m$ 被 $\sigma$ 固定是题设，且整数阿代尔上的作用满足 $\sigma^d=1$，其中 $d>0$。 [非恒等元素的幂穷尽 Galois 群](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l90-bijective_pow_gal) · [Galois 作用的周期传到阿代尔](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l161-adelemap_pow_finrank_eq_one)

设 $0<i<d$，且素理想 $P\subseteq\widehat{\mathcal O}_{E'}$ 使 $\sigma^i$ 在模 $P$ 意义下作用平凡。则 $\sigma^i$ 属于 $P$ 在 $\mathcal O_{E'}$ 中收缩的惯性群。因 $\sigma^i\ne1$ 且 Galois 群的阶为素数，全群属于该惯性群。收缩包含 $\sigma x-x$ 及该理想的绝对范数 $C$，故是某有限处 $u$ 的非零素理想。按假设 $m$ 在该处约化为零。约化核也包含非零整数 $C$，因而由它在整数环中的收缩生成。此收缩包含于 $P$ 的收缩，故 $m\in P$，验证最后一条温和性条件。 [含非零整数的阿代尔理想由收缩生成](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l387-map_under_%C3%B4) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=52#L37)

### L57 exists_baseChange_level

取有限集 $S_0$，使 $K_f$ 中在 $S_0$ 处为一的元素都落在开子群 $H$ 中，且 $S_0$ 避开 $H$ 包含相应最大紧子群的有限处。令 $A$ 为共轭闭包 $S_0\cup\bar S_0$ 之外满足 IsStepUnramifiedAt 的地方上方的有限处，以及这些上方处的共轭。每个 $u\in A$ 都有 Galois 元素不在惯性群内，而 $\mu$ 消去在该处的局部单位范数。共轭保持惯性条件。若 $d$ 是一个范数伊代尔，则 $\mu(d\bar d)=1$，故 $\mu$ 在 $d$ 和 $\bar d$ 上的值互逆。 [用有限处的平凡条件控制开子群](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l19-exists_inf_trivialon_le)

置 $F(x)=x+\mathrm{idem}(A)(1-x)$。在 $x=0$，与 $1$ 模 $F(x)$ 同余的单位伊代尔在 $A$ 外为 $1$，而 $A$ 内的局部因子范数均被 $\mu$ 杀掉。利用 normKer 闭和局部伊代尔的稠密生成，整个伊代尔属于 normKer。另一个检验是 $g\in K_f(E)$ 若其基变换矩阵与 $1$ 模 $F(0)$ 同余，则由 $S_0$ 上方各处的局部映射单射，$g$ 在 $S_0$ 处为一，故 $g\in H$。两个检验中可能构成反例的参数分别位于积分阿代尔与单位伊代尔补集、积分矩阵与 $K_f\setminus H$ 的紧乘积。由连续性及紧性，排除反例的上述结论对充分靠近零的 $x$ 一致成立。

取上一引理中的非零整数 $C$，再取 $N\ne0$ 使 $NC$ 同时适合两个检验。置 $m=F(NC)$，$k=F((NC)^{-1})$，逐处有 $mk=1$。令 $K_u$ 为整数矩阵单位群中满足 $k_u(g-1)$ 逐项积分的主同余子群。每个 $K_u$ 都包含于对应的最大紧子群，并在 $A$ 处等于它，因为此处 $k_u=1$。这给出要求保留最大水平的各处。若 $g$ 的基变换处处属于 $K_u$，则 $g\in K_f(E)$，且 $k(\mathrm{baseChange}(g)-1)$ 积分，故第二个紧性检验推出 $g\in H$。

对每个 $S$，记 $a=\mathrm{idem}(\mathrm{placesAbove}(E',S))$，$L$ 为对应局部水平。$g\in L$ 恰当 $ak(g-1)$ 逐项积分。反向先乘积分的 $m$，在所选各处得到 $g$ 的整性，再由共轭稳定及酉关系得到逆矩阵的整性。矩阵整性条件使 $L$ 开。因 $a$、$k$ 被 $\sigma$ 固定，且该作用保持整性，$L$ 为 $\sigma$ 稳定。将主同余水平匹配引理用于整数有限阿代尔环、幂等元 $a$、水平参数 $am$ 及部分逆 $ak$。该环 profinite，在有限阿代尔中整闭，因为各处赋值环整闭。$\sigma$ 与 CM 共轭交换，而来自 $E$ 的整数阿代尔中具有可逆共轭差的元素的像被 $\sigma$ 固定。上一引理给出水平 $0$ 与 $am$ 的温和性。后一情形中，若全 Galois 群在 $u$ 的惯性群中，则 $u$ 不在 $A$，故在 $u\mid C$ 时 $m_u=NC$ 约化为零。单位及其逆均与 $1$ 模 $m$ 同余时，两者积分，单位属于单位伊代尔群，第一项紧性检验给出 normKer 条件。其余乘积条件由 $a^2=a$、$mk=1$ 得到。因此匹配引理给出余循环分裂及指标函数匹配。 [主同余水平的匹配](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean#l58-ismatchingpair_congruence_level) · [共轭差为单位的整数阿代尔](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l34-exists_isunit_sub_star_ohat) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=113#L57)
