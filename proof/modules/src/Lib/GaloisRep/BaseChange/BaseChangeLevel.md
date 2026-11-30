# 基变换的主同余水平

### L20 IsStepUnramifiedAt

IsStepUnramifiedAt 要求对每个在 $w$ 上方的 $u$，都有某个 Galois 元素不属于 $u$ 的惯性群，而且当局部单位 $x$ 的乘法赋值为 $1$ 时，嵌入 $E$ 的有限伊代尔群的局部范数被 $\mu$ 送到 $1$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=21#L20)

### L25 intAdeleMap

先应用有限阿代尔上的 adeleMap。由 adeleMap_mem_Ohat，每个积分有限阿代尔的像仍积分。故限制为两个整数子环间的环同态。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=26#L25)

### L28 intAdeleMap_iterate

以迭代次数归纳。零次两边都是恒等。后继步对上一步的值再应用 $f$ 诱导的阿代尔映射，限制到整数子环不改底层值。环自同态的乘方按复合定义，故与右侧一致。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=29#L28)

### L32 notMem_inertia_of_comap_ne

若 $\sigma$ 在 $u$ 的惯性群中，则对每个整数 $x$，$\sigma(x)-x$ 属于该素理想。用理想加法的封闭性，$\sigma(x)$ 属于该理想当且仅当 $x$ 属于它。由理想外延性，拉回有限处 $u.\mathrm{comap}(\sigma)$ 等于 $u$，与假设矛盾。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=33#L32)

### L37 exists_isTameAtLevel_intAdeleMap

由 IsStep 取迹为一的整数 $e$。因整数环上的 Galois 作用忠实，非恒等的 $\sigma$ 移动某整数 $x$。取 $C$ 为 $(\sigma x-x)$ 生成的理想的绝对范数，此理想非零，故 $C\ne0$。设 $d=[E':E]$。由 bijective_pow_gal，$\sigma^i$（$0\le i<d$）穷尽 Galois 群，所以整数 $e$ 的像的轨道和为其迹 $1$，给出 IsTameAtLevel 的迹同余。$m$ 被 $\sigma$ 固定是题设。adeleMap_pow_finrank_eq_one 给出 $\sigma^d=1$ 在整数阿代尔上的等式，且 $d>0$。

设 $0<i<d$ 且素理想 $P\subseteq\widehat{\mathcal O}_{E'}$ 使 $\sigma^i$ 在模 $P$ 意义下平凡。则 $\sigma^i$ 属于 $P$ 在 $\mathcal O_{E'}$ 上的收缩理想的惯性群。$\sigma^i\ne1$，且它生成此素数阶 Galois 群，故全群属于该惯性群。收缩从而含 $\sigma x-x$，也含 $C$（absNorm_mem），所以是某有限处 $u$ 的非零素理想。由题设 $m$ 在 $u$ 的剩余域中为零。由于约化的核含非零整数 $C$，map_under_Ô 使这个核由其整数收缩生成。该收缩包含于 $P$ 的收缩，故 $m\in P$。这验证最后的温和性条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=52#L37)

### L57 exists_baseChange_level

用 exists_inf_trivialOn_le 取有限集 $S_0$，使 $K_f$ 中在 $S_0$ 处为一的元素都属于 $H$，且 $S_0$ 避开 $H$ 包含相应最大紧子群的有限处。令 $A$ 为所有满足 IsStepUnramifiedAt 且不在 $S_0\cup\bar S_0$ 的有限处及其共轭的上方集合。对 $u\in A$，仍有某 Galois 元素不在惯性群，并且 $\mu$ 杀掉该处局部单位的范数。共轭情形由惯性群的共轭相容性及 IsStep 的范数刻画。具体地，若 $d$ 是一个范数伊代尔，则 $\mu(d\bar d)=1$，故 $\mu$ 在 $d$ 与 $\bar d$ 上互逆。

置 $F(x)=x+\mathrm{idem}(A)(1-x)$。在 $x=0$，与 $1$ 模 $F(x)$ 同余的单位伊代尔在 $A$ 外为 $1$，而 $A$ 内的局部因子范数均被 $\mu$ 杀掉。利用 normKer 闭和局部伊代尔的稠密生成，整个伊代尔属于 normKer。另一个检验是 $g\in K_f(E)$ 若其基变换矩阵与 $1$ 模 $F(0)$ 同余，则由 $S_0$ 上方各处的局部映射单射，$g$ 在 $S_0$ 处为一，故 $g\in H$。两个检验中可能构成反例的参数分别位于积分阿代尔与单位伊代尔补集、积分矩阵与 $K_f\setminus H$ 的紧乘积。由连续性及紧性，排除反例的上述结论对充分靠近零的 $x$ 一致成立。

取上一引理中的非零整数 $C$，再取 $N\ne0$ 使 $NC$ 同时适合两个检验。置 $m=F(NC)$，$k=F((NC)^{-1})$，逐处有 $mk=1$。令 $K_u$ 为整数矩阵单位群中满足 $k_u(g-1)$ 逐项积分的主同余子群。每个 $K_u$ 都包含于对应的最大紧子群，并在 $A$ 处等于它，因为此处 $k_u=1$。这给出要求保留最大水平的各处。若 $g$ 的基变换处处属于 $K_u$，则 $g\in K_f(E)$，且 $k(\mathrm{baseChange}(g)-1)$ 积分，故第二个紧性检验推出 $g\in H$。

对每个 $S$，记 $a=\mathrm{idem}(\mathrm{placesAbove}(E',S))$，$L$ 为所定义的局部水平。$g\in L$ 恰当且仅当 $ak(g-1)$ 逐项积分。反向中先乘积分的 $m$，推出被选各处 $g$ 的矩阵元积分，再由共轭处也被选及酉关系，推出逆矩阵也积分。积分矩阵条件给出 $L$ 开。由于 $a$、$k$ 被 $\sigma$ 固定，且阿代尔整性在作用前后等价，$L$ 为 $\sigma$ 稳定。应用 isMatchingPair_congruence_level，取环为整数有限阿代尔，幂等元为 $a$，水平为 $am$，部分逆为 $ak$。该环满足 IsProfiniteRing，且在有限阿代尔中整闭，因为逐处的值环整闭。$\sigma$ 与共轭交换；从 $E$ 的整数有限阿代尔取斜部可逆的元素（exists_isUnit_sub_star_Ohat），其像被 $\sigma$ 固定。在 $0$ 与 $am$ 的温和性由上一引理给出。后一处的约化条件成立，因为全 Galois 群在惯性群中的 $u$ 必不在 $A$，而 $m_u=NC$ 在 $u\mid C$ 时约化为零。若一个单位和其逆都与 $1$ 模 $m$ 同余，它是单位伊代尔，第一个紧性检验把它送进 normKer。其余乘积条件由 $a^2=a$ 与 $mk=1$ 直接得到。所用引理于是给出余循环分裂及指标函数匹配。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean&view=source&end=113#L57)
