# 分裂素位的 Hecke 匹配与扭转权迹

### L23 IsStep.isNormRoot_of_one_side

记 $W$ 为 $E'$ 中落在 $T$ 上的素位集合，$B=W\cup\overline W$。逐素位比较多项式系数，由 $z=1$ 于 $W$ 外得 $(1-1_B)z=1-1_B$。设 $g$ 的特征多项式为 $P$。在 $W$ 上，整除假设加 Cayley–Hamilton 给出 $(\mathrm{Nm}\,z)(g)=g$ 的局部公式。在其余素位，$\sigma$ 的各次作用保持底下的素位，故范数中每个因子都求值为 $1$。因此全局有 $(\mathrm{Nm}\,z)(g)=\mathrm{cutGL}(1_W)(g)$，这是可逆矩阵。

由 isUnit_aeval_iff_isCoprime，$P$ 与 $\mathrm{Nm}\,z$ 互素。范数是 $p$ 个多项式的积且 $p>0$，其第零个因子为 $z$，故 $P,z$ 互素。对任一满足 $P(M)=0$ 的方阵 $M$ 代入 Bézout 恒等式，得到 $z(M)$ 的左逆，故其行列式是单位 $d$。在 $W$ 外 $z(M)=1$，所以 $d$ 的局部值是 $1$。在 $W$ 内，局部嵌入的范数落在 $T$ 上的相应局部嵌入内，由 $h_D$ 被 $\mu$ 杀掉。对开子群 $\ker(\mu\circ\mathrm{Nm})$ 用 mem_of_locIdele_mem，得 $d$ 属于此核。

对 $a=1+1_B(g-1)$ 检查范数根的矩阵关系 $a(\mathrm{Nm}\,z)(g)^*=(\mathrm{Nm}\,z)(g)$。在 $W$ 上，范数的本地分量是 $g$，而星号取来自共轭素位的分量 $1$。在 $\overline W$ 上，范数分量是 $1$，而其星号分量是 $g^{-1}$，由酉性得等式。在 $B$ 外全是 $1$。最后，对任意满足根商关系的 $\gamma,a$，在 $W$ 上求值。由于该素位在 $B$ 内，而共轭素位也在 $B$ 内且不落在 $T$ 上，$(1_B z)(\gamma)^*$ 的本地分量为 $1$，于是 $a_u=z_u(\gamma_u)$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=44#L23)

### L46 heckeSplit_comp_baseChangeGf

对从 $E_{u.\mathrm{below}}$ 到 $E'_u$ 的局部映射应用 heckeFun_comp。矩阵群映射由 GL_map_surjective 满射，最大紧子群的逆像由 locMap_mem_Kw 给出。向量在目标最大紧子群固定，来自 mem_sphericalAt_iff。对任一局部矩阵，基变换后的 adelic 嵌入与在 $u$ 处嵌入其局部像的相差因子，其在 $u$ 与共轭素位分量都为 $1$，并支撑于同一纤维中除 $u$ 外的素位及其共轭上。故由 $h$，两矩阵在 $x$ 上作用相同。最后，选局部一致化元的原像，由 v_locMap_eq_of_isUnit_log 与 locMap_mem_Kw 匹配基本双陪集，因而双陪集示性函数也经局部映射拉回。代入 heckeFun_comp。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=54#L46)

### L61 exists_hecke_stable_matching

从 $E'$ 中落在 $S$ 上的素位选 $V$，使对每个出现的无序底下素位对 $\{w,\bar w\}$ 恰选一个提升。置 $T=\mathrm{below}(V)$，置 $A=\mathrm{below}^{-1}(T)\setminus V$。每个 $T$ 中的素位对应唯一的 $V$ 中提升，且 $T$ 与其共轭不相交。由酉性，局部层级 $B$ 是 $\mathrm{localLevel}(V)\cap\mathrm{localLevel}(A)$。取 $St$ 由所有形如 $(F\circ\mathrm{baseChangeGf},\,1_{\mathrm{localLevel}(A)}F)$ 的对组成，其中 $F$ 在左右均为 $\mathrm{localLevel}(V)$ 不变。取 $F=1_{\mathrm{localLevel}(V)}$ 即得两个层级示性函数，因为基变换在同一底下素位的多个分量同时满足最大紧条件，由 locMap_mem_Kw 判定。

由 bijective_pow_gal，$\sigma$ 的幂穷尽 Galois 群。匹配条件保证非平凡幂移动同一纤维内的每个素位，因此每条位于 $T$ 上的轨道中恰有一个分量在 $V$。局部箭头保持最大紧子群，于是 $B$ 在 $\sigma$ 下稳定，第二个函数的扭转 $B$-不变性由其示性函数以及 $F$ 的左右不变性得到。取 $z=1+1_V(X-1)$。在 $T$ 上的每个提升处，$\mathrm{Nm}\,z$ 恰有一个因子是 $X$，其余为 $1$，而在 $T$ 外 $z=1$。故 IsStep.isNormRoot_of_one_side 给出所需范数根及根商 $a$ 的分量公式。具体地，$a$ 在 $A$ 处为 $1$，在 $V$ 处等于 $\gamma$。若 $g$ 的基变换为 $\gamma=\mathrm{Nm}(a)$，则 $a$ 处的示性函数为 $1$，且 $F(a)=F(\gamma)$，因为 $\gamma^{-1}a$ 在 $V$ 处为 $1$。若 $\mathrm{Nm}(\delta)=\gamma$ 且第二个函数在 $\delta$ 非零，则 $\delta$ 在 $A$ 满足最大紧条件。对 $V$ 的分量，$\delta$ 的每个非平凡 $\sigma$-移位来自 $A$，仍满足最大紧条件。将 $\mathrm{Nm}(\delta)=\gamma$ 写成 $\delta$ 与这些移位的乘积，得到 $a^{-1}\delta$ 在 $V$ 也满足最大紧条件。因此 $a^{-1}\delta\in B$，验证匹配的最后一条。

给定 $w\in S$，在 $V\cup\overline V$ 中取 $u$ 落在 $w$ 上。把 $F$ 替换为 $T_{u,j}F$。局部 Hecke 的有限陪集和与右平移相容，故所得函数仍右不变。对 $\mathrm{localLevel}(V)$ 的左平移，由酉共轭关系，$u$ 处在最大紧子群内，可用 heckeSplit_comm_of_atPlace_mem，故也左不变。$u$ 的局部嵌入落在 $\mathrm{localLevel}(A)$，所以乘该层级示性函数与这次 Hecke 作用交换。对第一因子，局部基变换满射由把 $y$ 放在 $u$ 处再取 idele 范数构造原像。取 $u$ 分量时，各非平凡 Galois 共轭的因子为 $1$。同一纤维除 $u$ 外的支撑因子固定 $F$，因为其在 $V$ 各处为 $1$。由 heckeSplit_comp_baseChangeGf 与 map_heckeSplit，$(T_{u,j}F)\circ\mathrm{baseChangeGf}=T_{w,j}(F\circ\mathrm{baseChangeGf})$，两因子仍组成 $St$ 的元素。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=112#L61)

### L123 Weight.baseChange

在 $E'$ 的每个无穷位上，将该无穷位沿 $E\to E'$ 限制到 $E$，分别取 $\kappa$ 在那里指定的列数和行列式指数。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=124#L123)

### L129 exists_twisted_weightRep_trace

令 $q=[E':E]$。由 bijective_pow_gal，$\{\sigma^l:0\le l<q\}$ 枚举整个 Galois 群。对每个 $E$ 的无穷位 $v$，选取其 CM 嵌入（源码用共轭嵌入记号）的一次提升。由 CM 类型相容性及 exists_comp_symm_eq_of_comp_eq，任一位于 $v$ 上的选定嵌入可写为这个提升与某个 $\sigma^l$ 的复合。把上面的无穷位送到 $(l,v)$，由嵌入决定无穷位知该映射单射。无穷位不分歧的计数公式给出两边基数相同，故双射。

按这个双射重排 Weyl 基向量。令 $G_l(\delta)$ 为在每个 $v$ 用所选提升合 $\sigma^l$ 求值后作用的原权矩阵。用 stdSpace_weightRep_apply 与 schur_apply_eq_prod，重排后 $\rho(\delta)$ 的矩阵项是这些 $G_l(\delta)$ 对应项的乘积。取 $s$ 为循环移动张量因子的置换矩阵，使得 $s$ 把第 $l+1$ 个因子移入第 $l$ 个位置（下标模 $q$）。因 $G_l(\omega\delta)=G_{l+1}(\delta)$ 且 $\sigma^q=1$，直接比较矩阵项得 $s\rho(\delta)=\rho(\omega\delta)s$。

取迹时，循环置换使第 $l$ 个矩阵的一个指标与相邻因子的指标相同。因此按有限指标求和，得到 $\operatorname{tr}(s\rho(\delta))=\operatorname{tr}(G_0(\delta)G_1(\delta)\cdots G_{q-1}(\delta))$。这个求和恒等式可按因子数归纳，用 mul_apply 展开矩阵乘法，用 Fintype.sum_prod_type_right 把对指标组的和逐项展开。各 $G_l(\delta)=G_0(\omega^l\delta)$，故积是 $G_0(\mathrm{Nm}_\omega(\delta))$。若该范数为 $j\gamma$，提升嵌入限制回 $E$ 就是原来的嵌入，所以 $G_0(j\gamma)$ 的迹等于权 $\kappa$ 在 $\gamma$ 处的字符。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean&view=source&end=161#L129)
