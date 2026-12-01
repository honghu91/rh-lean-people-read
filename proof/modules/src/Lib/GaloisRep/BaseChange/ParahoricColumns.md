# Iwahori 双陪集匹配及余域列向量计数

### L21 map_mem_proIwahori_iff_of_isometry

$\sigma$ 保持赋值，故沿 $\sigma$ 拉回的赋值与原赋值相同。应用等价赋值的 pro-Iwahori 逆像判据，得到矩阵的像属于 pro-Iwahori 当且仅当原矩阵属于该群。 [等价赋值的 pro-Iwahori 逆像判据](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean#l24-map_mem_proiwahori_iff_of_isequiv) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source&end=22#L21)

### L24 v_ringHom_pow_apply

对 $i$ 归纳。$i=0$ 时为恒等映射。后继幂是 $\sigma$ 与前一幂的复合，对外层 $\sigma$ 用保赋值假设，再用归纳假设。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source#L24)

### L35 exists_coboundary_proIwahori

设 $\sigma^p=1$，$s$ 属于 pro-Iwahori，且其长度 $p$ 的扭曲范数为一。取整数 $c$，其 $p$ 项 $\sigma$ 迹为 $1$。写 $S_l=s\sigma(s)\cdots\sigma^{l-1}(s)$，$S_0=1$，并取矩阵
\[
 T=\sum_{l=0}^{p-1}\sigma^l(c)S_l.
\]
$\sigma$ 保持 pro-Iwahori，故每个 $S_l$ 都在其中。系数 $\sigma^l(c)$ 整，因此 $T$ 整且其模极大理想的约化上三角。每个约化对角项等于系数之和 $1$。故 $T$ 是一个 pro-Iwahori 元素 $t$ 的矩阵。对 $T$ 应用先取 $\sigma$ 再左乘 $s$ 的操作，求和项循环平移，末项由 $\sigma^p(c)=c$ 和 $S_p=1$ 接回首项。所以 $s\sigma(t)=t$。 [由约化条件构造 pro-Iwahori 元素](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l267-exists_proiwahori_coe_eq) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source&end=42#L35)

### L47 proIwahori_doubleCoset_match

记 $I,I'$ 为 $F,F'$ 上的 pro-Iwahori 群，$N_\sigma$ 为长度 $p$ 的扭曲范数。设 $F,F'$ 的整数环紧，$p>0$，$\sigma$ 连续且保赋值，满足 $\sigma^p=1$，其不动元都在 $\iota:F'\hookrightarrow F$ 的像内。设 $\iota$ 拉回的赋值与 $F'$ 上赋值等价，且范数在所需主单位上满射。对角元 $t_i,s_i$ 的赋值分别严格递增，并有 $\iota(\operatorname{diag}(s))=N_\sigma(\operatorname{diag}(t))$。$\sigma^p=1$ 使矩阵上的 $\sigma$ 满射。对 $ItI$ 中的 $\delta$，扭曲对角化给出 $k\in I$、$\operatorname{diag}(d)\in I$，使 $k^{-1}\delta\sigma(k)=\operatorname{diag}(td)$。取范数并消去相邻因子，得到 $k^{-1}N_\sigma(\delta)k=\nu_d$，其中 $\nu_d=N_\sigma(\operatorname{diag}(td))=\operatorname{diag}(\rho_d(i))$。对 $I'sI'$ 中的 $x$，用无扭曲的同一对角化写成 $\operatorname{diag}(se)$ 的 $I'$ 共轭。$e_i$ 为主单位，沿 $\iota$ 保持此性质，故可取主单位 $d_i$ 使 $N_\sigma(d_i)=\iota(e_i)$。利用对角范数假设，$\iota(x)$ 同样是某个 $\nu_d$ 的 $I$ 共轭。 [pro-Iwahori 双陪集的扭曲对角化](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean#l42-exists_twisted_conj_diag) · [扭曲范数对共轭的公式](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l365-twistednorm_conj)

若 $P$ 来自 $\iota(I'sI')$ 或 $N_\sigma(ItI)$，前段给出 $d_0$，使 $P$ 是 $\nu_{d_0}$ 的特征多项式。$\rho_d(i)$ 的赋值为 $v(t_i)^p$，因为 $v(d_i)=1$ 且 $\sigma$ 保赋值。$p>0$ 和严格递增性迫使 $\rho_d(i)=\rho_{d_0}(j)$ 时 $i=j$。特别地，$\rho_{d_0}(i)$ 互异，插值得 $z$ 满足 $z(\rho_{d_0}(i))=t_i(d_0)_i$。每个 $\rho_{d_0}(i)$ 是标量范数，由 $\sigma^p=1$ 被 $\sigma$ 固定。在这些点对 $N_\sigma(z)$ 求值，可把对系数的迭代移到求值后，得到 $N_\sigma(t_i(d_0)_i)=\rho_{d_0}(i)$。由两两互素的线性因子，$P\mid N_\sigma(z)-X$。

若 $k^{-1}\gamma k=\nu_d$ 且 $\gamma$ 的特征多项式为 $P$，则每个 $\rho_d(i)$ 是某个 $\rho_{d_0}(j)$，由上面的赋值比较只能是同下标。因 $a=z(\gamma)$，多项式求值与共轭交换，得到 $a=k\operatorname{diag}(td_0)k^{-1}$。如果 $\gamma=\iota(x)$ 且 $x\in I'sI'$，对这个 $x$ 所给的 $k\in I$ 应用该式，即知 $a\in ItI$。

反向设 $a\in ItI$，$N_\sigma(a)=\gamma=\iota(x)$。扭曲对角化给出 $k\in I$ 与 $d$，满足 $a=k\operatorname{diag}(td)\sigma(k)^{-1}$。将此式与 $a=k\operatorname{diag}(td_0)k^{-1}$ 比较，知 $\sigma(k)$ 的每列都是 $k$ 对应列的非零标量倍。$k$ 的对角元 $e_i$ 为主单位，故把每列除以其对角元使 $k\operatorname{diag}(e)^{-1}$ 被 $\sigma$ 固定。由不动矩阵的下降引理取 $F'$ 上的 $g$，使 $\iota(g)=k\operatorname{diag}(e)^{-1}\in I$。由赋值等价得 $g\in I'$。同样 $(g\operatorname{diag}(s))^{-1}x$ 的像是 $\operatorname{diag}(e)N_\sigma(\operatorname{diag}(d))k^{-1}\in I$，故亦在 $I'$。因此 $x\in I'sI'$。 [固定矩阵沿域嵌入下降](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l45-exists_gl_map_eq_of_fixed) · [pro-Iwahori 的逆像判据](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriConjugation.lean#l24-map_mem_proiwahori_iff_of_isequiv)

最后，若 $\delta\in ItI$ 的扭范数也是 $\gamma$，对 $\delta$ 扭共轭的 $k,d$ 同样满足上面的 $a$ 表达。于是
\[
 a^{-1}\delta=k\operatorname{diag}(d_0^{-1}d)\sigma(k)^{-1}\in I.
\]
这给出所需陪集条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source&end=95#L47)

### L103 exists_v_entry_eq_one_of_mem_intGL

$k,k^{-1}$ 的各项赋值均至多 $1$。由于 $(k^{-1}k)_{mm}=1$，若每项 $(k^{-1})_{mr}k_{rm}$ 的赋值都小于 $1$，有限和的赋值也小于 $1$。因此某项赋值为 $1$，在两因子各至多 $1$ 的条件下，两者的赋值均为 $1$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source&end=105#L103)

### L112 sum_by_last_nonzero_coord

交换有限求和，先定末非零项 $j\ge m$。若 $I$ 中有指标大于 $j$，没有符合条件的向量。若 $I\subseteq[0,j]$，要求 $I\cup\{j\}$ 的坐标非零、$j$ 以上为零、其余任意。令 $q$ 为剩余域基数，则这些选择的乘积为 $q^N(1-q^{-1})^{|I\cup\{j\}|}/q^{|\{r:r>j\}|}$。每个向量贡献 $a_j$，故求和即得。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source&end=119#L112)

### L125 exists_line_orbit_sums

记 $P=\mathrm{blockParahoric}(\min m)$。设表示光滑，$x$ 被 $P$ 中第 $m$ 列在模极大理想下非对角项全零的元素固定，$\phi$ 是 Iwahori 不变的线性泛函。令 $q$ 为剩余域基数，从 $0$ 起编号，置 $a_j=(q-1)q^j\phi(\rho((m\,j))x)$。记 $\kappa$ 为 $P$ 的余域矩阵作用，$\pi(p)$ 为 $\kappa(p)$ 的第 $m$ 列。若 $\pi(p)=\pi(p')$，则 $p'^{-1}p$ 的第 $m$ 列约化为第 $m$ 个单位向量，故 $p'^{-1}p$ 固定 $x$。因此可在余域列上良定义 $X(\pi(p))=\rho(p)x$，对其余列置 $X=0$。由 $\pi(kp)=\kappa(k)\pi(p)$，映射 $X$ 与 $P$ 的作用相容。对指标集 $I$，令 $Y(I)$ 为在 $I$ 上坐标均非零的所有列的 $X$ 之和。

若某列在所有 $r\ge m$ 的坐标为零，则它不可能是 $\pi(p)$：逆矩阵单位项引理在 $p^{-1}$ 的第 $m$ 行和 $p$ 的第 $m$ 列给出成对单位的指标，而 $p^{-1}\in P$ 排除了 $r<m$。若列有最后非零指标 $j\ge m$，将其提升为整列，用它替换单位矩阵第 $j$ 列。行列式为提升的第 $j$ 项，故为单位，且约化矩阵上三角，所以属于完整 Iwahori。右乘交换 $m,j$ 的置换矩阵，结果在 $P$ 中且有指定的第 $m$ 列，因为 $j\ge m$ 使受限的前 $m$ 列保持不变。由 $\phi$ 的 Iwahori 不变性，该列贡献 $\phi(\rho((m\,j))x)$。因此按末非零项计数即可求出 $\phi(Y(I))$。 [矩阵与逆矩阵中成对的单位项](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean#l103-exists_v_entry_eq_one_of_mem_intgl) · [按末非零坐标计数](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean#l112-sum_by_last_nonzero_coord)

取 $y=Y(\varnothing)$，它被 $P$ 固定，因为 $P$ 只排列求和中的全部列，所以取平均后值不变，计数为 $\sum_{j\ge m}a_j$。取 $z=Y(\{m\})$。题中要求的子群中，每个剩余矩阵的第 $m$ 行只在 $m$ 处可能非零且该项必须非零，故保留第 $m$ 坐标非零的条件，因而固定 $z$。当 $i\ge m$，交换 $m,i$ 把 $z$ 送到 $Y(\{i\})$。计数中 $j=i$ 给出 $a_i$，而每个 $j>i$ 时 $|\{i,j\}|=2$，故各项多乘 $1-q^{-1}$。这给出另一公式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source&end=158#L125)
