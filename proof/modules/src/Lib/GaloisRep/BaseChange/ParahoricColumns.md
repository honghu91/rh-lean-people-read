# Iwahori 双陪集匹配及余域列向量计数

### L21 map_mem_proIwahori_iff_of_isometry

由 $\sigma$ 保持赋值，拉回的赋值与原赋值相同。map_mem_proIwahori_iff_of_isEquiv 因而将矩阵在 $\sigma$ 下的成员条件与原条件等同。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source&end=22#L21)

### L24 v_ringHom_pow_apply

对 $i$ 归纳。$i=0$ 时为恒等映射。后继幂是 $\sigma$ 与前一幂的复合，对外层 $\sigma$ 用保赋值假设，再用归纳假设。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source#L24)

### L35 exists_coboundary_proIwahori

写 $S_l=s\sigma(s)\cdots\sigma^{l-1}(s)$，$S_0=1$，取矩阵
\[
 T=\sum_{l=0}^{p-1}\sigma^l(c)S_l.
\]
每个 $S_l$ 都在 pro-Iwahori，因为 $\sigma$ 保持该子群。整系数 $\sigma^l(c)$ 使 $T$ 的各项整，且其模极大理想的下三角系数为零。对角元在模极大理想下等于系数之和 $1$，所以 $T$ 在约化中上三角且对角为 $1$，由 exists_proIwahori_coe_eq 给出可逆的 pro-Iwahori 元素 $t$。左乘 $s$ 与 $\sigma$ 的复合将求和项循环平移，末项用 $\sigma^p(c)=c$ 和 $S_p=1$ 接回首项。故 $s\sigma(t)=t$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source&end=42#L35)

### L47 proIwahori_doubleCoset_match

记 $I,I'$ 为两边 pro-Iwahori 群，$N_\sigma$ 为长度 $p$ 的扭范数。由 $\sigma^p=1$ 且 $p>0$，矩阵上的 $\sigma$ 满射。对 $ItI$ 中的 $\delta$，由 exists_twisted_conj_diag 取 $k\in I$、$\operatorname{diag}(d)\in I$，使 $k^{-1}\delta\sigma(k)=\operatorname{diag}(td)$。取扭范数并消去中间因子，得到 $k^{-1}N_\sigma(\delta)k=\nu_d$，其中 $\nu_d=N_\sigma(\operatorname{diag}(td))=\operatorname{diag}(\rho_d(i))$。对 $I'sI'$ 中的 $x$，用无扭曲的同一对角化写成 $\operatorname{diag}(se)$ 的 $I'$ 共轭。其 $e_i$ 为主单位，沿 $\iota$ 保持此性质，再用主单位的范数满射选择 $d_i$ 使 $N_\sigma(d_i)=\iota(e_i)$。由 $\iota(\operatorname{diag}(s))=N_\sigma(\operatorname{diag}(t))$，$\iota(x)$ 亦为某个 $\nu_d$ 的 $I$ 共轭。

由 $P$ 的来源，选定某个 $d_0$ 使 $P$ 是 $\nu_{d_0}$ 的特征多项式。$\rho_d(i)$ 的赋值为 $v(t_i)^p$，因为 $v(d_i)=1$ 且 $\sigma$ 保赋值。因此 $\rho_d(i)=\rho_{d_0}(j)$ 必有 $i=j$。特别地 $\rho_{d_0}(i)$ 互异，插值得多项式 $z$ 使 $z(\rho_{d_0}(i))=t_i(d_0)_i$。各 $\rho_{d_0}(i)$ 是范数，故由 $\sigma^p=1$ 为 $\sigma$ 所固定。在这些点求 $N_\sigma(z)$，可以把系数的 $\sigma$ 迭代移到求值后，得到 $N_\sigma(t_i(d_0)_i)=\rho_{d_0}(i)$。由互素线性因子，$P$ 整除 $N_\sigma(z)-X$。

若 $k^{-1}\gamma k=\nu_d$ 且 $\gamma$ 的特征多项式为 $P$，则每个 $\rho_d(i)$ 是某个 $\rho_{d_0}(j)$，由上面的赋值比较只能是同下标。因 $a=z(\gamma)$，多项式求值与共轭交换，得到 $a=k\operatorname{diag}(td_0)k^{-1}$。如果 $\gamma=\iota(x)$ 且 $x\in I'sI'$，对这个 $x$ 所给的 $k\in I$ 应用该式，即知 $a\in ItI$。

反向假定 $a\in ItI$，$N_\sigma(a)=\gamma=\iota(x)$。对 $a$ 作扭共轭得到 $k\in I$、$d$，再用上式比较两种 $a$ 的表达，知 $\sigma(k)$ 是 $k$ 的每一列乘以一个非零标量。$k$ 的对角元 $e_i$ 是主单位，故 $k\operatorname{diag}(e)^{-1}$ 被 $\sigma$ 固定。用 exists_gl_map_eq_of_fixed，得到 $F'$ 上的 $g$ 使 $\iota(g)=k\operatorname{diag}(e)^{-1}$。$\iota(g)$ 属 $I$，由赋值等价，$g\in I'$。同样 $(g\operatorname{diag}(s))^{-1}x$ 的像为 $\operatorname{diag}(e)N_\sigma(\operatorname{diag}(d))k^{-1}\in I$，故也在 $I'$。这给出 $x\in I'sI'$。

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

记 $P=\mathrm{blockParahoric}(\min m)$，$\kappa$ 为其剩余域上的矩阵作用，$\pi(p)$ 为 $\kappa(p)$ 的第 $m$ 列。若 $\pi(p)=\pi(p')$，则 $p'^{-1}p$ 的第 $m$ 列模极大理想是第 $m$ 个单位向量，由假设它固定 $x$。因此在余域列上良定义 $X(\pi(p))=\rho(p)x$，对不出现的列置 $X=0$。由 $\pi(kp)=\kappa(k)\pi(p)$，它与 $P$ 的作用相容。对指标集 $I$，令 $Y(I)$ 为在 $I$ 上坐标都非零的列的 $X$ 之和。

若某列在所有 $r\ge m$ 都为零，则它不可能是 $\pi(p)$。用 exists_v_entry_eq_one_of_mem_intGL 在 $p^{-1}$ 第 $m$ 行和 $p$ 第 $m$ 列得到成对单位的指标，而 $p^{-1}\in P$ 排除了 $r<m$。若列有最后非零指标 $j\ge m$，将它提升为整列，替换单位矩阵的第 $j$ 列。所得矩阵行列式为提升的第 $j$ 项，故为单位，其第 $j$ 列在 $j$ 以下为零模极大理想，故属于完整 Iwahori。乘以交换 $m,j$ 的置换矩阵后得到所需第 $m$ 列。由 $\phi$ 的 Iwahori 不变性，这个列的贡献为 $\phi(\rho((m\,j))x)$。因此 $\phi(Y(I))$ 由 sum_by_last_nonzero_coord 给出。

取 $y=Y(\varnothing)$，它被 $P$ 固定，因为 $P$ 只排列求和中的全部列，所以取平均后值不变，计数为 $\sum_{j\ge m}a_j$。取 $z=Y(\{m\})$。题中要求的子群中，每个剩余矩阵的第 $m$ 行只在 $m$ 处可能非零且该项必须非零，故保留第 $m$ 坐标非零的条件，因而固定 $z$。当 $i\ge m$，交换 $m,i$ 把 $z$ 送到 $Y(\{i\})$。计数中 $j=i$ 给出 $a_i$，而每个 $j>i$ 时 $|\{i,j\}|=2$，故各项多乘 $1-q^{-1}$。这给出另一公式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean&view=source&end=158#L125)
