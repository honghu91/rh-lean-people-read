# 标记轨道和定号轨道的计数相等

### L23 finsum_orbits_eq_zero_of_blocks

取 $z=1$，由 $p\in\pi(p)$ 得 $p\in\pi(q)$ 当且仅当 $\pi(p)=\pi(q)$。所以这些块构成分划，且 $\Gamma$ 作用置换各块。若 $F$ 的支撑无限，按 finsum 的定义总和为零。否则将支撑中的轨道按其代表的块所属的块轨道分组。固定一个相交的块 $B=\pi(s)$，令 $T=B\cap\{p:F([p])\ne0\}$。组中的轨道恰是 $T$ 的像。对任意 $p\in T$，$z\mapsto zp$ 将 $B$ 的稳定子双射到 $T\to X/\Gamma$ 在 $[p]$ 的纤维。满射来自分划的等变性，单射来自 $p$ 的稳定子平凡。故各纤维同样大且非空。由 finsum_image_eq_zero_of_fibers，给定的 $T$ 上的零和使像上的和为零。最后对所有组用 Finset.sum_cancels_of_partition_cancels。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTraceFormula%2FMarkedEqDefinite.lean&view=source&end=34#L23)

### L41 sum_countTerm_marked_eq_definite

令 $u(P)=0$ 当 $P$ 不可约，否则令 $u(P)=w(P)$。先证明任一符号条件 $\varepsilon$ 下，权 $u$ 的轨道和为零。对分裂处局部特征多项式 $P$，若它可分、可约且非单位，写 $P=AB$，其中 $A,B$ 互素且都非单位。由 Bézout 取 $rA+sB=1$，令 $q(P)=rA$，则 $P\mid q(P)^2-q(P)$，且 $q(P)$ 及 $1-q(P)$ 各与 $P$ 有非平凡公因子。其余情形取 $q(P)=0$。对局部矩阵 $g$ 令 $e=q(\operatorname{charpoly}g)(g)$，由 Cayley–Hamilton 得 $e^2=e$。参数映射 $A_g(Y)=1+eY(1-e)$ 从矩阵加法群到可逆矩阵群为同态，因为两个交叉项的乘积含 $(1-e)e=0$。

对三元组 $(xK,y,\mu)$，取 $g$ 为 $x^{-1}y^{-1}x$ 在分裂处的对偶分量，以 $x\,\mathrm{conjAtSplit}(A_g(Y))$ 替代 $x$ 得到一块，$Y=0$ 给原点。共轭时 $q(\operatorname{charpoly}g)(g)$ 同样共轭。换用块内新代表及其右侧 $K$ 因子时，块参数因而作共轭及平移的双射；有理群作用也只将块送到相应的块。这验证 finsum_orbits_eq_zero_of_blocks 的等变条件。非零项满足符号条件，稳定三元组的有理元素在框架中属于 $K$ 且固定特征反射，故由层级整齐性 hN 稳定子平凡。

在此块上，符号与权重保持不变，Hecke 函数中的局部因子变为 $a^{-1}ga$，其中 $a=A_g(Y)$。参数纤维是 $A_g$ 与 conjAtSplit 拉回 $K$ 所得子群的陪集，该子群开。若对应计数非零，Hecke 支撑条件使 $a^{-1}ga$ 为整矩阵。取 $q(\operatorname{charpoly}g)(a^{-1}ga)$ 作新参数，给出同一个 $a$。具体地，因 $a=1+eY(1-e)$，将 $a^{-1}ea$ 代入 $1+e(\cdot)(1-e)$ 恢复 $a$。新参数属于整矩阵紧集的多项式像，因此由 finite_quotient_image_of_isCompact，该块中非零项只有有限多个。

非零项的全局特征多项式可分且可约。对偶分量的特征多项式是它在局部域的像，仍可分；若它不可约，首一性会推出全局不可约。奇数维保证次数正，故局部多项式也非单位。由 q 的两个公因子条件及 isUnit_aeval_iff_isCoprime，$e$ 与 $1-e$ 都不是单位，故 $e\ne0,1$。尖点型条件给出 $j\in J$，其矩阵属于 $A_g$ 的像，且 $\chi(j)\ne1$。设 $D=q(\operatorname{charpoly}g)(jg)$，则 $D$ 与 $jg$ 交换，$De=e$、$(1-e)D=0$，这是将 $(jg)e=eg$、$(1-e)(jg)=g(1-e)$ 逐项代入多项式并用 $q(g)=e$ 得到的。写 $j=1+X$，$X=eX(1-e)$，便有 $D=e+eD(1-e)$。令 $d=A_g(D)=1+eD(1-e)$。由 $D(jg)=(jg)D$ 得 $(eD(1-e))g-g(eD(1-e))=-Xg$，故 $d jg=gd$，即 $jg=d^{-1}gd$。由于 $A_g$ 的像交换，参数平移 $Y\mapsto D+Y$ 使局部因子由 $a^{-1}ga$ 变为 $j\,a^{-1}ga$。把 $h_J$ 中作用于单位陪集向量的特征方程在相应陪集取系数，Hecke 值因此乘 $\chi(j^{-1})$。权重不变，所以块和等于自身乘 $\chi(j^{-1})\ne1$，从而为零。应用前一引理，两种符号下权 $u$ 的轨道和均为零。

对权 $w-u$，只须比较不可约特征多项式的项。对标记根 $\mu$，标记符号在 $v_0$ 的其余 $|n|-1$ 个根处为 $-1$，其余处为 $1$。因 $|n|$ 为奇数，总乘积为一。由 exists_hasSignType_mul_iff 得轨道双射，由保持 $y,\mu$ 并左乘一个与 $y$ 交换的矩阵来移动框架。它保持 $x^{-1}y^{-1}x$，因而保持 Hecke 值。若 Hecke 值与权的乘积非零，支撑条件给出相似乘子与标量 Gram 框架。证明此时 IsSignedFrame 对任一符号条件等价于相应的 HasSignType 时，一向用 similitude_and_root_norm 取得根范数和相似条件，两向用 Lagrange 插值把特征反射写成逐根给定符号的多项式。双射正把标记符号变为全正，所以重编号后各项相同。最后由两个无权支撑有限，用 finsum_countTerm_eq_sum 在这些支撑上逐项分解 $w=(w-u)+u$，合并结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTraceFormula%2FMarkedEqDefinite.lean&view=source&end=120#L41)
