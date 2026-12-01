# 标记轨道和定号轨道的计数相等

### L23 finsum_orbits_eq_zero_of_blocks

对每个代表 $p$，给定包含 $p$ 的块 $\pi(p)$。将块的等变条件用于 $z=1$，得到 $p\in\pi(q)$ 当且仅当 $\pi(p)=\pi(q)$，所以块构成分划且 $\Gamma$ 置换这些块。若轨道函数 $F$ 的支撑无限，按 finsum 的定义总和为零。否则把支撑中的点轨道按对应的块轨道分组。在每组内固定相交块 $B=\pi(s)$，令 $T=B\cap\{p:F([p])\ne0\}$，则这一组的点轨道恰是 $T$ 的像。对任意 $p\in T$，$z\mapsto zp$ 将 $B$ 的稳定子双射到 $T\to X/\Gamma$ 在 $[p]$ 的纤维。满射来自分划的等变性，单射来自 $p$ 的稳定子平凡。因 $T$ 有限且块和为零，等长纤维求和公式给出像上的和为零。最后把各组的和合并。 [等长纤维的求和公式](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean#l193-finsum_image_eq_zero_of_fibers) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTraceFormula%2FMarkedEqDefinite.lean&view=source&end=34#L23)

### L41 sum_countTerm_marked_eq_definite

令 $u(P)=0$ 当 $P$ 不可约，否则令 $u(P)=w(P)$。先证明任一符号条件 $\varepsilon$ 下，权 $u$ 的轨道和为零。对分裂处局部特征多项式 $P$，若它可分、可约且非单位，写 $P=AB$，其中 $A,B$ 互素且都非单位。由 Bézout 取 $rA+sB=1$，令 $q(P)=rA$，则 $P\mid q(P)^2-q(P)$，且 $q(P)$ 及 $1-q(P)$ 各与 $P$ 有非平凡公因子。其余情形取 $q(P)=0$。对局部矩阵 $g$ 令 $e=q(\operatorname{charpoly}g)(g)$，由 Cayley–Hamilton 得 $e^2=e$。参数映射 $A_g(Y)=1+eY(1-e)$ 从矩阵加法群到可逆矩阵群为同态，因为两个交叉项的乘积含 $(1-e)e=0$。

对三元组 $(xK,y,\mu)$，取 $g$ 为 $x^{-1}y^{-1}x$ 在分裂处的对偶分量。让 $Y$ 变化，以 $x\,\mathrm{conjAtSplit}(A_g(Y))$ 替代 $x$，得到一个块，其中 $Y=0$ 给回原点。共轭时 $q(\operatorname{charpoly}g)(g)$ 同样共轭。改用块内另一代表时，参数作平移，再按右侧 $K$ 因子共轭，这两步是双射。有理群作用也把块送到相应的块。故可用块轨道求和引理。在非零项中，稳定三元组的有理元素在该框架中属于 $K$，并固定特征反射，层级的整齐性 hN 因而使稳定子平凡。 [按块轨道求和](/proof/notes?file=src%2FLib%2FShimura%2FTraceFormula%2FMarkedEqDefinite.lean#l23-finsum_orbits_eq_zero_of_blocks)

块上符号与权重不变，Hecke 函数的分裂处因子变为 $a^{-1}ga$，其中 $a=A_g(Y)$。参数纤维是沿 $A_g$ 和 conjAtSplit 拉回 $K$ 的子群的陪集。该子群开。对应计数非零时，Hecke 支撑使 $a^{-1}ga$ 为整矩阵。把 $q(\operatorname{charpoly}g)(a^{-1}ga)=a^{-1}ea$ 作新参数，所得仍是 $a$，因为 $a=1+eY(1-e)$，故 $1+e(a^{-1}ea)(1-e)=a$。新参数属于整矩阵紧集的多项式像。紧集在开子群的陪集空间中只有有限像，故非零块项有限。 [紧集在开子群陪集空间中的有限像](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l148-finite_quotient_image_of_iscompact)

非零项的全局特征多项式可分且可约。对偶分量的特征多项式是它在局部域的像，仍可分；若它不可约，首一性会推出全局不可约。奇数维保证次数正，故局部多项式也非单位。由 q 的两个公因子条件及 isUnit_aeval_iff_isCoprime，$e$ 与 $1-e$ 都不是单位，故 $e\ne0,1$。尖点型条件给出 $j\in J$，其矩阵属于 $A_g$ 的像，且 $\chi(j)\ne1$。设 $D=q(\operatorname{charpoly}g)(jg)$，则 $D$ 与 $jg$ 交换，$De=e$、$(1-e)D=0$，这是将 $(jg)e=eg$、$(1-e)(jg)=g(1-e)$ 逐项代入多项式并用 $q(g)=e$ 得到的。写 $j=1+X$，$X=eX(1-e)$，便有 $D=e+eD(1-e)$。令 $d=A_g(D)=1+eD(1-e)$。由 $D(jg)=(jg)D$ 得 $(eD(1-e))g-g(eD(1-e))=-Xg$，故 $d jg=gd$，即 $jg=d^{-1}gd$。由于 $A_g$ 的像交换，参数平移 $Y\mapsto D+Y$ 使局部因子由 $a^{-1}ga$ 变为 $j\,a^{-1}ga$。把 $h_J$ 中作用于单位陪集向量的特征方程在相应陪集取系数，Hecke 值因此乘 $\chi(j^{-1})$。权重不变，所以块和等于自身乘 $\chi(j^{-1})\ne1$，从而为零。应用前一引理，两种符号下权 $u$ 的轨道和均为零。

对权 $w-u$，只须比较不可约特征多项式的项。对标记根 $\mu$，标记符号在 $v_0$ 的其余 $|n|-1$ 个根处为 $-1$，其余处为 $1$。因 $|n|$ 为奇数，所有符号的乘积为一。变号引理给出轨道双射，它固定 $y,\mu$，并把框架左乘一个与 $y$ 交换的矩阵。它保持 $x^{-1}y^{-1}x$，因而保持 Hecke 值。若 Hecke 值与权的乘积非零，支撑条件给出相似乘子与标量 Gram 框架。此时有符号框架条件与相应的符号型条件等价。一向用相似关系和根范数引理，两个方向都用 Lagrange 插值把特征反射写成逐根给定符号的多项式。双射把标记符号变为全正，故重编号后各项相同。两种无权支撑均有限，在这些支撑上逐项分解 $w=(w-u)+u$，加回两边为零的轨道和即可。 [改变特征根符号的双射](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean#l105-exists_hassigntype_mul_iff) · [相似关系与特征根的范数](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l275-issignedframeforsimilitude_and_root_norm) · [在有限无权支撑上求和](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l25-finsum_countterm_eq_sum) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTraceFormula%2FMarkedEqDefinite.lean&view=source&end=120#L41)
