# theta 函数的平移界、下降与范数乘性

### L17 IsHermitianAction.torsionAction

若非零自然数 $n$ 满足 $nx\in L$，则 $nF(a)x=F(a)(nx)$ 也在 $L$，因为 $F(a)$ 保持格。因此同一个 $n$ 见证 $F(a)x$ 是模格扭点。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=18#L17)

### L22 IsHermitianAction.normShift_comm

将归一化平移展开为通常扭平移乘规范乘子的逆。两个标量可交换并提出，余下交换公式正是 thetaShift_comm，因子为 $B$ 的 Riemann 相位。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=23#L22)

### L25 IsHermitianAction.multiplier_sq

对格点 $l$，格稳定性给出 $F(\beta)l\in L$。把相应格点代入 exp_riemannForm_pow_eq_one，得到规范乘子在 $l$ 上的平方为 $1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=26#L25)

### L28 IsHermitianAction.isAmpleType

用 h 给出的 Appell–Humbert 条件，并由 Hermitian 形式的实部正性应用 isPosRiemann_of_re_pos。规范乘子平方在格上恒为 $1$，故阶条件可取指数 $2$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=29#L28)

### L34 IsHermitianAction.sizeAt_add

用 sizeAt_thetaShift 把 $x+w$ 处的大小改写成先按 $w$ 扭平移、再在 $x$ 处评估的大小。展开归一化因子和 sizeAt，普通扭平移与两次归一化平移的差只剩 Riemann 指数的赋值，它由 valuation_exp_riemannForm 为 $1$，因此得到两次归一化后在零处的赋值。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=36#L34)

### L38 IsHermitianAction.sizeAt_eq_normShift

在 sizeAt_add 中令第二个平移点为零。零处规范乘子与扭平移都为单位，故内层平移可以删去。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=39#L38)

### L43 IsHermitianAction.mem_torsionPoints

$F(c)^{-1}L$ 包含 $L$，相对指数为对应有限商的正基数。有限商的基数杀死每个元素，由 nsmul_relIndex_mem 得该整数倍落回 $L$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=44#L43)

### L46 IsHermitianAction.torsionAction_surjective

给定 $y$，取 $x=F(c)^{-1}y$。若 $ny\in L$，则 $nx$ 属于 $F(c)^{-1}L$，由 mem_torsionPoints 知 $nx$ 为模格扭点，再将其非零消去整数乘以 $n$，得到 $x$ 为模格扭点。最后 $F(c)x=y$，故满射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=48#L46)

### L54 IsHermitianAction.normShift_map_eq_map_star

逐点展开归一化平移。变量的平移由 $F(c)F(d)^{-1}$ 把 $F(d)w$ 送成 $F(c)w$；因 $d=\bar c$ 且 $F(d)$ 与 $F(c)$ 互为 Hermitian 伴随，Riemann 形式的指数项和含 $F(\beta)$ 的规范乘子也相同。标量作用的各算子可交换，遂得函数等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=56#L54)

### L63 IsHermitianAction.exists_sum_normShift_eq_smul

记 $U_x$ 为归一化平移，$K_d=F(d)^{-1}L/L$。构造线性算子 $Q(t)=\sum_{z\in K_d}U_{F(d)z}(t\circ F(c)\circ F(d)^{-1})$，以商代表元计算。各项全纯。利用伴随换元等式，再用有限平移特征和的平凡特征情形，得 $Q$ 保持规范 theta 空间。要与对偶格上的 $U_a$ 交换，先移过平移，再用伴随换元等式。相关 Riemann 相位为 $1$，而 $F(d)a-a\in L$，故最后的平移在规范 theta 空间上等于 $U_a$。theta 空间的 Schur 引理给出 $Q(t)=\mu t$。 [有限平移特征和](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean#l104-ishermitianactionnormshift_sum_eq_char_smul) · [theta 空间的 Schur 引理](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l212-isappellhumbertschur_lemma)

在 $F(d)x$ 处评估，乘 theta 共轭核并按 poincareSeries_spec 取商上的平均。被积函数由周期性可沿 $F(d)$ 换元。将有限和移到积分外，每一项的平均由 quotMean_translate 换回零平移的平均。展开归一化平移及 poincareSeries_add，得到 $\mu=|K_d|\operatorname{mean}_L(x\mapsto P(F(d)x,F(c)x))$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=85#L63)

### L90 IsHermitianAction.hasShiftBound_one_of_ker

由 of_isPosRiemann_sub，只须对 $B$ 的规范 theta 函数 $f$ 证明结论。记 $\phi(x)=B.\operatorname{sizeAt}(v,f,x)$，$M=\sup_x\phi(x)$，$S=\sup_x\phi(x)\phi(x+w)$。先计算 L63 中 $c,d$ 互换的两个标量。复合两个平移和后，换序并用 normShift_sum_eq_char_smul。对 $K_d$ 的非零类，其在 $K_c$ 上的配对特征非平凡，所以内和为零。具体地，若它平凡，对任意 $l\in L$ 以 $F(c)^{-1}l$ 代入平移和，得到 $F(c)z$ 在对偶格；用 $F(d)$ 在对偶格商上的恒等条件和 $F(c)F(d)z\in L$ 得 $F(c)z\in L$，再由 $c,d$ 互素推出 $z\in L$。零类项给出核的基数。取一个在某点非零的规范 theta 函数以消去其值；在 Poincaré 级数中以 $l\mapsto-l$ 做换元，把交换 $c,d$ 的平均识别成共轭。结合 card_mulKernel 及 isSelfAdjoint_quotMean_pow 的四次幂共轭恒等式，得到 $\mu^8=\det(F(d))^8$。由于 $v(\det F(d))=1$，有 $v(\mu)=1$。

若 $\zeta^{p^n}=1$，则 $\zeta$ 是赋值单位。在赋值整数环中用 add_pow_prime_pow_eq' 展开 $(\zeta-1)+1$，得 $p$ 整除 $(\zeta-1)^{p^n}$，所以 $v(\zeta-1)\le v(p)^{1/p^n}<1$。取 Bézout 关系 $\alpha c+\gamma d=1$。因 $F(c)w\in L$，$F(d\gamma)w\equiv w\pmod L$。对 L63 的恒等式在零处施以 $U_{F(d)q}U_{F(d\gamma)w}-U_{F(d)q}$。移过求和项时出现的相位在 $p^n$ 次幂下为 $1$，因为 $p^nw\in L$ 且相关格点与扭点的规范相位为 $1$。因此用非阿基米德有限和不等式，上述差的赋值至多 $v(p)^{1/p^n}M$。两项各自的赋值在消去 $v(\mu)=1$ 后为 $\phi(F(d)q)$ 和 $\phi(F(d)q+w)$，用 sizeAt_add 及大小模格不变性识别。其积至多 $S$，结合超度量不等式得到 $\phi(F(d)q)\le\max(\sqrt S,v(p)^{1/p^n}M)$。由 torsionAction_surjective 取上确界。若 $M>\sqrt S$，右边两项均小于 $M$，矛盾。因此 $\phi(y)^2\le S$ 对每个 $y$ 成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=135#L90)

### L142 IsHermitianAction.hasShiftBound_descent

对拉回形式 $F(c)^*B$，同一格作用及伴随关系仍成立，正性来自 $F(c)$ 单射。用 of_isPosRiemann_sub，可只处理这个拉回形式的规范 theta 函数 $t$。写 $K=F(c)^{-1}L/L$，对 $K$ 的每个特征 $\xi$ 构造 $s_\xi=\sum_{k\in K}\xi(-k)U_{F(c)k}(t\circ F(c)^{-1})$。归一化平移与这个换元相容。由 normShift_sum_eq_char_smul，$s_\xi$ 是 $B$ 的 theta 函数，乘子为规范乘子乘 $l\mapsto\xi([F(c)^{-1}l])$，其阶整除 $2|K|$。特征正交给出 $\sum_\xi s_\xi=|K|(t\circ F(c)^{-1})$，故大小的平方估计损失因子 $v(|K|)^{-2}$。

对每个 $s_\xi$ 用题设在 $F(c)w$ 方向的常数 $D$，再用 $F(c)$ 在扭点上的满射性，将乘积上确界写回拉回形式的变量。展开该乘积为关于 $i,j\in K$ 的双和，特征系数赋值为 $1$。对应的 $t$ 大小分别在 $x+i$ 与 $x+w+j$，而差去 $w$ 为 $j-i$，被 $F(c)$ 送入 $L$。故以假设 G 和 mul_le_iSup_of_hasShiftBound，将每项都压在拉回形式沿 $w$ 的同一乘积上确界之下。用超度量不等式合并，得到要求的 $D\,v(|K|)^{-2}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=170#L142)

### L179 IsHermitianAction.eventually_hasShiftBound

在度数 $2B$、乘子为规范乘子的平方的有限维 theta 空间上，记 $e_y$ 为按 $y$ 扭平移后在零处取值的线性泛函。允许使用满足 $\operatorname{HasShiftBound}(2B,2y-w,1)$ 的 $y$。若一函数被这些 $e_y$ 全部杀死，则它在所有可选 $y=(z+w)/2$ 处为零，其中 $z\in F(c)^{-1}L$ 且 $F(c)^{-1}$ 任意小。用 G 和 eq_zero_of_small_mesh 对连续函数 $z\mapsto f((z+w)/2)$ 得该函数恒零。因而这些核的交包含于 $\ker e_0$，有限维对偶张成判据将 $e_0$ 写成有限个这些 $e_y$ 的线性组合。取 $C$ 至少为这些系数的赋值上界。

给定 $B$ 的大小所来自的 theta 函数 $f$ 和 $x$，把此组合用于 $y\mapsto\exp(-B(x,x))f(x-y)f(x+y)$。用格的变换式看出它在 $2B$ 的上述空间。展开 $e_y$ 并取赋值，得到 $\phi(x-y)\phi(x+y)$。两点差去 $w$ 为 $2y-w$，所以以允许条件和 mul_le_iSup_of_hasShiftBound 把每项界在 $\sup_z\phi(z)\phi(z+w)$ 以下。超度量不等式合并各项，给出 $\phi(x)^2\le C\sup_z\phi(z)\phi(z+w)$。有限系数界只依赖 $B,w$，故所有充分大的 $C$ 都可用。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=197#L179)

### L202 IsHermitianAction.hasMultiplicativeNorm_of_frequently

两个大小之积的上确界至多各自上确界之积，只需反向。给定两个扭点 $x,y$，写 $w=y-x$。用 G 选择 $c$，其逆线性算子足够小，使 $B- (F(c)^{-1})^*(2B)$ Riemann 正，并使 $F(c)$ 核上的每个方向在各度数都具有常数 $1$。拉回正性给出 $F(c)^*B-2B$ 正，其正整数倍也正。

固定非零整数 $n$ 使 $nw\in L$。对任意度数 $A$ 选充分大的 $m$，使 $mB-A$ 为 Riemann 正。在 $mB$ 上同时考虑所有模 $L$ 被 $n$ 消去的方向。它们只有有限个模格类，位移界只依赖模格类，故 L179 给出同一个有限常数。$F(c)$ 保持 $L$，所以也保持这个方向族。L142 以同一损失因子 $v(|K_c|)^{-2}$ 将此族在 $mB$ 上的任何共同界传到双倍度数。由倍增引理，这一损失因子本身已可作共同界。借 $mB-A$ 的正性传到 $A$，便得到固定方向 $w$ 在所有度数上的一个共同界。再用倍增引理，这次指标遍历所有度数，因双倍度数也包括其中，损失因子为 $1$。所以 $w$ 在所有度数都具有常数 $1$。用乘积上确界引理，取目标位移为零，得 $\phi(x)\psi(y)\le\sup_z\phi(z)\psi(z)$。对 $x,y$ 依次取上确界。 [固定阶数的模格扭点类有限](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean#l92-finite_range_nsmul_torsion) · [位移界的倍增引理](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean#l118-latticeformhasshiftboundof_doubling) · [从位移界推得乘积上确界](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean#l153-mul_le_isup_of_hasshiftbound) · [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=217#L202)

### L227 hasMultiplicativeNorm_of_expanding

依 hasMultiplicativeNorm_of_frequently，只须对假设给出的每个 $c$ 证其核方向在任意度数 $A$ 有常数 $1$。$c\mid p^k$ 且 $p^k\ne0$，故 $c\ne0$。选充分大的正整数 $i\equiv n\pmod p$，使 $iB-A$ 为 Riemann 正；这与模同余类中有任意大的整数相容。$R/(ni)$ 有限，且 $p\nmid ni$，所以 $c$ 在商中为单位，因而有正次幂 $c^j\equiv1\pmod {ni}$。同余取共轭仍成立。由 $c$ 与 $\bar c$ 互素且 $c$ 非单位，得两边的同次幂不同并仍互素。$iB$ 的对偶格中任一点乘 $ni$ 后落回 $L$，故这些幂在其对偶格商上都作用为恒等。$v(\det F(\bar c^j))=1$ 由乘性。若 $F(c)y\in L$，则 $F(c^j)y\in L$，且由 $c\mid p^k$ 得 $p^ky\in L$。这样满足 hasShiftBound_one_of_ker 的全部条件，对 $iB$ 应用该引理即给出度数 $A$ 的界。将此构造用于任意小的逆算子，得到范数乘性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FPeakContraction.lean&view=source&end=243#L227)
