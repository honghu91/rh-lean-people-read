# 收敛范围内的 Siegel–Weil 公式

用 theta 被积函数和零项的统一上界控制收敛，最后用 Hecke 最大值引理得到等式。 [数学证明 · theta 与零项的伸缩估计](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l126-theta_normalisedtorus_le) · [数学证明 · 零项的可和上界](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l135-exists_summable_zeroterm_bound) · [数学证明 · Hecke 最大值引理](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l19-eq_zero_of_le_tsum_zeroterm)

对 Weil 作用作商积分换元，给出误差泛函所需的 $U(T)$ 不变性。 [数学证明 · theta 积分的等变性](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean#l71-thetaintegral_pairweil)

### L20 siegel_weil

设 $E$ 是带有 Weil 数据的 CM 域，$S$ 完全分裂为 $p$ 个双曲平面，$T$ 的秩 $m$ 满足 $m>2p$。记 $\omega$ 为这对空间的 Weil 作用，$\theta$ 为有理点求和泛函，$dh$ 为 $[U(T)]$ 上的商测度，$v_T=\operatorname{vol}([U(T)])$。对 $S$ 的每个拉格朗日子空间 $L$，记 $\operatorname{ev}_L$ 为沿 $L$ 的零项泛函。要证这些泛函的算子范数可和，且对每个数据向量 $f$，下面左端的被积函数可积并满足等式

$$
\int_{[U(T)]}\theta(\omega(1,h)f)\,dh
=v_T\sum_L\operatorname{ev}_L(f).
$$

[Lean 源码 · 收敛条件和结论](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=24#L15)

**建立两侧的可积性。** 固定完整分解 $P$，其两组对偶标架为 $l,k$。对 $x\in\mathbb N^p$，令 $a_x$ 为在 $k$ 标架上用 $2_\infty^{x_i}$ 对角伸缩的 Levi 元，其中 $2_\infty$ 在无穷位等于 $2$、有限位等于 $1$。设 $d$ 为无穷位个数，并记

$$
A_x=2^{-dm\sum_i x_i}\omega(a_x,1).
$$

引用两个统一上界。在 $[U(T)]$ 上有可积函数 $N$，使 $|\theta(\omega(1,h)A_x f)|\le N(h)\|f\|$。在 拉格朗日子空间上有可和函数 $c$，使 $\|\operatorname{ev}_L\circ A_x\|\le c(L)$。取 $x=0$，即知 theta 项可积、零项算子范数可和。两侧之差给出连续线性泛函

$$
\ell_S(f)=v_T\sum_L\operatorname{ev}_L(f)-\int_{[U(T)]}\theta(\omega(1,h)f)\,dh .
$$

对 $U(T)$ 的作用取商积分时可作右平移，沿 $L$ 的零项在该作用下也不变，故 $\ell_S$ 在 $U(T)(\mathbb A_E)$ 下不变。 [引用引理 · theta 的统一可积上界](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l118-normalisedtorus "从这组定义或引理的第一条中文小节开始") · [引用引理 · 零项的统一可和上界](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l135-exists_summable_zeroterm_bound) · [Lean 源码 · 定义误差泛函](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=35#L25) · [Lean 源码 · 核对 $U(T)$ 不变性](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=93#L92)

**用低秩公式消去包含指定直线的零项。** 对 $\dim S$ 作强归纳。$\dim S=0$ 时唯一的零项等于 theta 常数，等式成立。现固定第 $i$ 条直线 $k_iE$，把它所在的双曲平面分出，记余空间为 $S_i$，零项算子为 $\rho_i$。包含 $k_iE$ 的 拉格朗日子空间恰好对应于 $S_i$ 的 拉格朗日子空间。这个对应把零项变为先取 $\rho_i$ 再取余空间的零项。因为 $\dim S_i=2p-2<m$，对 $\rho_i A_x f$ 应用归纳假设，将这部分零项的和换成 $S_i$ 的 theta 积分。于是

$$
\ell_S(A_x f)=
v_T\!\sum_{L\nsupseteq k_iE}\operatorname{ev}_L(A_x f)
+\int_{[U(T)]}
\left[\theta_{S_i}\bigl(\omega_{S_i}(1,h)\rho_i A_x f\bigr)
-\theta_S\bigl(\omega(1,h)A_x f\bigr)\right]dh .
$$

[引用引理 · 包含指定全各向同性子空间的零项对应](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l98-exists_lagrangian_equiv_containing) · [Lean 源码 · 低秩初始情形与归纳分解](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=51#L36)

**控制不包含 $k_iE$ 的零项。** 对这样的 $L$ 取标架 $k'$。由于 $L\cap k_iE=0$，可选一个线性映射 $Z$，满足 $Zk'=1$、$Zk_i=0$。所以把 $x_i$ 改成零，不改变 $Zk\,\operatorname{diag}(2_\infty^{x_j})$。由零项的局部估计，该项的模长至多 $R_L\|f\|2^{-dm x_i}$。当 $f$ 在紧集 $C$ 内、$x_i\to\infty$ 时，每项趋于零，其余坐标可以任意变化。整个子级数有统一可和上界 $c(L)\sup_{f\in C}\|f\|$，故也一致趋于零。 [引用引理 · 不改变投影标架的伸缩只留下归一化因子](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l174-exists_zeroterm_normalisedtorus_le) · [Lean 源码 · 可和控制与逐项衰减](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=91#L65)

**控制两个 theta 积分之差。** $\rho_i$ 是沿分出的双曲方向取加法商平均。在这个平均中，原 theta 值对应平移参数为零的值。Levi 作用公式把平均中的位移移到数据向量上，成为乘有 $(2_\infty^{x_i})^{-1}$ 的 Heisenberg 平移。具体地，对 $h$ 固定，取平移所用的坐标线性映射 $B_h$，以及加法商的紧覆盖 $\Omega$。定义

$$
W(a,h)=\sup_{b\in\Omega,\ f\in C}
\|\varrho(B_h(ab))f-f\| .
$$

连续性和紧性给出 $a\to0$ 时 $W(a,h)\to0$。酉性给出 $W(a,h)\le2\sup_C\|f\|$，故控制收敛给出 $\int N(h)W(a,h)\,dh\to0$。对给定误差，先选正整数 $M$，使其有限阿代尔分量落入这个极限所需的零邻域。乘 $M$ 是加法商的自同构，故 $M\Omega$ 仍覆盖加法商，而有理周期允许用这组代表计算平均。实际参数为 $a=M(2_\infty^{x_i})^{-1}$。其有限分量符合所选邻域，无穷分量则随 $x_i$ 增大而进入相应邻域。对各代表用 theta 的统一上界，并对商及 $h$ 积分，得积分差一致趋于零。结合零项的估计，$\ell_S(A_x f)\to0$ 对 $f\in C$ 一致，只需一个固定的 $x_i\to\infty$。 [引用引理 · 沿标架取零项的商平均](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l556-spacesplittingzeroterm "从这组定义或引理的第一条中文小节开始") · [引用引理 · Levi 的坐标作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSplitting.lean#l325-spacesplittingsourceterm_levi) · [数学证明 · 有限阿代尔的零邻域](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l95-mem_nhds_zero_finadele_iff) · [Lean 源码 · 紧集上一致的控制收敛](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=64#L52) · [Lean 源码 · 用有理周期和 Levi 公式估计商平均](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=80#L67)

**把尖端衰减变成全群上的上界。** Siegel 集分解写 $g=\gamma a_x\kappa$，其中 $\gamma$ 有理，$\kappa$ 在一个固定紧集中。$\theta$ 在有理酉元下不变，有理酉元也置换全部零项，所以 $\gamma$ 可从误差中消去。真空向量 $v$ 的标准零项在每个 $\kappa$ 处非零，因此

$$
\left\{\frac{\omega(\kappa,1)f}
{|\operatorname{ev}_{P.\mathrm{lagrangian}}(\omega(\kappa,1)v)|}:\kappa\in\Omega_0\right\}
$$

是紧集。将一致收敛用于这个紧集。如果某个 $x_i$ 超过对应阈值，便得到

$$
|\ell_S(\omega(a_x\kappa,1)f)|
\le 2^{dm\sum_i x_i}
|\operatorname{ev}_{P.\mathrm{lagrangian}}(\omega(\kappa,1)v)|.
$$

右边是 $a_x\kappa$ 处标准真空零项的模长，由 Levi 的零项变换公式可知。恢复 $\gamma$ 后，它是 $g$ 处某个真空零项的模长，因而至多所有真空零项模长之和。如果所有 $x_i$ 都在各自的有限范围内，$a_x\kappa$ 落在有限个紧集的并内，误差有统一上界。合并两种情形，对每个 $f$，以下表达式随 $g$ 变化有上界：

$$
|\ell_S(\omega(g,1)f)|-\sum_L|\operatorname{ev}_L(\omega(g,1)v)|.
$$

此时可用 Siegel 集文件中的 Hecke 最大值引理。它以 $U(T)$ 不变性、零项绝对收敛和上述上界为前提，推出 $\ell_S=0$。这就完成归纳。 [引用引理 · Siegel 集分解](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l102-exists_siegel_set) · [引用引理 · 真空零项非零和 Levi 缩放](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FZeroTermHeight.lean#l150-norm_zeroterm_parabolic_mul "从这组定义或引理的第一条中文小节开始") · [引用引理 · Hecke 最大值引理](/proof/notes?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelSets.lean#l19-eq_zero_of_le_tsum_zeroterm) · [Lean 源码 · 阈值以外与紧集内的上界和结论](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=109#L92)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FFormula%2FSiegelWeilFormula.lean&view=source&end=109#L20)
