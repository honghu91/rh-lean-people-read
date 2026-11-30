# 递归选择三角 Taylor–Wiles 素数

### L24 exists_isPrimeTriangle

设 $E$ 是稳定无分歧的 CM 域，嵌入导子为 $N$ 的圆分域，至少有四个无穷位点，$N+t<y$，且 $\ell\le y^2$ 或 $h=0$。假定 $\chi_\ell(\gamma)^a-1\mid\ell^h$ 对每个 $0<a<t$ 成立。另给可接受的 Frobenius 数据集合 $W$。对任意 $\nu$ 和目标 $g$，假定存在圆分核元素 $\delta$，使 $\delta^{\ell^\nu}g$ 处的 Frobenius 滤子包含 $W$。目标是先确定有限有序指标和类型，再对任意 $\nu>0$ 选 Taylor–Wiles 位点。其范数均为 $1\bmod\ell^\nu$，Frobenius 数据属于 $W$，且对分离元素 $\gamma^{-1}$ 满足指数 $yh$、成本 $y^{22}h$ 的三角条件。 [Frobenius 滤子](/proof/notes?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean#l58-mostfrobeniiat) · [三角素数的条件](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l152-isprimetriangle) · [Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=30#L18)

**确定指标和模数。** 取检测点集 $P$，它检测无辅助分歧的 Tate 余循环。新素数指标取 $(e,i)$，其中 $0<e<t$、$i\in P$，按先 $e$ 后 $i$ 排序。两个不同 Tate 字符在 $\gamma^{-1}$ 处的差是单位乘某个 $\chi_\ell(\gamma)^a-1$，故每个差整除 $\ell^h$。对任一固定类型，与其余类型的 $t-1$ 个差的乘积再乘 $(\ell^h)^3$，仍整除 $\ell^{yh}$，因为 $t+2\le y$。由 $4\mid\chi_\ell(\gamma)-1$，且 $\chi_\ell(\gamma)-1$ 整除每个 $\chi_\ell(\gamma)^e-1$，该乘积中三份额外因子足以吸收 $4(\chi_\ell(\gamma)^e-1)^2$。 [Tate 余循环的有限检测点](/proof/notes?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean#l19-exists_detecting_points_cocycles) · [圆分值之差被四整除](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l169-four_dvd_cycchar_sub_one) · [Lean 源码 · 指标和字符分离](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=43#L31)

**构造当前指标的互反函数。** 设更早素数及其函数已选定。对当前型 $e$，考虑圆分核元素在更早同型函数上的求值向量，其整像是自由模，秩至多更早同型指标数。用互反函数存在定理，让新函数 $z_j$ 在实现这个像的一组基向量的群元素上为零。它的互反前提要求待测偶类在更早同型 Frobenius 上也为零。定理另外给一个圆分核元素，在新函数上取单位值。减去实现基向量的组合，可得旧同型函数均为零且新函数仍取单位的求值向量。 [Lean 源码 · 递归中的互反函数](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=66#L44) · [互反函数的构造](/proof/notes?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean#l48-exists_islaw)

在模 $\ell^\nu$ 的圆分核上，用 $\gamma$ 共轭，在型 $d$ 的互反函数上按 $\chi_\ell(\gamma)^{d+1}$ 缩放。用整数代表表示这些标量，逐个对其他类型施加插值算子。每一步以 $\gamma$ 共轭后的求值向量减去旧向量的适当倍数，所以仍由圆分核元素实现。与该型匹配的旧函数值被消去。所得元素记作 $u$，它在所有旧函数上取零，$z_j(u)$ 则是当前型与其他型的字符差的乘积再乘一个单位。 [Lean 源码 · 消去不同型的旧关系](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=73#L67)

**选取实际 Frobenius。** 对当前检测点 $i$，记 $g_i=(\gamma^{-1}i)^{-1}(i\gamma^{-1})$。它在圆分核内。将候选元素取为

$$
\delta^{\ell^\nu}g_i g_i^c\,u/(u^c),
$$

其中 $\delta$ 由 $W$ 的滤子条件选定。各因子在模 $\ell^\nu$ 的圆分核内，故可用加性求值。对模 $\ell^\nu$ 的函数，第一因子的值为零。对奇函数 $z_j$，$g_i g_i^c$ 的值相消，$u/(u^c)$ 的值为 $2z_j(u)$，较早的奇函数在候选元素上为零。对无辅助分歧的偶余循环，$u/(u^c)$ 的值相消，$g_i g_i^c$ 的值是 $2c(g_i)$。为在同一个邻域内保持所有这些偶余循环的值，先将它们与到 $\mathbb Z/\ell^\nu$ 的加性同态复合。所得连续余循环都无辅助分歧，且系数及作用固定，因而只有有限多个。要求这些有限系数余循环及各互反函数保持取值，再用加性同态分离系数中的点，便得到对原余循环的等式。从满足这些邻域条件的 Frobenius 滤子中选实际数据，使其在 $W$ 内，并避开 $\ell$ 及实子域上已用素数与互反律的有限例外集。所选 Frobenius 固定 $\mu_{\ell^\nu}$，故范数模 $\ell^\nu$ 为 $1$。 [有限系数无分歧余循环的有限性](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean#l58-selmerz1finite_unramified_cocycles) · [有限系数测试分离偶余循环的值](/proof/notes?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean#l12-eq_zero_of_mem_evenclasses) · [Lean 源码 · 选择与求值](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=100#L74)

**验证三角和全局条件。** 若偶余循环在此前各惯性点为零，可移除这些位点的分歧。若在此前同型 Frobenius 上也为零，它便满足当前互反函数 $z_j$ 的前提。所有更晚的 Frobenius 按递归选择都被该函数消去，故可用互反律求出当前惯性值的消去因子。其系数条件为 $2z_j(\phi_j)\mid\ell^{yh}$，因为 $z_j(\phi_j)=2z_j(u)$ 且上述字符差乘积的预算含所需的四倍因子。于是 $\ell^{yh}$ 消去当前惯性值。对已无辅助分歧的偶余循环，所有同型 Frobenius 的消失给每个检测点 $i$ 的 $2c(g_i)=0$。对 $2c$ 用余循环的交换公式，下式两侧之差就是一个在所有检测点上为零的余循环。左侧为常数乘余循环，右侧为余边界，两者仍然无辅助分歧。由检测性，该差全局为零，故

$$
\big(\chi_\ell(\gamma)^e-1\big)2c(g)
=\big(\chi_\ell(g)^{-e}-1\big)2c(\gamma^{-1}).
$$

设 $h>0$，则 $\ell\le y^2$。检测点引理给 $|P|\le y^{20}$，若 $t\ge1$，则 $|J|=(t-1)|P|$。若 $t=0$，则 $J$ 为空。由 $N+t<y$，两种情形均有 $|J|+|P|\le y|P|$，故总成本 $(|J|+|P|)yh$ 至多 $y^{22}h$。若 $h=0$，该成本为零。这就得到了所需三角素数。 [由交换子取值推出余边界等式](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l95-sah) · [辅助惯性为零时移除分歧](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l190-isnewplacesmem_selmermodule_of_tame_eq_zero) · [Lean 源码 · 组装三角性及预算](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=123#L101)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=123#L24)
