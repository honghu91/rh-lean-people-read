# 递归选择三角 Taylor–Wiles 素数

### L24 exists_isPrimeTriangle

设 $E$ 嵌入导子为 $N$ 的圆分域，至少有四个无穷位点，$N+t<y$。元素 $\gamma$ 满足 $\chi_\ell(\gamma)^a-1\mid\ell^h$ 对 $0<a<t$ 成立。另给一组可接受的 Frobenius 数据 $W$，每个需要的邻域可先乘一个圆分核元素的 $\ell^\nu$ 次幂，使其中绝大多数 Frobenius 在 $W$。目标是对任意 $\nu>0$ 选互异的 Taylor–Wiles 位点，范数均为 $1\bmod\ell^\nu$，并使它们依次消去指定偶类。 [Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=30#L18)

**确定指标和模数。** 先取一组检测点 $P$，它对未添加辅助分歧的 Tate 余循环有效，基数由圆分导子控制。新素数指标取 $(e,i)$，其中 $0<e<t$、$i\in P$，按先 $e$ 后 $i$ 排序。两个不同 Tate 字符在 $\gamma^{-1}$ 处的差等于单位乘某个 $\chi_\ell(\gamma)^a-1$，所以每个差整除 $\ell^h$。它们的乘积另乘三个 $\ell^h$ 仍整除 $\ell^{yh}$。又由 $4\mid\chi_\ell(\gamma)-1$，同一预算包含 $4(\chi_\ell(\gamma)^e-1)^2$ 的因子，用于最后的余边界条件。 [Lean 源码 · 指标和字符分离](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=43#L31)

**构造当前指标的互反函数。** 设更早素数及其函数已选定。对当前型 $e$，考虑圆分核元素在更早同型函数上的求值向量，其整像是自由模，秩至多更早同型指标数。用互反函数存在定理，让新函数 $z_j$ 在实现这个像的一组基向量的群元素上为零。它的互反前提要求待测偶类在更早同型 Frobenius 上也为零。定理另外给一个圆分核元素，在新函数上取单位值。减去实现基向量的组合，可得旧同型函数均为零且新函数仍取单位的求值向量。 [Lean 源码 · 递归中的互反函数](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=66#L44) · [互反函数的构造](/proof/notes?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean#l48-exists_islaw)

用 $\gamma$ 共轭会在型 $d$ 的函数上乘 $\chi_\ell(\gamma)^{d+1}$。因此可用这些标量的差所构成的插值算子，把所有不同型的旧函数也消去。该算子在当前型乘以字符差的乘积，代价由分离模数控制。所得圆分核元素记作 $u$。旧函数在 $u$ 上均为零，$z_j(u)$ 为单位乘这个可控的乘积。 [Lean 源码 · 消去不同型的旧关系](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=73#L67)

**选取实际 Frobenius。** 对当前检测点 $i$，记 $g_i=(\gamma^{-1}i)^{-1}(i\gamma^{-1})$。它在圆分核内。将候选元素取为

$$
\delta^{\ell^\nu}g_i g_i^c\,u/(u^c),
$$

其中 $\delta$ 按 $W$ 的邻域条件选定。对模 $\ell^\nu$ 的函数，第一因子在加性求值中为零。对奇函数 $z_j$，$g_i g_i^c$ 的值相消，$u/(u^c)$ 的值为 $2z_j(u)$。对偶余循环则相反，$u/(u^c)$ 的值为零，而 $g_i g_i^c$ 的值为 $2c(g_i)$。同样，较早的奇函数在候选元素上为零。相关函数和余循环局部常值。用 Chebotarev 同时实现这些值，避开 $\ell$、旧素数及互反律的有限例外集，并要求在 $W$ 内。实际 Frobenius 仍固定 $\mu_{\ell^\nu}$，所以其范数模 $\ell^\nu$ 为 $1$。 [Lean 源码 · 选择与求值](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=100#L74)

**验证三角和全局条件。** 若偶余循环在此前各惯性点为零，可移除这些位点的分歧。它若还在此前同型 Frobenius 上为零，便满足当前 $z_j$ 的互反前提。所有更晚的 Frobenius 按递归选择都被当前函数消去，故互反和只剩当前惯性值。由于 $2z_j(\phi_j)\mid\ell^{yh}$，当前惯性值被 $\ell^{yh}$ 消去。对于已经无辅助分歧的偶余循环，所有同型 Frobenius 的消失给每个检测点 $i$ 的 $2c(g_i)=0$。用一余循环恒等式，这就是 $2c$ 在检测点满足与 $\gamma^{-1}$ 的交换公式。相应差函数仍是无辅助分歧的余循环，检测点迫使它全局为零，因此

$$
\big(\chi_\ell(\gamma)^e-1\big)2c(g)
=\big(\chi_\ell(g)^{-e}-1\big)2c(\gamma^{-1}).
$$

最后以 $|J|\le(t-1)|P|$ 和检测点的基数估计吸收全部检测成本，得到所需的 $y^{22}h$ 上界。 [Lean 源码 · 组装三角性及预算](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=123#L101) · [交换公式](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l95-sah)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTrianglePrimes.lean&view=source&end=123#L24)
