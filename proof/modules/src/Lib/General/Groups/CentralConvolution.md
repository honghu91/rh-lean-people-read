# 群代数投影的自伴性与卷积估计

### L14 IsCentralProj.self_adjoint

记 $\tau=\sigma^{-1}\circ\operatorname{conj}\circ\sigma$。将 $e$ 的系数作用以 $\sigma$ 后仍是中心幂等元（`IsCentralProj.map`）。由 `IsCentralProj.isChar`，其系数乘 $|G|$ 为特征标，故在 $g^{-1}$ 的值是 $g$ 处的复共轭。消去 $|G|$ 并作用 $\sigma^{-1}$，得 $e(g^{-1})=\tau(e(g))$。于是
$$
B(\rho(e)x,y)=\sum_g\tau(e(g))B(\rho(g)x,y)
 =\sum_g e(g^{-1})B(x,\rho(g^{-1})y)=B(x,\rho(e)y).
$$
第二个等号用 $G$-不变性，末步换元 $g\mapsto g^{-1}$ 并用第二变量线性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean&view=source&end=18#L14)

### L22 IsCentralProj.sum_norm_conv_le

在 $\ell^2(H,V)$ 上令 $L_t f(s)=f(\varphi(t)^{-1}s)$。每个 $L_t$ 都由有限指标的置换得到，保持内积，且 $t\mapsto L_t$ 是群表示。群代数作用的算子 $P=\sum_t e(t)L_t$ 因 $e$ 幂等而幂等，上一条自伴性取 $\sigma=\operatorname{id}$、$B$ 为内积，得 $P$ 自伴。由 `LinearMap.isSymmetricProjection_iff_eq_coe_starProjection`，它是到其像的正交投影，故 $\lVert Pf\rVert_2\le\lVert f\rVert_2$。平方并展开两端的 $\ell^2$ 范数，得到逐点卷积和的不等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean&view=source&end=28#L22)
