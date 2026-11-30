# Hodge 类对应的 Hodge–Tate 权向量

### L22 exists_hasHodgeTateWeight

位点嵌入 $e$ 把 $R$ 送入 $\mathcal O_{\mathbb C_p}$，且与给定 $E\to k$ 和 $E\to\Omega$ 相容。由 `exists_periodAlg_iso_genericAlg`，用 Fontaine 映射把测试的周期代数识别为其泛纤维。以 `isPeriodRingPair_OC` 应用 `exists_period_map`，得到 $\mathbb C_p$-线性的周期映射 $J_Z$，它关于概形拉回自然，且把分解群作用化为在测试上的扭转拉回。对真且有图的 $Y$，$J_Y$ 双射。

对任意给定的真概形 $Z$，测试泛纤维上的点由真态射的赋值判据唯一延到测试环上。由这个逐测试点的双射，泛纤维点的上同调与 $J_Z$ 的目标有一个关于 $Z$ 自然的 $k$-线性同构 $B_Z$。在 $Y$ 上，光滑的 étale 图给出 `PairRestrictBijective`。由 `exists_hodgeTateMap_eq`，可取泛纤维测试上的类 $\xi$，其限制到成对测试后等于 $\lambda_h(x_k)$。由 $J_Y$ 的满射性，取 $v$ 使 $J_Yv=B_Y\xi$。对 $W$ 定义 $\Theta$ 为 $J_W$、$B_W^{-1}$ 和到成对测试的限制的复合。由于给定的 $\epsilon$ 在嵌入后恢复每个 $\overline{\mathbb Q}_p$ 标量，$J_W$ 的线性性给出此复合对 $\epsilon$ 的半线性。

对分解群元素 $g$，局部嵌入 $j(g)$ 固定 $E$ 的像。周期映射的扭转公式和 Fontaine 映射的相容性说明，$J_Y$ 将 $g$ 在 $v$ 上的作用送到 $B_Y\xi$ 的相应扭转。取泛纤维与扭转的交换方块使它等于 $B_Y$ 施于 $\xi$ 的扭转。应用 `hodgeTateMap_galois_twist`，再用 `PairRestrictBijective.injective_restrictToPairs` 消去两边的限制，得扭转乘标量 $\chi(j(g)^{-1})^h$。用 $J_Y$ 的半线性比较和单射性拉回，这正是 $\chi(j(g))^{-h}$ 的权 $h$ 条件。

最后沿 $u:W\to Y$ 拉回。$\lambda_h$、到成对测试的限制、$J$ 及泛纤维点比较 $B$ 都与 $u$ 的拉回交换。故 $J_Yv=B_Y\xi$ 经这些自然性成为 $W$ 上的等式 $\lambda_h((u^*x)_k)=\Theta(u^*v)$，完成所述共同见证。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateVectors.lean&view=source&end=53#L22)
