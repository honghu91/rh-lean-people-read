# 分配 Frobenius 配对并保留一个大系数

给定各位点的总次数，先选可用于配对的次数，再沿相应变量微分，迫使有限个 theta 截面上有较大的系数。这给出了局部整除估计所需的反向下界。[在十二份 jet 上的应用](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l33-datadepth_indicator_jet)

### L14 IsFrobPacking

设 $\operatorname{pr}_j(\sigma)=(-p^j)\sigma$。每个位点选择指数 $i_\sigma$、次数 $y_\sigma$。若 $y_\sigma>0$，要求 $p$ 惰性且 $i_\sigma$ 为奇数。另一个有正次数的来源，在任何比 $i_\sigma$ 更小的奇数指数下，都不能到达同一个配对端点 $\operatorname{pr}_{i_\sigma}(\sigma)$。最后每个位点的总占用量，即本位点的 $p^{i_\sigma}y_\sigma$ 加所有入端的 $y$，必须不超过原次数 $n_\sigma$。[Lean 源码 · 资格、较低指数的排除与次数容量](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=16#L12)

### L18 Data.ne_d_of_placeClass_eq

设配对前后的位点层类相等。反设 $p=d$。由于 $d$ 与基础模数 $N_0$ 互素，位点乘子的层类由 $-d^e$ 给出。约去公共层类便得 $d^e\equiv-1\pmod{N_0}$，与基域素数的幂同余引理矛盾，故 $p\ne d$。 [基域素数的幂不等于负一](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l212-parameterspow_d_ne_neg_one) · [Lean 源码 · 化简位点乘法与排除 $d$](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=21#L18)

### L23 Data.summable_localAsk

名义权非负，所以 $(y/p^e-w)^+$ 至多为 $|y|/p^e$。两边使用同一组可用指数，右边是非负几何级数的子和，故逐项比较得原级数可求和。 [Lean 源码 · 对正部用几何级数支配](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=26#L23)

### L29 Data.depthLossInt

记 $c=\lceil60b/k\rceil$、$\ell=(n-c)_+$。定义 $D(n)=\bigl(\prod_{j=1}^c(\ell+j)\bigr)^2$。平方使两次比较阶乘估值所用的共同损失都能计入同一个整数。[Lean 源码 · 上升阶乘定义](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=29#L28)

### L34 Data.exists_isFrobPacking

取满足 $\chi_K(p)\ne1$ 的素数 $p$，设 $w_\sigma\le n_\sigma\le w_\sigma+x^{42}$。记 $A_\sigma=\prod_{j=1}^c((n_\sigma-c)_++j)$，$D(n_\sigma)=A_\sigma^2$。目标上界为 $L=F(p)+\sum_\sigma v_p(D(n_\sigma))$。当 $p>k$ 时所估计的是 $\sum_\sigma(v_p(n_\sigma!)-y_\sigma)$。当 $p\le k$ 时，所估计的是 $\sum_\sigma((1/(p-1)-\rho_p)n_\sigma+4b_2-y_\sigma)$。 [强制整除量](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l24-dataforcedpart)

**当 $p>k$。** 由参数界排除 $p=d$，故 $p$ 惰性。取 $i_\sigma=1$ 和

$$
y_\sigma=\min\!\left(n_{\operatorname{pr}_1\sigma},
\left\lfloor\frac{(n_\sigma-c)_+}{p}\right\rfloor\right).
$$

在位点 $\sigma$，出重至多 $(n_\sigma-c)_+$。配对映射是置换，故至多有一个入端，其重既不超过 $c$，也不超过 $n_\sigma$。这用到 $n_\sigma\le2b$ 和 $p>k$，给出 $\lfloor(n_\sigma-c)_+/p\rfloor\le c$。因此总占用不超过 $n_\sigma$，且没有更小的正奇数指数。再用 [名义权加误差的上界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l25-datanominalweight_add_le)

$$
v_p(n_\sigma!)\le
v_p(A_\sigma)+v_p((n_\sigma-c)_+!),\qquad
v_p(\ell!)=\lfloor\ell/p\rfloor+v_p(\lfloor\ell/p\rfloor!)
$$

其中后一个阶乘的估值也至多 $v_p(A_\sigma)$，因为 $\lfloor\ell/p\rfloor\le c$ 且 $c!\mid A_\sigma$。减去 $y_\sigma$ 后，只余 $\bigl(\lfloor\ell/p\rfloor-n_{\operatorname{pr}_1\sigma}\bigr)^+$，由 $c\ge x^{42}$ 可用强制估值的 $e=1$ 项控制。逐位相加得到第一种估值结论。[Lean 源码 · 大素数选取及阶乘比较](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=59#L46)

**当 $p\le k$。** 写 $g$ 为 $\operatorname{pr}_1$ 的位点乘子。只在惰性情形选择厚位点到厚位点的奇数指数 $0<i_\sigma<s$，此时 $\operatorname{pr}_{i_\sigma}$ 等于乘 $g^{i_\sigma}$。尺度界给 $2^s>(p+1)2s$，故 $g$ 模 $2^{s+1}$ 的阶大于 $2s$。若 $\sigma,g^i\sigma,g^j\sigma$ 均为厚位点且 $0<i<j\le2s$，厚集合的三项条件会使 $g^i$ 在此模数下为单位元，矛盾。因此每个来源最多有一个可选的指数。有则取 $y_\sigma=\lfloor n_\sigma/p^{i_\sigma}\rfloor$，无则取零。

若另一个正重来源经较小的奇数 $j<i_\sigma$ 到达同一端点，该来源就是 $g^{i_\sigma-j}\sigma$，给出被排除的第三个厚位点。指数相同则来源相同。故每个位点至多一个正重入端，而且有入端的位点不能再发出正重的配对，否则两步路径到达指数 $i_\sigma+i_t\le2s$，同样违反三项条件。只有出端时容量由取整保证。只有入端时，两端名义权相等，又有 $x^{42}\le w_\sigma$ 和 $p^{i_\sigma}\ge2$，故入端重不超过受端容量。 [模二次幂的阶下界](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l86-two_pow_le_of_pow_eq_one) · [参数的对数尺度比较](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l121-datale_of_haslogbound) · [Lean 源码 · 三项条件、唯一配对和容量](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=75#L60)

筛选几何和给出 $(1/(p-1)-\rho_p)n_\sigma$。逐项用正部、选中的 $y_\sigma$ 和误差 $\delta_e=c/(p2^{e+1})$ 控制。若 $e<s$，尺度给 $2(b_2+a/x_1)\le\delta_e$。惰性时厚到厚的项由 $y_\sigma$ 保留，取整误差小于 $1$。若起点薄，整项不超过 $a/x_1+x^{42}$。若终点薄，从整项扣掉强制估值的正部后，余量也不超过 $a/x_1+x^{42}$。分歧时厚到厚由厚位点层类相同及上一引理排除。用于分歧的正部带系数 $1/2$，几何和也带同一系数。

当 $e\ge s$，由 $n_\sigma\le2b$、$p\ge13$、$k\le2^s$ 和 $c\ge60b/k$，有 $n_\sigma/p^e\le8b/(p4^e)\le\delta_e$。汇总后误差至多为 $\sum_{e\ge0}\delta_e=c/p$。最后 $c!\mid A_\sigma$，故 $2v_p(A_\sigma)\ge2\lfloor c/p\rfloor\ge c/p+4b_2$，末步用 $c/p\ge4(b_2+a/x_1)$ 及 $a/x_1\ge1$。累加各位点的估计即得结论。 [筛选几何级数的和](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l96-hassum_live_inv_pow) · [同层类的配对排除分歧素数](/proof/notes?file=src%2FNew%2FCurve%2FDepthPairs.lean#l18-datane_d_of_placeclass_eq) · [Lean 源码 · 几何和与小指数、大指数的误差](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=92#L76)

[Lean 源码](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=92#L34)

### L101 exists_hasLargeSplit_of_pairs

设 $p$ 不分裂，且 $\Theta\in\mathrm{thetaProducts}(1,1)$、$\Theta(0)=1$。假设 $\Theta$ 的各系数由一份 $N$ 控制，$\Theta^{-1}$ 由五份控制，即每个指数可分拆成相应份数，$N$ 值的乘积不小于系数的模。给定 Frobenius 配对数据，令 [按指数分拆控制系数](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FDepthBounds.lean#l26-iscarriedby) · [Frobenius 配对的条件](/proof/notes?file=src%2FNew%2FCurve%2FDepthPairs.lean#l14-isfrobpacking)

$$
\tau=\sum_\sigma y_\sigma\,\delta_{\operatorname{pr}_{i_\sigma}\sigma},
\qquad b_0=\sum_\sigma y_\sigma p^{i_\sigma}\delta_\sigma ,
\qquad b=b_0+\tau\le n.
$$

在正规尺度 $\varpi$ 上令 $F=\Theta(\varpi z)$。有实际配对时，$p$ 惰性，正规形给 $F=\exp(\kappa\Psi)V$，其中 $|\kappa|=p^{1-1/(p-1)}>1$，且由常数项知 $V(0)=1$。对每个配对按入端变量微分。若此前的整因子为 $Q$，则

$$
\partial_x(Q F)=\kappa R F,\qquad
R=Q\partial_x\Psi+\kappa^{-1}\bigl(\partial_xQ+Q\,\partial_xV/V\bigr).
$$

第二部分系数为整且约化为零，因为 $|\kappa|>1$ 且 $V(0)=1$。给所有有正重的来源变量赋权 $1$，其余变量赋权 $p^{\max i}$，其中最大值遍历所有位点的指数。由精确的导数支撑，$\partial_x\bar\Psi$ 在所选来源的指数 $p^{i_\sigma}$ 有一项。未选择的变量不能产生同样低的权。对已选择的来源，较小指数被配对条件排除，相同指数由伙伴映射的单射性唯一确定。故所选项是唯一最低项。逐次相乘保留唯一最低项及其非零系数，得到 $\partial^\tau F=\kappa^{|\tau|}QF$，且 $Q$ 在指数 $b_0$ 的系数为单位。无配对时取 $Q=1$。 [theta 乘积的精确导数支撑](/proof/notes?file=src%2FNew%2FCurve%2FThetaProducts.lean#l86-parametersthetaproducts_normal_form) · [Lean 源码 · 每次微分保留唯一最低项](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=146#L128)

用 $Q=(QF)F^{-1}$ 的 $b_0$ 次系数和超度量三角不等式，选 $\beta+\gamma=b_0$，使 $(QF)_\beta$ 与 $(F^{-1})_\gamma$ 的模之积至少为一。把前者用 $F_{\beta+\tau}$ 表示，微分带来比值 $(\beta+\tau)!/\beta!$。除去 $\tau!$ 后是整数二项式系数之积，故该比值的模至多为 $|\tau!|_p$。因此 $F_{\beta+\tau}$ 与 $(F^{-1})_\gamma$ 的模之积至少为 $|\kappa|^{|\tau|}/|\tau!|_p$。撤销缩放时，因 $\beta+\tau+\gamma=b$，再乘 $|\varpi|^{-|b|}=p^{\rho_p|b|}$。将 $\beta+\tau$ 的一份拆分与 $\gamma$ 的五份拆分拼接，得到指数 $b$ 的六份拆分，达到所需范数下界。又有 $b,\tau\le n$，总次数由配对容量式直接相加得到。 [Lean 源码 · 从单位系数取得一项、消去阶乘并合并六份](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=127#L107)

[Lean 源码](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=146#L101)
