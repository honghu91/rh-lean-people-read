# 分配 Frobenius 配对并保留一个大系数

给定各位点的总次数，先选可用于配对的次数，再沿相应变量微分，迫使有限个 theta 截面上有较大的系数。这给出了局部整除估计所需的反向下界。[在十二份 jet 上的应用](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l33-datadepth_indicator_jet)

### L14 IsFrobPacking

设 $\operatorname{pr}_j(\sigma)=(-p^j)\sigma$。每个位点选择指数 $i_\sigma$、次数 $y_\sigma$。若 $y_\sigma>0$，要求 $p$ 惰性且 $i_\sigma$ 为奇数。另一个有正次数的来源，在任何比 $i_\sigma$ 更小的奇数指数下，都不能到达同一个配对端点 $\operatorname{pr}_{i_\sigma}(\sigma)$。最后每个位点的总占用量，即本位点的 $p^{i_\sigma}y_\sigma$ 加所有入端的 $y$，必须不超过原次数 $n_\sigma$。[Lean 源码 · 资格、较低指数的排除与次数容量](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=16#L12)

### L18 Data.ne_d_of_placeClass_eq

若配对前后位点的层类相等，在层类群中约去公共位点，得到 $-p^e\equiv1$ 在基础模数下的条件。若 $p=d$，这个条件要求 $d^e\equiv-1$，与基域素数的同余性质矛盾。因此 $p\ne d$。[Lean 源码 · 化简位点乘法与排除 $d$](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=21#L18)

### L23 Data.summable_localAsk

名义权非负，所以 $(y/p^e-w)^+$ 的模至多 $|y|/p^e$。取同一组可用指数作为支撑，右边级数由筛选后的几何级数求和给出。逐项比较即得可求和性。[Lean 源码 · 对正部用几何级数支配](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=26#L23)

### L29 Data.depthLossInt

记 $c=\lceil60b/k\rceil$、$\ell=(n-c)_+$。定义 $D(n)=\bigl(\prod_{j=1}^c(\ell+j)\bigr)^2$。平方使两次比较阶乘估值所用的共同损失都能计入同一个整数。[Lean 源码 · 上升阶乘定义](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=29#L28)

### L34 Data.exists_isFrobPacking

设 $w_\sigma\le n_\sigma\le w_\sigma+x^{42}$，记 $A_\sigma=\prod_{j=1}^c((n_\sigma-c)_++j)$，$D(n_\sigma)=A_\sigma^2$。预算为 $F(p)+\sum_\sigma v_p(D(n_\sigma))$。

**当 $p>k$。** 由参数界排除 $p=d$，故 $p$ 惰性。取 $i_\sigma=1$ 和

$$
y_\sigma=\min\!\left(n_{\operatorname{pr}_1\sigma},
\left\lfloor\frac{(n_\sigma-c)_+}{p}\right\rfloor\right).
$$

本位点用去的次数至多 $(n_\sigma-c)_+$。配对是置换，最多一个入端，而且其次数至多 $c$，因此满足容量条件。没有更小的正奇数指数。再用

$$
v_p(n_\sigma!)\le
v_p(A_\sigma)+v_p((n_\sigma-c)_+!),\qquad
v_p(\ell!)=\lfloor\ell/p\rfloor+v_p(\lfloor\ell/p\rfloor!)
$$

其中后一个阶乘的估值也至多 $v_p(A_\sigma)$，因为 $\lfloor\ell/p\rfloor\le c$ 且 $c!\mid A_\sigma$。减去 $y_\sigma$ 后，只余 $\bigl(\lfloor\ell/p\rfloor-n_{\operatorname{pr}_1\sigma}\bigr)^+$，由 $c\ge x^{42}$ 可用强制估值的 $e=1$ 项控制。逐位相加得到第一种估值结论。[Lean 源码 · 大素数选取及阶乘比较](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=59#L46)

**当 $p\le k$。** 只在惰性处使用低于 $s$ 的奇数指数，且只在厚位点与厚位点之间选配对。若某个这样的指数存在，取它为 $i_\sigma$，并置 $y_\sigma=\lfloor n_\sigma/p^{i_\sigma}\rfloor$；否则置零。厚集合的三项条件与 $(-p)$ 的阶下界排除两个不同的小指数同时出现，也排除入端再作为正次数的出端。对不同来源若较小指数到达同一个端点，用乘法移到同一出端，便会得到被排除的第三个厚位点。于是满足较小指数的排除条件。容量方面，若有入端，本身的出次数为零，并且两端名义权相同，尺度界给入端次数至多受端的 $n_\sigma$。[Lean 源码 · 三项条件、唯一配对和容量](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=75#L60)

按指数把 $(1/(p-1)-\rho_p)n_\sigma$ 写成筛选几何和。指数低于 $s$ 时，厚到厚的惰性项由所选 $y_\sigma$ 保留，取整误差并入预算；其余项有一个薄位点，或已由正部项控制，剩余误差用薄权与 $x^{42}$ 的界控制。若 $p=d$，厚到厚的情形由 L18 排除。指数至少 $s$ 时直接估计尾项。源码对每个指数用总和为 $c/p$ 的几何误差界。最后 $c!\mid A_\sigma$，其估值的两倍足以吸收 $c/p$ 和额外的 $4b_2$。逐位相加给第二种估值结论。[Lean 源码 · 几何和与小指数、大指数的误差](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=92#L76)

[Lean 源码](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=92#L34)

### L101 exists_hasLargeSplit_of_pairs

设 $\Theta(0)=1$，$\Theta$ 的系数由一份 $N$ 的界控制，$\Theta^{-1}$ 的系数由五份控制。给定 L14 的配对数据，令

$$
\tau=\sum_\sigma y_\sigma\,\delta_{\operatorname{pr}_{i_\sigma}\sigma},
\qquad b_0=\sum_\sigma y_\sigma p^{i_\sigma}\delta_\sigma ,
\qquad b=b_0+\tau\le n.
$$

取 $\varpi$ 正规尺度，写 $F=\Theta(\varpi z)=\exp(\kappa\Psi)V$。有实际配对时 $p$ 惰性，$|\kappa|=p^{1-1/(p-1)}>1$，且 $V(0)=1$。对每个选中的配对按其入端变量微分。若此前累积了整因子 $Q$，则

$$
\partial_x(Q F)=\kappa R F,\qquad
R=Q\partial_x\Psi+\kappa^{-1}\bigl(\partial_xQ+Q\,\partial_xV/V\bigr).
$$

第二部分整且在剩余域为零。由 theta 乘积的精确导数支撑，$\partial_x\bar\Psi$ 中所选来源的单项式是唯一最低项。这里对未参与配对的变量加大权重，再用 L14 排除其他较低指数的来源。因此各次最低项相乘，归纳得 $\partial^\tau F=\kappa^{|\tau|}Q F$，且 $Q$ 在指数 $b_0$ 的系数是单位。无选择时这一步取 $Q=1$。[theta 乘积的精确导数支撑](/proof/notes?file=src%2FNew%2FCurve%2FThetaProducts.lean#l86-parametersthetaproducts_normal_form) · [Lean 源码 · 每次微分保留唯一最低项](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=146#L128)

在 $Q=(Q F)F^{-1}$ 的 $b_0$ 次系数中，由超度量三角不等式选 $\beta+\gamma=b_0$，使 $(Q F)_\beta$ 与 $(F^{-1})_\gamma$ 的模之积至少一。将前者改写为微分公式中的 $F_{\beta+\tau}$，会产生比值 $(\beta+\tau)!/\beta!$，其模至多 $|\tau!|_p$，因为商去 $\tau!$ 后是整数二项式系数。故这两份系数的模之积至少 $|\kappa|^{|\tau|}/|\tau!|_p$。撤销 $\varpi$ 缩放，再乘 $|\varpi|^{-|b|}=p^{\rho_p|b|}$。把 $\Theta$ 的一份界与 $\Theta^{-1}$ 的五份界合起来，便得到所声明的六份拆分和范数下界。[Lean 源码 · 从单位系数取得一项、消去阶乘并合并六份](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=127#L107)

[Lean 源码](/?file=src%2FNew%2FCurve%2FDepthPairs.lean&view=source&end=146#L101)
