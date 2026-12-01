# Fock 多项式向量、无穷小位移与张量积

设 $\varepsilon$ 是有限复坐标的签名，$e(x)=e^{-|x|^2/2}$ 为实真空。$\zeta(x)$ 在正坐标取 $\bar x_i$，在负坐标取 $x_i$。记 $U(x)$ 为模型中的 Heisenberg 位移。以下用 $|x|$ 表示欧氏范数，用 $\|x\|_\infty$ 表示最大范数。 [数学证明 · Gaussian 真空的再生恒等式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l54-isvacuum_realvac)

### L19 fockSpace

$\mathcal F_\varepsilon$ 由关于 $\mu_\iota$ 可积并逐点满足真空再生条件 $c(x)=\int c(y)\beta(y,x)e(x-y)\,d\mu_\iota(y)$ 的函数组成，范数为 $L^1$ 范数。 [数学证明 · 一般真空再生模型](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l29-heisenbergisvacuummodelsubmodule) · [Lean 源码 · 在实 Heisenberg 数据上取模型](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=19#L17)

### L23 realWeil

将实酉作用及其乘子 $\Delta_0(u)=\overline{\det u_{--}}$ 代入一般 Weil 构造，得到

$$
\omega_0(u)c=\Delta_0(u)\int c(y)U(uy)e\,d\mu_\iota(y).
$$

实余循环恒为 $1$，故这是符号酉群的表示。 [数学证明 · 实乘子的余循环](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean#l29-realaction) · [Lean 源码 · 定义 Fock 空间的 Weil 作用](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=23#L21)

### L26 realHeisOp

$U(x)c$ 的值为 $(U(x)c)(z)=\beta(x,z)c(z-x)$，来自一般真空模型的 Heisenberg 表示。 [Lean 源码 · 取实 Heisenberg 位移算子](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=26#L25)

### L29 vacVector

将 Gaussian $e(x)$ 读作再生空间 $\mathcal F_\varepsilon$ 的真空向量。 [Lean 源码 · 取 Fock 真空](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=29#L28)

### L33 realInner

Fock 模型上的内积是 $\langle c,c'\rangle_\infty=\int\overline{c(x)}c'(x)\,d\mu_\iota(x)$。它在第一变量共轭线性，在第二变量线性。 [Lean 源码 · 取一般再生空间的内积](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=33#L31)

### L35 differentiableAt_superposition

设 $F(z,(s,x))=(F_1,F_2)$ 联合连续，对每个 $(s,x)$ 在复有限维参数 $z$ 上全纯。假设在 $z=a$ 时 $(F_1,F_2)=(\zeta(x),-|x|^2/2)$，且关于 $(s,x)$ 同时作实缩放时，两分量分别齐次一次和二次。欲对

$$
z\longmapsto\int P(F_1(z,(1,x)))\,e^{F_2(z,(1,x))}\,U(x)e\,d\mu_\iota(x)
$$

在 $a$ 处复微分。选择多项式界 $|P(w)|\le C e^{k\|w\|_\infty}$。在 $(s,x)$ 的单位闭球上，函数

$$
k|s|\big(\|F_1(z,(s,x))\|_\infty-\|x\|_\infty\big)
+\Re\big(F_2(z,(s,x))-F_2(a,(s,x))\big)
$$

在 $z=a$ 时恒为零。由联合连续性和紧性，可选 $a$ 的同一个邻域，使此函数在整个单位闭球上至多为 $1/4$。

对一般 $x$，置 $R=\max(1,\|x\|_\infty)$，在闭球上取 $(s,w)=(1,x)/R$。由齐次性把界乘回 $R^2$，得

$$
k\|F_1(z,(1,x))\|_\infty+\Re F_2(z,(1,x))
\le k\|x\|_\infty-\tfrac12|x|^2+\tfrac14R^2
\le k\|x\|_\infty-\tfrac14|x|^2+\tfrac14.
$$

而 $\|U(x)e\|_1=\|e\|_1$。因此统一的可积支配函数为常数乘 $\exp(k\|x\|_\infty-|x|^2/4)$。被积向量对 $z$ 复可微，适用复积分求导定理。 [数学证明 · Gaussian 压住线性指数](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l49-integrable_exp_mul_realvac) · [数学证明 · 受支配的积分微分](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l95-eventually_differentiableat_integral) · [Lean 源码 · 在紧球取得统一界并按次数缩放](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=49#L35)

### L54 exists_hasDerivAt_realHeisOp

设函数 $v_P(x)=P(\zeta(x))e(x)$ 已属于 Fock 空间。对固定 $v$ 与实参数 $t$，由 Gaussian 平移式，

$$
(U(tv)v_P)(x)=P(\zeta(x)-t\zeta(v))\,
\exp\!\left(-|x|^2/2+t\,\zeta(v)^*\zeta(x)-t^2|v|^2/2\right).
$$

令右侧的两个参数分量分别为 $\zeta(x)-ts\zeta(v)$ 与 $-|x|^2/2+ts\zeta(v)^*\zeta(x)-(ts)^2|v|^2/2$。它们对复 $t$ 全纯，对 $(s,x)$ 的实缩放分别齐次一次和二次，且在 $t=0$ 满足 L35 的初值。在 $s=1$ 时，用这两个分量作 L35 的真空位移积分。对实 $t$，被积系数正是 $U(tv)v_P$ 的再生函数，故积分复原该向量。由 L35 限制到实轴，$t\mapsto U(tv)v_P$ 在 $0$ 有 Fock 空间内的导数。 [数学证明 · 用真空位移积分复原模型向量](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l198-heisenbergisvacuumintegrated_vacelem) · [Lean 源码 · 构造复参数延拓并在实轴读取向量导数](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=64#L51)

连续点值可与导数交换，故对上面的显示式逐点求导即可。多项式因子给出 $-\sum_i\zeta(v)_i(\partial_iP)(\zeta(x))$，指数因子给出 $\sum_i\overline{\zeta(v)_i}\zeta(x)_i$ 乘原函数。故导数的系数函数为 $v_Q$，其中

$$
Q=\sum_i\left(\overline{\zeta(v)_i}X_i-\zeta(v)_i\partial_i\right)P.
$$

因此 $v_Q$ 属于模型，且等于所求导数。 [Lean 源码 · 用连续求值与偏导公式识别模型导数](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=73#L65)

[Lean 源码](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=73#L54)

### L77 polyVector

要定义 $P\mapsto v_P$，先证明每个 $v_P$ 属于模型。常数给出真空倍数，相加由模型线性封闭。假设 $v_P$ 已在模型中。对第 $j$ 个坐标分别选择 $v$ 使 $\zeta(v)$ 为标准基 $e_j$ 和 $i e_j$。L54 给出两个模型向量，对应多项式 $(X_j-\partial_j)P$ 与 $-i(X_j+\partial_j)P$。前者乘 $1/2$，后者乘 $i/2$，相加即对应 $X_jP$。由变量乘法生成单项式，再由线性生成任意多项式。

逐点求值与乘固定真空都是线性的。值域限到模型子空间，便得到复线性映射 $\operatorname{polyVector}(P)=v_P$。 [Lean 源码 · 以两个无穷小位移的线性组合建立乘变量封闭性](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=85#L75)

### L88 多项式到 Fock 向量的转换

将多项式 $P$ 读作 Fock 向量时，采用 L77 的线性映射 $P\mapsto v_P$。 [Lean 源码 · 注册多项式的模型向量表示](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=88#L87)

### L90 polyVector_apply

在 $x$ 处读取 L77 的底层函数，得 $v_P(x)=P(\zeta(x))e(x)$。 [Lean 源码 · 展开多项式向量的点值](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=91#L90)

### L94 polyVector_one

取常数 $P=1$，其在任意 $\zeta(x)$ 的值为 $1$，故 $v_1(x)=e(x)$。逐点外延性给出 $v_1=e$。 [Lean 源码 · 将常数多项式向量识别为真空](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=94#L93)

### L96 hasDerivAt_realHeisOp

L77 保证所有多项式 $P$ 的 $v_P$ 都在模型中。把该成员性质代入 L54，得到任意 $P$ 的实位移路径 $t\mapsto U(tv)v_P$ 在 $0$ 的导数为 $v_{\operatorname{heisDeriv}(v)P}$。 [Lean 源码 · 将已构造的多项式向量代入导数公式](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=97#L96)

### L101 polyVector_injective

若 $v_P=v_Q$，逐点约去非零 Gaussian 得 $P(\zeta(x))=Q(\zeta(x))$。$\zeta$ 逐坐标是恒等或共轭，因而是双射，故两个多项式在整个 $\mathbb C^\iota$ 的值相等。无限域上的多项式由其多项式函数唯一决定，故 $P=Q$。 [Lean 源码 · 用非零 Gaussian 和坐标双射识别多项式](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=102#L101)

### L119 Heisenberg.IsVacuum.measurePreserving_equiv

设 $\phi:W'\to W$ 为拓扑加法群同构，且 $e\circ\phi=e'$。将 $\mu'$ 沿 $\phi$ 推到 $W$，仍是 Haar 测度，且 $\int|e|^2\,d(\phi_*\mu')=\int|e'|^2\,d\mu'=1$。同一真空的平方在 $\mu$ 下也积分为 $1$，所以 Haar 比例唯一性给出 $\phi_*\mu'=\mu$。 [数学证明 · 通过一个归一化积分比较 Haar 测度](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l113-addhaar_eq_of_integral_eq_one) · [Lean 源码 · 以两边真空的平方积分识别测度](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=121#L117)

### L126 Heisenberg.IsVacuum.map_integral_and_map_vacuum

复数的等距环同态 $\sigma$ 连续，所以是恒等或复共轭。两者都可移入复积分，因为共轭是连续实线性映射。再由 L119 换元，得

$$
\sigma\!\left(\int f\,d\mu\right)=\int\sigma(f(\phi x))\,d\mu'(x).
$$

另一方面 $e(\phi x)=e'(x)$ 为实，故 $\sigma(e(\phi x))=e'(x)$。 [Lean 源码 · 分恒等与共轭，验证积分以及真空的传输](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=129#L125)

### L133 Heisenberg.IsVacuum.transport

再假设 $\sigma(\beta(\phi x,\phi y))=\beta'(x,y)$。定义 $Tc(x)=\sigma(c(\phi x))$。由 $\phi$ 保测且 $\sigma$ 等距，$Tc$ 可积且 $\|Tc\|_1=\|c\|_1$。在 $c(\phi x)$ 的再生公式中以 $\phi y$ 换元，再施加 $\sigma$。由 L126 将 $\sigma$ 移入积分，双字符按假设传输，真空变成 $e'(x-y)$。所得恰为 $Tc$ 的再生公式。所以 $T$ 取值于新模型，代数公式给出 $\sigma$-半线性，范数等式给出连续性。 [Lean 源码 · 传输可积性、再生式及范数](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=138#L131)

### L140 Heisenberg.IsVacuum.transport_apply

展开传输映射的函数即可得 $(Tc)(x)=\sigma(c(\phi x))$。 [Lean 源码 · 读取传输后向量的点值](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=140#L140)

### L155 realBoxProd

用保签名的双射把两组坐标合并。由真空模型的正交和构造，$(c_1,c_2)$ 的外积在相应两组坐标上取值 $c_1(x_1)c_2(x_2)$，得到有界双线性映射。 [数学证明 · 再生模型的外积](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l73-heisenbergorthogonalsumtmul) · [Lean 源码 · 定义两组 Fock 坐标的外积](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=155#L153)

### L157 pi_realMeasure

将 $T\times\iota$ 的坐标按 $T$ 分组。该重排保持 Lebesgue 积测度。归一化常数 $\pi^{-|T||\iota|}$ 等于每组归一化常数 $\pi^{-|\iota|}$ 的乘积，所以归一化测度也满足同样分解。 [数学证明 · 坐标重分组保持积测度](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l105-measurepreserving_curry) · [Lean 源码 · 合并坐标组及其 Gaussian 归一化常数](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=160#L157)

### L164 piTensor

令 $v=(v_\tau)_{\tau\in T}$，定义 $c(x)=\prod_\tau v_\tau(x_\tau)$。由积测度和 Tonelli，$\|c\|_1=\prod_\tau\|v_\tau\|_1$。积空间的双字符及真空按 $\tau$ 分解，所以 $c$ 的再生积分可用 Fubini 写为各 $v_\tau$ 的再生积分之积，结果为 $c(x)$。因此 $c$ 属于大 Fock 空间。逐个 $v_\tau$ 的线性和上述范数公式给出连续多线性映射。 [Lean 源码 · 用积测度证明可积、再生与多线性有界性](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=168#L162)

### L170 piTensor_apply

张量向量在组坐标 $x=(x_\tau)_\tau$ 的值按定义等于 $\prod_\tau v_\tau(x_\tau)$。 [Lean 源码 · 读取多重外积的函数值](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=170#L170)

### L172 piTensor_polyVector

每个 $v_{P_\tau}(x_\tau)$ 等于 $P_\tau(\zeta(x_\tau))e(x_\tau)$。将 $P_\tau$ 的变量重命名为 $(\tau,i)$ 后，其值可在整体坐标上计算。Gaussian 因子的乘积等于整体 Gaussian，故张量向量等于重命名后多项式之积所对应的模型向量。 [Lean 源码 · 展开多项式求值与 Gaussian 乘积](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=173#L172)

### L175 realInner_piTensor

两个张量向量的内积被积函数为 $\prod_\tau \overline{v_\tau(x_\tau)}w_\tau(x_\tau)$。模型向量有界且可积，所以每个因子可积。测度为积测度，故 Fubini 将内积化为 $\prod_\tau\langle v_\tau,w_\tau\rangle_\infty$。 [Lean 源码 · 分解 Fock 张量向量的内积](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=176#L175)

### L180 blockMatrix

将矩阵族 $(u_\tau)_\tau$ 送到以 $T\times\iota$ 编号的块对角矩阵，其第 $\tau$ 个块是 $u_\tau$。逐块加、乘及单位元都保持，故这是环同态。 [Lean 源码 · 定义矩阵族的块对角嵌入](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=181#L178)

### L185 blockU

若各 $u_\tau$ 保持签名 $\varepsilon$，则其块对角矩阵在每个块上保持相同签名，故保持整体符号型。L180 的乘法性给出 $U(\varepsilon)^T$ 到整体酉群的群同态。 [Lean 源码 · 将块对角嵌入限制到符号酉群](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=188#L183)

### L190 realMultiplier_blockU

整体负主子块仍按 $\tau$ 块对角，每个块为 $u_\tau$ 的负主子块。块对角行列式是各块行列式的积，再取复共轭即得 $\Delta_0(\operatorname{blockU}(u))=\prod_\tau\Delta_0(u_\tau)$。 [Lean 源码 · 分解块对角作用的实乘子](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=190#L190)

### L192 realWeil_piTensor

在实 Weil 积分中，$\operatorname{blockU}(u)$ 逐块作用 $y_\tau\mapsto u_\tau y_\tau$。被积向量的点值按块分解为各 $v_\tau(y_\tau)$ 乘相应真空位移值，测度和实乘子也按块分解。各真空位移点值的模至多为 $1$，故用积 $L^1$ 界应用 Fubini，得到

$$
\omega_0(\operatorname{blockU}(u))\left(\bigotimes_\tau v_\tau\right)
=\bigotimes_\tau \omega_0(u_\tau)v_\tau.
$$

[Lean 源码 · 按坐标块分解积分、位移和乘子](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=193#L192)

### L195 realBoxProd_polyVector

两组坐标沿 $e\circ\mathrm{inl}$ 和 $e\circ\mathrm{inr}$ 嵌入，且嵌入保持逐坐标签名，所以 $\zeta$ 与嵌入对应。展开两向量的点值，两个多项式恰按这两个嵌入重命名，两个 Gaussian 因子相乘为整体真空。由逐点相等得到所需外积恒等式。 [Lean 源码 · 用带签名的重编号将外积写成多项式乘积](/?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean&view=source&end=197#L195)
