# Weil 算子的余循环、内积与连续性

记 $e$ 为真空，$\varrho$ 为真空模型上的 Heisenberg 作用。群元 $g$ 保持字符 $\beta$ 和 Haar 测度，乘子记为 $\Delta(g)$，余循环记为 $c(g,h)$。 [群作用与乘子的公理](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l332-heisenbergmultiplieraction)

### L23 Heisenberg.IsVacuum.weilOp

记

$$
I_g(v,f)=\int v(y)\varrho(gy)f\,d\mu(y).
$$

因为 $g$ 保持 $\beta$，$y\mapsto\varrho(gy)$ 仍是同一 Heisenberg 数据的表示。积分有界，所以定义 $\omega_g v=\Delta(g)I_g(v,e)$ 得到有界线性算子。 [Lean 源码 · 对变换后的表示积分并乘真空归一化因子](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=23#L21)

### L25 Heisenberg.IsVacuum.integrated_moveBy_integrated

Heisenberg 积分的等变性说明，$I_g(\varrho(ky)v,f)=\varrho(gky)I_g(v,f)$。将 $I_k(w,v)$ 展开为以 $w(y)$ 加权的这些位移的积分，并把 $I_g(\,\cdot\,,f)$ 移入积分，得到

$$
I_g(I_k(w,v),f)=I_{gk}(w,I_g(v,f)).
$$

[数学证明 · 积分与 Heisenberg 位移的等变性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l185-heisenbergrepintegrated_heisop) · [Lean 源码 · 将外层积分算子作为等变算子移入积分](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=27#L25)

### L29 Heisenberg.IsVacuum.map_integrated_moveBy

将连续泛函 $T$ 移入 $I_g(w,v)$ 的积分。再用保测变换 $y\mapsto gy$ 重新标记变量，位移变为 $\varrho(y)$，权函数变为 $w(g^{-1}y)$。故得到 $\int w(g^{-1}y)T(\varrho(y)v)\,d\mu(y)$。 [Lean 源码 · 用群元保测性换元](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=31#L29)

### L33 Heisenberg.IsVacuum.weilOp_triple

令 $\ell=(gh)^{-1}$。展开三个 Weil 算子并两次使用积分复合式，可写为

$$
\omega_\ell\omega_g\omega_h v
=\Delta(\ell)\Delta(g)\Delta(h)
I_1\!\bigl(v,I_\ell(I_g(e,e),e)\bigr).
$$

模型内的秩一积分公式使最外层 $I_1$ 等于第二因子的零点值乘 $v$。这个零点值由定义为

$$
\iint e(x)\beta(gx,y)e(y-gx)e(\ell y)\,d\mu(x)d\mu(y).
$$

这里使用了真空偶性。换变量 $x=ha$、$y=gh(a+b)$。第一个是群作用保测换元，固定 $a$ 后第二个由保测群作用和平移组成。字符变成 $\beta(a,a+b)=\beta(a,b)$。故积分成为

$$
\iint e(ha)e(ghb)\beta(a,b)e(a+b)\,d\mu(a)d\mu(b).
$$

乘前三个乘子，正是余循环公理给出的 $c(g,h)$。于是三重算子为 $c(g,h)$ 乘恒等。 [数学证明 · 模型的秩一积分](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l213-heisenbergisvacuumintegrated_eq_smul) · [Lean 源码 · 将三次作用化为余循环的真空积分](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=36#L33)

### L39 Heisenberg.IsVacuum.norm_integrated_flip_le

固定第二输入 $v$ 后，$\|I_R(w,v)\|\le\int |w(y)|\|\varrho_R(y)v\|\,d\mu(y)=\|w\|\|v\|$。故把 $v$ 固定时的积分算子范数至多 $\|v\|$。 [Lean 源码 · 对固定输入使用积分核的算子界](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=40#L38)

### L42 Heisenberg.IsVacuum.modelInner_vacElem

在 $\langle\varrho(x)e,v\rangle=v(x)$ 中取 $x=0$。因 $\varrho(0)$ 是恒等，得 $\langle e,v\rangle=v(0)$。 [Lean 源码 · 在再生内积公式中取零位移](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=43#L42)

### L45 Heisenberg.IsVacuum.weilOp_one

单位元的乘子为 $1$，所以 $\omega_1 v=I_1(v,e)$。真空再生公式给出该积分正是 $v$。 [Lean 源码 · 由单位乘子和真空再生得到单位算子](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source#L45)

### L49 Heisenberg.IsVacuum.weilOp_mul

假设 $c(s,1)=1$ 对所有 $s$ 成立。将三重公式用在 $(s,1)$ 和 $(s^{-1},1)$，并代入 $\omega_1=1$，可知 $\omega_s$ 与 $\omega_{s^{-1}}$ 互为逆。故一般三重公式中可左乘 $\omega_{gh}$ 消去逆元算子，得到 $\omega_g\omega_h=c(g,h)\omega_{gh}$。 [Lean 源码 · 由含单位元的余循环式得到逆元并求乘法](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=50#L47)

### L52 Heisenberg.IsVacuum.modelInner_weilOp

由真空的内积再生式，

$$
\langle\omega_g v,w\rangle
=\overline{\Delta(g)}\int\overline{v(y)}\,w(gy)\,d\mu(y).
$$

对 $\langle v,\omega_{g^{-1}}w\rangle$ 作 $z=gy$ 换元，并用 $\Delta(g^{-1})=\overline{\Delta(g)}$，得到同一式子。因而 $\omega_{g^{-1}}$ 是 $\omega_g$ 的内积伴随。由 $c(g,1)=1$ 得 $\omega_{g^{-1}}\omega_g=1$，所以施加 $\omega_g$ 到内积两变量时内积保持。 [Lean 源码 · 用积分换元配对出逆元算子，再应用三重公式](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=57#L52)

### L61 Heisenberg.IsVacuum.cocycleRadical

用 Weil 算子的乘法及结合律，并消去可逆的 $\omega_{ghk}$，得到

$$
c(g,h)c(gh,k)=c(h,k)c(g,hk).
$$

定义 $R=\{s:\forall g,\ c(g,s)=1\}$。单位元在 $R$，由 $c(g,1)=1$。若 $s,t\in R$，对 $(g,s,t)$ 使用恒等式，得到 $c(g,st)=1$。若 $s\in R$，对 $(g,s^{-1},s)$ 使用同式，得到 $c(g,s^{-1})=1$。因此 $R$ 是子群。 [Lean 源码 · 从算子结合律推出余循环恒等式并验证子群公理](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=64#L59)

### L68 Heisenberg.IsVacuum.weilRep

当余循环恒为 $1$ 时，Weil 算子的乘法式化为 $\omega_g\omega_h=\omega_{gh}$。与单位元作用为恒等一起，给出到有界线性算子的群表示。 [Lean 源码 · 用平凡余循环构造 Weil 表示](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=68#L66)

### L70 Heisenberg.IsVacuum.modelInner_weilRep

Weil 表示由平凡余循环下的 Weil 算子组成。对每个 $g$，$c(g,1)=1$，所以已证的算子内积保持性直接适用。 [Lean 源码 · 将内积保持公式用于平凡余循环](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=71#L70)

### L75 Heisenberg.IsVacuum.weilRep_heisOp

积分 $I_g$ 使用的 Heisenberg 表示是 $y\mapsto\varrho(gy)$。对它应用积分的等变性，得到 $I_g(\varrho(x)v,e)=\varrho(gx)I_g(v,e)$。乘同一个标量 $\Delta(g)$ 后仍成立，即 $\omega_g\varrho(x)=\varrho(gx)\omega_g$。 [Lean 源码 · 将等变性用于变换后的 Heisenberg 表示](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=76#L75)

### L78 Heisenberg.IsVacuum.weilRep_eq_integral

从 $\Delta(g)\int v(y)\varrho(gy)e\,d\mu(y)$ 出发，用 $g$ 的保测性令新变量为 $gy$。得到 $\Delta(g)\int v(g^{-1}y)\varrho(y)e\,d\mu(y)$。 [Lean 源码 · 将群作用从位移移到积分系数](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=79#L78)

### L81 Heisenberg.IsVacuum.conj_delta_mul_weilRep_vacElem

对 $\omega_g\omega_{g^{-1}}e=e$ 展开两个算子。复合积分公式把它化成 $\Delta(g)\Delta(g^{-1})I_1(e,I_g(e,e))$。由秩一积分公式，此向量为 $\Delta(g^{-1})(\omega_g e)(0)e$。因真空非零且 $\Delta(g^{-1})=\overline{\Delta(g)}$，消去真空后得到

$$
\overline{\Delta(g)}\,(\omega_g e)(0)=1.
$$

[Lean 源码 · 在余循环公式中使用互逆群元并取真空零点值](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=82#L81)

### L84 Heisenberg.IsVacuum.continuous_weilRep

群拓扑假设为第一可数。固定 $v$ 时，$I_g(v,e)$ 的被积向量随 $g$ 连续，范数由可积函数 $|v(y)|\|e\|$ 控制。控制收敛给出对 $g$ 的连续性。固定 $g$ 时，它关于 $v$ 的 Lipschitz 常数至多 $\|e\|$，且对所有 $g$ 一致。由三角不等式得 $(g,v)$ 联合连续。再乘连续乘子 $\Delta(g)$，得到 Weil 表示的联合连续性。 [Lean 源码 · 用控制收敛及统一算子界得到联合连续性](/?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean&view=source&end=87#L84)
