# 无穷积分作用的内积与 theta 值

记 $I(v,f)$ 为 Fock 向量 $v$ 经实 Heisenberg 表示积分后作用在阿代尔数据 $f$ 上的结果，$P^\infty f=I(e_\infty,f)$，其中 $e_\infty$ 是无穷真空。 [数学证明 · 定义无穷积分作用和真空投影](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l136-spaceintegrated)

### L12 Space.dataInner_integrated

固定 $f,f'$，把 $\langle I(v,f),I(w,f')\rangle$ 看成 $(v,w)$ 的半双线性形式。因 $I(\varrho_\infty(y)v,f)=\varrho(\operatorname{realVec}y)I(v,f)$，同时位移 $v,w$ 只是在阿代尔内积两端施加同一等距作用，所以形式不变。

对这一不变形式用真空再生模型的不变形式定理，取辅助积分为单点 Dirac 测度，得到它等于实模型内积乘同一形式在两端真空处的值。故

$$
\langle I(v,f),I(w,f')\rangle
=\langle v,w\rangle_\infty\langle P^\infty f,P^\infty f'\rangle .
$$

[数学证明 · Heisenberg 不变积分形式的唯一性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l229-heisenbergisvacuumintegral_form_eq_mul_modelinner) · [Lean 源码 · 应用不变形式定理并计算真空常数](/?file=src%2FLib%2FWeil%2FFock%2FRealData.lean&view=source&end=16#L10)

### L20 Space.theta_integrated

展开 $I(v,f)$ 的向量值积分。连续线性泛函 $\theta$ 与该积分交换。将被积函数中的 $\theta(\varrho(\operatorname{realVec}y)f)$ 识别为 $\widetilde f(\operatorname{realVec}y)$，得

$$
\theta(I(v,f))
=\int c_v(y)\widetilde f(\operatorname{realVec}y)\,d\mu_\infty(y).
$$

[数学证明 · 连续线性映射与积分作用可交换](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l182-heisenbergrepmap_integrated_eq_integral) · [Lean 源码 · 将 theta 泛函移入积分](/?file=src%2FLib%2FWeil%2FFock%2FRealData.lean&view=source&end=21#L18)
