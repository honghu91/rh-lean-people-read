# 光滑 Witt 变换与顶部 theta 周期

构造一对实 Fock 数据，使直和上的周期按较小端的切片和等秩 theta 值相乘。光滑局部 Witt 变换用来把靠近标准框架的切片归到同一个符号型。

### L19 exists_rapid_with_realSlice

设 $\tau$ 是非负光滑紧支撑函数，在某处非零，$v$ 是快速衰减向量。选择常数 $\kappa$，用混合模型的截面构造定理令新向量的切片为 $\tau(x)\kappa\,\omega(1)v$。光滑紧支撑和 $v$ 的加权范数界保证新向量快速衰减。反向分裂在零处的切片等于对这些切片积分，真空测度和坐标换元只给一个固定的归一化。因为 $\int \tau>0$，可选择 $\kappa$ 使该积分恰返回 $v$。[Lean 源码 · 归一化与反向零切片](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=35#L15)

### L40 exists_contDiff_witt

设 $J$ 为 Hermitian 矩阵，框架 $x$ 的 Gram 矩阵 $x^*Jx$ 可逆。令 $w=(x^*Jx)^{-1}x^*$，则 $wJx=I$。定义实线性算子

$$
L(a)=(axw-xwa^*)J.
$$

因 $xw$ 自身的表达式涉及 Hermitian 的 $(x^*Jx)^{-1}$，有 $L(a)^*J+JL(a)=0$，且 $L(I)=0$。故 $\exp L(a)$ 保持 $J$。考虑 $\mathcal F(a)=\exp L(a)\,(a-L(a))$。在 $I$ 处它取值 $I$，导数为 $L+(I-L)=I$，故局部光滑可逆。

当 $y$ 足够接近 $x$，令 $p(y)=I-(x-y)wJ$，有 $p(y)x=y$。取局部逆 $a=\mathcal F^{-1}(p(y))$，则

$$
y=\exp L(a)(a-L(a))x,\qquad
(a-L(a))x=xwa^*Jx .
$$

因此取 $k(y)=\exp L(a)$、$c=wa^*Jx$，得到 $k(y)xc=y$。局部逆的光滑延拓给出源码中定义在整个框架空间的光滑酉族，而所需等式在 $x$ 的邻域成立。[Lean 源码 · 构造算子并取光滑局部逆](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=54#L37)

### L59 exists_stdExchange_top

设 $X$ 适配地分裂到偶秩 $W_1$，$W_1$ 再沿一条线适配分裂。给定较小端的快速衰减向量 $v$，以及决定等秩值的快速衰减向量 $v_1$。比较空间取 $V'\oplus W_1$ 与 $V'$，令 $J$ 是前者的符号矩阵，$x_0=\binom I0$ 是包含框架。

**对近标准框架选光滑对齐。** 在 $x_0$ 附近，$x^*Jx$ 可逆，且在截止函数支撑内使用光滑延拓的矩阵逆。令

$$
z(x)=x(x^*Jx)^{-1}x^*Jx_0 .
$$

这是把 $x_0$ 按 $J$ 投到 $x$ 的列空间。若截止函数在 $z(x)$ 处非零，L40 给出酉变换 $k(z(x))$，使 $x=k(z(x)) x_0 c$。比较 Gram 矩阵得 $x^*Jx=c^*J_{V'}c$。这正是大侧非零切片所需的实符号条件。[Lean 源码 · 光滑矩阵逆、Witt 变换与截止](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=82#L63)

**选择两侧的实截面。** 小侧用截止函数乘规定的行列式模平方作为 $\tau$，再用 L19 取快速衰减延拓，使反向零切片为 $v$。大侧在位置 $x$ 使用两个截止因子，分别限制 $z(x)$ 和对齐后的 $k(z(x))^{-1}x$。在该处取 $v\otimes v_1$ 的实直和向量，施加 $k(z(x))$ 的 Weil 作用，并按无穷权乘行列式幂。两个截止条件使被积参数落在固定紧集的连续像内，所有加权范数由两个原向量的有限加权范数控制。于是截面定理给出快速衰减的大侧向量。[Lean 源码 · 两边切片和加权范数界](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=104#L83)

**计算周期并应用交换命题。** 对 $h$ 作用后的标准框架作上述光滑对齐。配套坐标把大侧实切片写成 $V'$ 的切片乘 $W_1$ 的等秩数据。直和核的乘积公式遂分离两端。$W_1$ 偶秩的等秩积分为常数，可在单位元处计算。小侧和大侧的行列式幂按权公式相消后，留下低秩周期命题中规定的 Levi 因子。剩余截止权非负，且因截止函数在 $x_0$ 附近为正而在单位元附近非零。故该周期命题适用，给出标准配对的交换，归一化为 $v_1$ 的等秩比值。小侧向量的反向零切片也由构造等于 $v$。[偶秩积分的常值性](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l75-thetalarge_eq_apply_one_of_even_rank) · [周期推出交换的证明](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l111-stdexchange_of_periods) · [Lean 源码 · 核分离与角色归一化](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=132#L105)

[Lean 源码](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=132#L59)
