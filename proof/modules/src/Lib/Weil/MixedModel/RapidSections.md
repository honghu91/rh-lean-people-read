# 以傅里叶反演构造快速衰减的混合模型截面

### L15 MixedModel.exists_section

设 $h$ 是具有方向矩阵 $L,I,K$ 的混合模型。给定光滑紧支撑标量 $\tau(x)$、光滑酉矩阵 $U(x)$ 和快速向量 $\xi$，目标是构造大 Fock 空间中的快速向量 $\Phi$，使其每个切片均为 $\Phi[x]=\tau(x)\omega_0(U(x))\xi$。快速是指任意多项式权的绝对矩有限。 [混合模型的切片恒等式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l133-mixedmodel) · [快速向量的加权矩定义](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l40-israpiddatum)

**构造候选向量。** 记 $R(v)$ 为大模型的实 Heisenberg 平移，$v_0$ 为真空。取 $A(x)=I U(x)$，并记 $m_-(U(x))$ 为 $U(x)$ 的负号主子式。定义

$$
d(x)=\tau(x)\overline{m_-(U(x))}e^{\|x\|^2},
\qquad G_y(x)=d(x)\,\xi(y)\,R(A(x)y)v_0 .
$$

这里指数中的平方范数是坐标 Hermite 平方和。$G_y$ 在共同紧集外为零。对 $x$ 作傅里叶变换得到 $\widehat G_y(b)$，令 $k(b)=-\pi i Kb$，并取候选

$$
\Phi=\int_y\int_b R(k(b))\widehat G_y(b)\,db\,d\mu(y).
$$

被积向量强可测，因为求值、平移和系数随参数连续，且向量值傅里叶变换由紧支撑积分给出。 [Lean 源码 · 真空平移族、傅里叶变换与积分的构造](/?file=src%2FLib%2FWeil%2FMixedModel%2FRapidSections.lean&view=source&end=36#L19)

**验证快速衰减及绝对可积。** 对大模型的求值点 $w$，平移真空 $R(A(x)y)v_0(w)$ 是 $e^{q(y,w,x)}$，其中 $q$ 光滑，并且同时缩放实向量 $(y,w)$ 时齐次次数为 $2$。其模是以 $A(x)y$ 为中心的 Gaussian。令 $r=1+\|y\|+\|w\|$。把傅里叶估计的参数取为 $(y,w)/r$、尺度取为 $r^{-2}$，就能在同一紧支撑上对任意非负整数 $M$ 得到

$$
(1+\|b\|)^M|\widehat G_y(b)(w)|
\le C_M r^{2M}|\xi(y)|\sup_{x\in\operatorname{supp}d}
 |v_0(w-A(x)y)|.
$$

使用求值连续性可将求值移进向量值傅里叶积分。$A$ 在紧支撑上范数有界，故 $r\le C(1+\|y\|)(1+\|w-A(x)y\|)$。Gaussian 吸收右侧任意次的位移多项式，留下 $y$ 的一个有限次多项式权。平移 $R(k(b))$ 对第 $N$ 个加权矩的损失至多为 $(1+\|k(b)\|)^N$。先选 $M$ 使傅里叶衰减足以吸收这个权和 $b$ 积分，再以 Gaussian 吸收 $w$ 的权及一个可积幂。于是每阶所需三重积分由 $b,w$ 的可积逆幂与 $|\xi(y)|(1+\|y\|)^P$ 的乘积控制。最后一项可积来自 $\xi$ 快速。对所有 $N$，加权矩积分有限，故候选的 Bochner 积分存在且仍快速。 [紧支撑参数族的傅里叶衰减](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean#l99-exists_pow_mul_norm_fourier_le) · [Lean 源码 · 缩放二次指数、吸收多项式并作可积控制](/?file=src%2FLib%2FWeil%2FMixedModel%2FRapidSections.lean&view=source&end=75#L50)

**求出所有切片。** 切片算子连续线性，故可移入 Bochner 积分。切片律将 $R(k(b))$ 化为逆傅里叶因子 $e^{2\pi i\operatorname{Re}(\bar b\cdot x)}$。由已证可积性和 Fubini 定理，对几乎处处的 $y$ 可应用傅里叶反演，$b$ 积分给出 $G_y(x)$ 的切片。此时 $R(A(x)y)$ 的切片作用是小模型的 $R(U(x)y)$，而真空切片给 $e^{-\|x\|^2}$，抵消 $d(x)$ 的指数。剩余 $y$ 积分正是 $U(x)$ 的实 Weil 算子展开，带有负主子式的共轭因子，因而值为 $\tau(x)\omega_0(U(x))\xi$。这一计算对每个 $x$ 都成立。 [Lean 源码 · 傅里叶反演、切片律和小模型的 Weil 积分](/?file=src%2FLib%2FWeil%2FMixedModel%2FRapidSections.lean&view=source&end=49#L37)

[Lean 源码](/?file=src%2FLib%2FWeil%2FMixedModel%2FRapidSections.lean&view=source&end=75#L15)
