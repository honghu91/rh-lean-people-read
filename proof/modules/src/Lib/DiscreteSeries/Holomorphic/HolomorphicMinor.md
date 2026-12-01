# 全纯权重主子式、圆周平均与唯一性

设 $J=\operatorname{diag}(\varepsilon)$，$o$ 是正坐标在前的次序，$u_{\tau,i}$ 是各位的整数权重。以 $m_w(x)$ 表示权重 $w$ 的主子式乘积，$m_u^{\rm hol}(h)$ 表示全纯权重主子式函数。后者在每个位取商 $m_{u+c\,1_+}(h_\tau)/m_{c\,1_+}(h_\tau)$，其中 $c_\tau=2\sum_i|u_{\tau,i}|$，再对无穷位相乘。 [全纯权重主子式的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l178-holminors "从这组定义或引理的第一条中文小节开始")

圆周平均先在单位元附近构造整矩阵因子，再沿酉群中的解析曲线延拓。 [数学证明 · 从局部整分解到全群的圆周平均](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l167-isholofweightcircle_mean_weightminors)

### L16 holMinors_ite_sign

当 $w$ 在正、负签名上分别为常数 $a,b$，且 $a\le b$，记 $D_+(g)$ 为正主子式。若两类坐标均存在，移位量 $c=2\sum_i|w_i|$ 满足 $a+c\ge b$。分子权重 $w+c\,1_+$ 在所有坐标有基准值 $b$，只在正坐标再增加 $a+c-b$。因此其主子式乘积为 $(\det g)^b D_+(g)^{a+c-b}$。分母为 $D_+(g)^c$。由酉块关系 $g_{++}^*g_{++}=I+g_{-+}^*g_{-+}$ 可知 $D_+(g)\ne0$，所以

$$
m_w^{\rm hol}(g)=\frac{(\det g)^b}{D_+(g)^{b-a}}.
$$

若只有一种签名，权重为常数，公式由相应的空主子式为 $1$ 或 $D_+(g)=\det g$ 得到。 [数学证明 · 增加指定坐标权重的主子式公式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l55-weightminors_add_ite) · [Lean 源码 · 展开移位权重之商并约去公共因子](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=20#L16)

### L22 holMinorsPi_one

单位矩阵的每个主子式及行列式都为 $1$，所以每个位的分子、分母均为 $1$。乘起来得到 $m_u^{\rm hol}(1)=1$。 [Lean 源码 · 在单位群元处计算全纯主子式](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=22#L22)

### L27 IsPosFirstOrder.isKDominant_shift

假设 $u$ 在每个签名内部随次序 $o$ 非增。考虑 $u+c\,1_+$ 和 $c\,1_+$。同号坐标的移位相同，所以保留原有次序。异号时，正坐标在前，且 $c=2\sum_i|u_i|\ge |u_i|+|u_j|$，故正坐标 $u_i+c$ 至少为负坐标 $u_j$。对 $c\,1_+$ 也成立。两个新权重因此都满足全体坐标的占优条件。 [Lean 源码 · 用正签名移位得到整体占优性](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=29#L26)

### L34 isHolOfWeight_holMinorsPi

由 L27，分子、分母的整体占优权重都适用权重主子式的解析延拓定理。对酉元 $h$ 和可逆上三角矩阵 $b$，延拓在 $hb$ 的值等于在 $h$ 的值乘相应上三角对角角色。分母在 $h$ 为正主子式的非负整数幂而非零。在 $hb$ 还乘一个非零的对角角色，故分母仍非零。于是两个解析延拓可以在这些点取商。其对角角色的比值为权重 $u$ 的角色，给出所需全纯权重。 [引用引理 · 整体占优的权重主子式全纯性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l86-isholofweight_weightminors) · [Lean 源码 · 用两个移位权重的解析延拓之商](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=38#L31)

### L46 IsHolOfWeight.circle_mean_holMinorsPi

设 $F$ 为权重 $u$ 的全纯函数，记 $d(s)=\operatorname{diag}(s^{o_i})$，$\chi_u(s)=\prod_{\tau,i}s^{o_i u_{\tau,i}}$。以 $H(h)=\prod_\tau m_{c_\tau1_+}(h_\tau)$ 表示非零分母。乘 $H$ 使 $FH$ 的权重变成整体占优的 $u+c\,1_+$，可对 $FH$ 用普通权重主子式的圆周平均。

左乘 $d(s)$ 时，主子式的每一选中行乘对角值，故 $H(d(s)h)=\chi_{c1_+}(s)H(h)$。此相位与移位后的权重因子相消。又 $H(1)=1$，所以普通平均的右边是 $F(1)\prod_\tau m_{u_\tau+c_\tau1_+}(h_\tau)$。两边除以 $H(h)$，得到

$$
\int_{|s|=1} F(d(s)h)\chi_u(s)^{-1}\,ds=m_u^{\rm hol}(h)F(1)
$$

其中 $ds$ 是圆周的 Haar 概率测度。 [引用引理 · 整体占优权重的圆周平均](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l167-isholofweightcircle_mean_weightminors) · [Lean 源码 · 对移位后的全纯函数取平均，再除以非零分母](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=51#L42)

### L58 IsHolOfWeight.integral_mul_conj_holMinorsPi

记 $m=m_u^{\rm hol}$，假设 $F\bar m$ 在实群测度下可积。左乘对角环面 $d(s)$ 保持测度，所以全群积分可先对这个圆周作用求平均。主子式按行缩放给出 $m(d(s)h)=\chi_u(s)m(h)$。因为 $\chi_u(s)$ 单位模，$\overline{m(d(s)h)}=\chi_u(s)^{-1}\overline{m(h)}$，故按 L46，

$$
\int_{|s|=1}F(d(s)h)\overline{m(d(s)h)}\,ds
=F(1)|m(h)|^2.
$$

再对 $h$ 积分。若 $F(1)\ne0$，圆周平均可积，从上式除以这个非零常数可知平方积分有限。若 $F(1)=0$，圆周平均恒为零，左侧全群积分就是零，右侧在 Lean 的全定义 Bochner 积分约定下也为零。两种情形均得 $\int F\bar m=(\int |m|^2)F(1)$。 [数学证明 · 对保测圆周作用先取平均](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l153-integral_eq_of_circle_mean) · [Lean 源码 · 将全群积分化为圆周平均并求和](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=63#L53)

### L67 IsHolOfWeight.eq_holMinorsPi_mul

再假定 $F(h^{-1})=\overline{F(h)}$。全纯权重的上三角变换式给出右乘环面的规律 $F(hd(s))=\chi_u(s)F(h)$。对左乘的点取逆，再共轭，得到

$$
F(d(s)h)=\overline{F(h^{-1}d(s)^{-1})}
=\chi_u(s)F(h).
$$

因此 L46 左侧的被积函数恒为 $F(h)$，右侧为 $m_u^{\rm hol}(h)F(1)$，这就证明 $F$ 由单位值和全纯主子式唯一确定。 [引用引理 · 全纯权重的右环面变换](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l80-isholofweightapply_mul_diagtorus) · [Lean 源码 · 用逆元共轭把右权重转成左权重](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=70#L65)
