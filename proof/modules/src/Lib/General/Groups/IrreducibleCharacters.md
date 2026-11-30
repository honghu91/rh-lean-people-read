# 有限群字符判别与群代数平均

### L20 irreducible_criteria_of_isClassFunction

设 $f$ 为有限群 $G$ 的类函数。复群代数的半单分解是若干矩阵代数的直积，矩阵块对应不可约复表示。选用这些表示的对偶字符 $\chi_j$。对任一类函数 $I$，中央元素 $\sum_g I(g)g$ 在每块为标量矩阵。取它与 $y^{-1}$ 的乘积的迹，得到 [类函数的归一化内积](/proof/notes?file=src%2FLib%2FGeneral%2FCombinatorics%2FAverage.lean#l78-classinner)

$$
\chi_j(1)\langle\chi_j,I(\,\cdot\,y)\rangle
=\langle\chi_j,I\rangle\,\chi_j(y).
$$

在群代数的正则表示中，左乘元素的迹为单位元系数乘 $|G|$。也可按矩阵块计算这一迹，得到展开 $f=\sum_j\langle\chi_j,f\rangle\chi_j$。[Lean 源码 · 矩阵块及字符展开](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=40#L25)

**不可约性。** 设有类函数 $I$ 使 $\langle I,f\rangle\ne0$。假设与该类函数配对非零、且对每个 $y$ 满足上式平移恒等式的字符，与给定类函数的配对均为整数。展开非零的内积可知有某个 $j$ 同时满足 $\langle\chi_j,I\rangle\ne0$ 和 $\langle\chi_j,f\rangle\ne0$。上述矩阵块等式使该字符满足整数性检验，故 $\langle\chi_j,f\rangle$ 是非零整数。由不可约特征标的正交归一性，$\langle f,f\rangle=1$ 是各系数绝对值平方之和。故该整数为 $1$ 或 $-1$，其他系数全零。不可约特征标的次数为正，因此假设 $\Re f(1)\ge0$ 排除 $-1$，于是 $f=\chi_j$。 [Lean 源码 · 不可约性判别](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=51#L45)

**系数条件和群代数分解。** 若每个字符与 $f$ 的内积来自系数半环 $Z$，则上述展开的各系数均来自 $Z$，所以 $f$ 是字符的 $Z$ 线性组合。另记 $F=\sum_g f(g)g$，在第 $j$ 块的标量为 $a_j$。设元素 $x$ 在每个被 $F$ 消去的有限维表示中也作用为零。若 $a_j=0$，对该块的表示应用假设，得到 $x_j=0$。若 $a_j\ne0$，令 $u_j=a_j^{-1}I$。在零标量块取 $u_j=0$。逐块有 $x_j=u_jF_jx_j$，沿半单分解还原得到 $x=uFx$。[Lean 源码 · 系数与群代数分解](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=44#L41)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=51#L20)

### L56 IsChar.groupAlgElem_eq_zero

设 $\chi$ 是 $H$ 上有限维复表示 $\tau$ 的特征标，$i:G\to H$ 是群同态。对 $G$ 的有限维复表示 $\rho$，取有限群平均

$$
P=\frac1{|G|}\sum_{g\in G}\tau(i(g))\otimes\rho(g)
$$

这是张量表示不变子空间的投影。其迹是 $\chi(i(g))\operatorname{tr}\rho(g)$ 的平均，由假设为零。投影的迹等于秩，所以 $P=0$。给定 $s\in H$，把第一张量因子右乘 $\tau(s)$ 后取其偏迹，对等式逐项应用这一线性运算，再乘回 $|G|$，得到 $\sum_g\chi(i(g)s)\rho(g)=0$。 [Lean 源码 · 张量平均与部分取迹](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=61#L53)

### L63 IsChar.groupAlgElem_eq_zero_iff

若 $\sum_g\overline{\chi(g)}\rho(g)=0$，取迹并除以群阶，得到 $\langle\chi,\operatorname{char}\rho\rangle=0$。反向，复共轭字符是对偶表示的字符，取 L56 中 $H=G$、$i$ 为恒等、$s=1$，所得假设正是此内积为零，结论即加权和为零。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean&view=source&end=65#L63)
