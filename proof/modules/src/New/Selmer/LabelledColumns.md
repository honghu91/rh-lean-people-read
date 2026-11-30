# 用温和惯性标签控制列表示与行表示

### L25 norm_pow_sub_pow_eq_one

设 $x$ 为有限阶单位根，且 $x^a$ 与 $x^b$ 在同时取任意 $\ell^u$ 次幂后仍不同。将 $x$ 的阶写为 $\ell^u k$，其中 $\ell\nmid k$。两者取这个 $\ell^u$ 次幂后是不同的 $k$ 次单位根。单位根差的估计给它们的距离至少 $|k|_\ell=1$。原来的差 $x^a-x^b$ 在赋值环中整除幂差，故原差的范数至少为 $1$，又因两项都是单位而至多为 $1$。 [Lean 源码 · 分解单位根的阶](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=32#L23) · [单位根差的估计](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l44-norm_natcast_le_norm_sub_of_pow_eq_one)

### L40 exists_inertia_eigenvalues

设 $A$ 在选定位点 $v$ 之上，该位点的范数为 $q=D.g_l$。对惯性元 $s$ 选温和指数 $a$。把标签 $\widetilde c_v(X)(X-1)^t$ 的根 $x$ 按重数送到 $\iota_\ell(T(x)^a)$，其中 $T$ 是忠实剩余域字符。所得多重集有 $\#r+t$ 项。每个标签根在某个次数 $1\le d\le D.r$ 的有限域扩张内，并且在次数 $(\#r)!$ 的扩张内，所以得到的数 $y$ 同时满足 $y^{q^d-1}=1$ 和 $y^{q^{(\#r)!}-1}=1$。额外的 $t$ 个根直接给 $y=1$。若 $t=0$ 且 $s$ 是所选温和生成元，指数 $a$ 可取与 $q^{(\#r)!}-1$ 互素。由忠实性以及 $\widetilde c_v(1)\ne0$，这时所有 $y$ 都异于 $1$。 [Lean 源码 · 标签根和温和指数](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=62#L50) · [温和指数的存在性](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l49-islabelroot_pow_eq_one "从这组定义或引理的第一条中文小节开始")

带这个标签的任意列表示在 $s$ 上满足 $\prod_y(X-y)$ 的局部消去条件。共轭自对偶把此条件转给共轭位点处的 $s^{-c}$。若原位点在指定素数之上但本身未被选中，先在其选中的共轭位点构造，再经同一个共轭逆变换送回。 [Lean 源码 · 共轭位点的消去](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=56#L36)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=62#L40)

### L67 IsLabelledColumn.isRow

**构造能张成矩阵代数的局部对。** 给定秩 $\#r$、无额外层且跳跃满足行型条件的带标签列。选一个 $q=D.g_l\ne\ell$ 及其上适配条件指定的标签。取温和指数为 $1$ 的惯性元 $s$ 和 Frobenius $\phi$。从 $R(s)$ 的一个根读出标签根 $\xi$。在本原标签情形，它有长度为 $\#r$ 的 $q$-Frobenius 轨道，轨道中的根在去掉 $\ell$ 幂阶部分后依然两两不同。前面的根差引理保证对应的 $\ell$ 进根差为单位。秩一标签的轨道只有一项，分离条件自动满足。 [Lean 源码 · 选择位点与证明轨道分离](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=97#L64) · [单位根差引理](#l25-norm_pow_sub_pow_eq_one)

对足够大的系数环，任一稳定格中的温和惯性矩阵都能用这些单位根差作谱投影。Frobenius 循环置换各条特征线，故投影与 Frobenius 的组合张成所有矩阵单位。它的 $\#r$ 次幂与惯性及 Frobenius 都交换，因而是标量。取圆分特征值为 $q$ 的 Frobenius 方向，这一幂的圆分值就是 $q^{\#r}$。 [Lean 源码 · 稳定格上张成矩阵代数](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=103#L98) · [温和惯性对的矩阵结论](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FResidualIrreducibility.lean#l13-islatticeinspan_eq_top_of_tame_pair)

**构造剩余阶足够大的标量惯性。** 标签构造还给同一个指数 $e$，使每个标签根的 $e$ 次幂相等。因此 $s^e$ 在表示中为同一个标量 $\alpha$。这个标量在删去任意 $\ell$ 幂阶部分后，都不能被 $1\le j\le4\#r+2$ 的幂消去。参数给一个不同于 $\ell$ 且整除 $N_0d$ 的素数 $p$。若某幂消去标量，标签的根积阶条件迫使规定的 $p$ 的幂整除辅助指数与 $j$ 的乘积，和数据对该指数及 $j$ 的上界矛盾。再用根差估计得到 $|(\alpha^{\ell^a})^j-1|_\ell=1$。 [Lean 源码 · 标量惯性的阶](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=108#L102)

**在所有指定素数之上控制惯性。** 对每个 $q'=D.g_{l'}\ne\ell$，用惯性标签引理取 $\gamma$。同一个 $N=(q')^{(\#r)!}-1$ 消去所有惯性值，且 $q'\nmid N$。对 $\gamma$ 或共轭逆元的每个特征根 $\lambda$，有 $\lambda\ne1$ 及 $\lambda^{(q')^d-1}=1$。于是 $|\lambda-1|_\ell\ge |(q')^d-1|_\ell$，赋值至多为 $c_\ell=\operatorname{crudeUnit}(\ell,D)$。对所有根的赋值求和，得到 $v_\ell(\det(R(\gamma)-1))\le\#r\,c_\ell$，共轭侧同理。连同行型和列条件，这些就是行的全部附加条件。 [Lean 源码 · 惯性阶与行列式](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=125#L109) · [惯性标签引理](#l40-exists_inertia_eigenvalues)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=125#L67)

### L130 normalisedRep_quadratic_on_inertia

设 $\vartheta$ 的分歧集 $Q$ 是辅助集，本征形式在 $w\in Q$ 有抛物型 $(1,\psi_w^{-1})$，其附着表示为 $R$。对 $w$ 上方的 $s$ 取温和指数。局部标签相容给两类惯性根，平凡类给 $1$，另一个类给 $\vartheta^{-1}$ 的 $\ell$ 进角色在 $s$ 上的值 $a(s)$。后一个识别用 $\psi$ 的分解及辅助位点上基准温和角色平凡，并把剩余域角色通过局部 Artin 映射送到 Galois 角色。 [Lean 源码 · 从抛物型读出两类根](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=155#L145)

位点不在 $\ell$ 之上，局部有限型给有限惯性。因此由根的集合即可推出惯性矩阵被 $(X-a(s))(X-1)$ 消去。归一化角色在这处惯性上平凡，故此式也消去 $N(s)$，其中 $N$ 是 $R$ 的归一化。对共轭位点，局部条件随共轭逆搬运，且 $\vartheta^{-1}$ 在 $s$ 和 $s^{-c}$ 上的值相同。所得结论覆盖整个 $Q\cup\overline Q$。 [Lean 源码 · 归一化与共轭位点](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=144#L127)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=155#L130)

### L167 IsLabelledColumn.twist_avatar

以代数 Hecke 角色的 $\ell$ 进角色 $\eta$ 扭转带标签列，即以 $\eta(g)R(g)$ 代替 $R(g)$。连续性保持，迹配对因为每个 $\eta(g)$ 可逆而保持非退化。角色在共轭乘积上的公式与 $b-1+(2j-k')=k-1$ 一起将共轭迹关系的参数改成 $b$。局部扭转公式保持有限型，将每个跳跃减去该处的代数权，并在要求良性的位点因角色不分歧而保持良性。 [Lean 源码 · 对偶性和局部条件](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=178#L164)

在选定位点，温和指数公式将 $\eta(s)$ 表示成该角色的剩余域标签的像。于是每个旧消去根都乘同一个因子，恰对应将 $c_i$ 的根按该标签缩放。由旧消去多项式随根缩放的整除关系得到新标签条件。 [Lean 源码 · 缩放惯性根](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=182#L179) · [代数角色的惯性标签](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l78-islabelledat_avatar)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=182#L167)

### L187 isLabelledColumn_of_hasProductLabel

设本征形式秩为 $\#m$，在题设的不分歧位点球形，在每个选定位点有乘积标签 $c_i$ 加若干平凡块。其附着表示的共轭自对偶性来自整体相容。球形局部相容给有限型、由无穷型参数 $\kappa$ 决定的跳跃和题设范围内的良性。对共轭选定位点通过对偶性转移局部条件。 [Lean 源码 · 列的整体与局部条件](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=196#L184)

最后用局部标签相容。秩 $\#r$ 的块贡献 $c_i$ 的根，各个平凡块贡献根 $1$。平凡块秩之和正是 $\#m-\#r$，故惯性标签是 $c_i(X-1)^{\#m-\#r}$。 [Lean 源码 · 合并平凡块](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=197#L193)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=197#L187)
