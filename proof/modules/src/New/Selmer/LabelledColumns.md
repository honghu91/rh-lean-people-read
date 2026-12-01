# 用温和惯性标签控制列表示与行表示

### L25 norm_pow_sub_pow_eq_one

设 $x$ 为有限阶单位根，且 $x^a$ 与 $x^b$ 在同时取任意 $\ell^u$ 次幂后仍不同。将 $x$ 的阶写为 $\ell^u k$，其中 $\ell\nmid k$。两者取这个 $\ell^u$ 次幂后是不同的 $k$ 次单位根。单位根差的估计给它们的距离至少 $|k|_\ell=1$。原来的差 $x^a-x^b$ 在赋值环中整除幂差，故原差的范数至少为 $1$，又因两项都是单位而至多为 $1$。 [Lean 源码 · 分解单位根的阶](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=32#L23) · [单位根差的估计](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l44-norm_natcast_le_norm_sub_of_pow_eq_one)

### L40 exists_inertia_eigenvalues

先设 $A$ 在选定位点 $v$ 之上，范数为 $q=D.g_l$。取该处的温和生成元 $\gamma$，并为每个惯性元 $s$ 选温和指数 $a$。把标签 $\widetilde c_v(X)(X-1)^t$ 的根 $x$ 按重数送到 $\iota_\ell(T(x)^a)$，其中 $T$ 是忠实剩余域角色。所得重集有 $\#r+t$ 项。原标签的每个根都在某个次数 $1\le d\le D.r$ 的扩张中，同时也在次数 $(\#r)!$ 的扩张中。因此所得数 $y$ 满足 $y^{q^d-1}=1$ 和 $y^{q^{(\#r)!}-1}=1$。额外的 $t$ 个根给 $y=1$。若 $t=0$ 且 $s=\gamma$，指数 $a$ 可取与 $q^{(\#r)!}-1$ 互素。由忠实性和 $\widetilde c_v(1)\ne0$，此时所有 $y$ 都异于 $1$。 [标签根的阶](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l49-islabelroot_pow_eq_one) · [温和指数的存在性](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l60-exists_istameexponent) · [Lean 源码 · 标签根和温和指数](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=62#L50)

具有该标签的每个列表示，都在 $s$ 上满足多项式 $\prod_y(X-y)$ 的局部消去条件。共轭自对偶把消去条件转给共轭位点的 $s^{-c}$。若原位点在指定素数之上但未被选中，其共轭位点被选中，先在那里构造，再沿同一共轭逆变换传回。 [共轭位点的局部条件](/proof/notes?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean#l83-local_clauses_of_conjplace) · [Lean 源码 · 共轭位点的消去](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=56#L36)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=62#L40)

### L67 IsLabelledColumn.isRow

**构造温和惯性与 Frobenius 对。** 设秩 $\#r$ 的带标签列无额外层，采用适配标签的归一化版本，且跳跃满足行型条件。选 $q=D.g_l\ne\ell$ 及其上适配性指定的标签。取温和指数为 $1$ 的惯性元 $s$ 和算术 Frobenius $\phi$。从 $R(s)$ 的一个本征值读出标签根 $\xi$。在本原情形，缩放后的标签仍本原，$\xi$ 的 $q$-Frobenius 轨道有 $\#r$ 项，且同取任意 $\ell$ 幂次后仍两两不同。忠实剩余域角色及 $\ell$ 进嵌入保持这些区别，根差引理给出 $\ell$ 进本征值之差为单位。秩一情形只有一项，分离条件自动成立。 [缩放后标签仍本原](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l35-isprimitivelabelscaleroots) · [Lean 源码 · 选择位点与证明轨道分离](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=97#L64) · [单位根差引理](#l25-norm_pow_sub_pow_eq_one)

算术 Frobenius 通过温和惯性关系循环搬运本征值，得到全部 $\#r$ 条特征线。对足够大的系数环，任一稳定格都可用单位根差构造谱投影，各像是秩一的直和项。谱投影与 Frobenius 的组合在这些秩一项之间给可逆的矩阵单位，故张成全矩阵代数。Frobenius 的 $\#r$ 次幂与惯性和 Frobenius 都交换，因而与全矩阵代数交换，只能是标量。它的圆分值为 $q^{\#r}$。 [Lean 源码 · 稳定格上张成矩阵代数](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=103#L98) · [温和惯性对的矩阵结论](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FResidualIrreducibility.lean#l13-islatticeinspan_eq_top_of_tame_pair)

**构造剩余阶足够大的标量惯性。** 在本原情形，标签的根积 $y$ 有阶 $q-1$，且有共同指数 $e$ 使每个根的 $e$ 次幂等于 $y$。秩一情形取 $e=1$，唯一根是角色 $\omega^{j_0}$ 的逆标签单位，其中 $1\le j_0\le D.m$。两种情形中，若 $y^x=1$，则 $M_\omega\mid j_0x$。有限型给出惯性矩阵的半单性，所以 $s^e$ 作用为标量 $\alpha$，是 $y$ 的角色值经嵌入所得。选一个 $p\ne\ell$ 且 $p\mid N_0d$ 的素数。若 $(\alpha^{\ell^a})^b=1$，忠实性给 $M_\omega\mid j_0\ell^a b$。因 $M_\omega=(N_0d)^{D.s+6}$，得到 $p^{D.s+6}\mid j_0b$。当 $1\le b\le4\#r+2$，数据的大小界给 $0<j_0b<p^{D.s+6}$，矛盾。用根差引理比较这个标量和 $1$，得 $|(\alpha^{\ell^a})^b-1|_\ell=1$。 [本原标签根积的阶和统一幂指数](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l45-isprimitivelabelisprimitiveroot_prod_roots) · [Lean 源码 · 标量惯性的阶](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=108#L102)

**在所有指定素数之上控制惯性。** 对每个 $q'=D.g_{l'}\ne\ell$，用惯性标签引理取 $\gamma$。同一个 $N=(q')^{(\#r)!}-1$ 消去所有惯性值，且 $q'\nmid N$。对 $\gamma$ 或共轭逆元的每个特征根 $\lambda$，有 $\lambda\ne1$ 及 $\lambda^{(q')^d-1}=1$。于是 $|\lambda-1|_\ell\ge |(q')^d-1|_\ell$，赋值至多为 $c_\ell=\operatorname{crudeUnit}(\ell,D)$。对所有根的赋值求和，得到 $v_\ell(\det(R(\gamma)-1))\le\#r\,c_\ell$，共轭侧同理。连同行型和列条件，这些就是行的全部附加条件。 [Lean 源码 · 惯性阶与行列式](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=125#L109) · [惯性标签引理](#l40-exists_inertia_eigenvalues)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=125#L67)

### L130 normalisedRep_quadratic_on_inertia

设 $\vartheta$ 的分歧集 $Q$ 是辅助集，本征形式在 $w\in Q$ 有抛物型 $(1,\psi_w^{-1})$，其附着表示为 $R$。对 $w$ 上方的 $s$ 取温和指数。局部标签相容给两类惯性根，平凡类给 $1$，另一个类给 $\vartheta^{-1}$ 的 $\ell$ 进角色在 $s$ 上的值 $a(s)$。后一个识别用 $\psi$ 的分解及辅助位点上基准温和角色平凡，并把剩余域角色通过局部 Artin 映射送到 Galois 角色。 [Lean 源码 · 从抛物型读出两类根](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=155#L145)

位点不在 $\ell$ 之上，局部有限型给有限惯性。因此由根的集合即可推出惯性矩阵被 $(X-a(s))(X-1)$ 消去。归一化角色在这处惯性上平凡，故此式也消去 $N(s)$，其中 $N$ 是 $R$ 的归一化。对共轭位点，局部条件随共轭逆搬运，且 $\vartheta^{-1}$ 在 $s$ 和 $s^{-c}$ 上的值相同。所得结论覆盖整个 $Q\cup\overline Q$。 [Lean 源码 · 归一化与共轭位点](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=144#L127)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=155#L130)

### L167 IsLabelledColumn.twist_avatar

取代数 Hecke 角色的 $\ell$ 进化身 $\eta$，假定其温和部分在选定位点之外平凡。以 $\eta(g)R(g)$ 扭转带标签列。连续性保持，且每个 $\eta(g)$ 都可逆，所以表示像的线性张成不变，迹配对仍非退化。用 $\eta(g^c)\eta(g)=\chi_\ell(g)^{2j-k'}$ 及 $[b-1]_++(2j-k')=[k-1]_+$，将共轭迹关系改为参数 $b$ 的关系，这里的差按自然数截断。局部扭转公式保持有限型，每个跳跃减去该嵌入的代数权。在要求良性的位点，角色不分歧，因而保持良性。 [局部条件的角色扭转公式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean#l81-local_clauses_twist) · [Lean 源码 · 对偶性和局部条件](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=178#L164)

在选定位点，温和指数公式将 $\eta(s)$ 表示成该角色的剩余域标签的像。于是每个旧消去根都乘同一个因子，恰对应将 $c_i$ 的根按该标签缩放。由旧消去多项式随根缩放的整除关系得到新标签条件。 [Lean 源码 · 缩放惯性根](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=182#L179) · [代数角色的惯性标签](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l78-islabelledat_avatar)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=182#L167)

### L187 isLabelledColumn_of_hasProductLabel

设秩 $\#m$ 的本征形式在每个选定位点有乘积标签 $c_i$ 加若干平凡块。对额外层 $S$ 外或在系数素数及指定素数上方的位点，若既非选定位点也非其共轭，要求形式球形。附着表示的共轭自对偶性来自整体的迹关系。球形局部相容给有限型、由无穷型参数 $\kappa$ 决定的跳跃，以及所需的良性。在选定位点用标签相容性给这些局部条件，再以共轭自对偶传给共轭选定位点。 [附着表示的标签相容性](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLabelCompatibility.lean#l24-attachedislabelledat) · [Lean 源码 · 列的整体与局部条件](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=196#L184)

最后用局部标签相容。秩 $\#r$ 的块贡献 $c_i$ 的根，各个平凡块贡献根 $1$。平凡块秩之和正是 $\#m-\#r$，故惯性标签是 $c_i(X-1)^{\#m-\#r}$。 [Lean 源码 · 合并平凡块](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=197#L193)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLabelledColumns.lean&view=source&end=197#L187)
