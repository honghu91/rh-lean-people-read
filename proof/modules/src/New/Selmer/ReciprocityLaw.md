# 用互反律构造检测偶类的函数

### L12 eq_zero_of_mem_evenClasses

系数模受 $\ell^r$ 消去，其到 $\mathbb Q/\mathbb Z$ 的任一加性映射都通过 $\mathbb Z/\ell^r$ 的嵌入。这样的映射与圆分作用交换，因为模 $\ell^r$ 后的作用等于整数数乘，所以每个投影后的 $c$ 仍是连续一余循环。题设于是说所有到 $\mathbb Q/\mathbb Z$ 的特征都杀掉 $b$。这些特征分离点，故 $b=0$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=17#L10)

### L24 IsSplitPlace

给定含几何 Frobenius 的素范数位点数据 $x$，要求位点不在 $\ell$ 上，且 Frobenius 固定 $\ell^r$ 次单位根，即模 $\ell^r$ 的圆分特征为 $1$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=24#L22)

### L27 primeBelowPlus

$\operatorname{primeBelowPlus}(w)$ 是 $w$ 收缩到最大实子域 $E^+$ 的素位点。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=27#L26)

### L32 IsLaw

这是模 $\ell^r$ 的局部常值函数 $z$。在模圆分特征的核上，$z$ 为加性，对外部共轭按 $\chi^{e+1}$ 变化，并在复共轭下变号。另有互反条件。若一组新位点在实子域下两两不同，均满足上述分裂条件，且避开有限例外集 $T$，其中除第 $j$ 个以外的 Frobenius 都被 $z$ 消去，那么对在 $\Phi$ 上为零的偶余循环 $c$，只要 $2z(\phi_j)\mid n$，就有 $n c(\tau_j)=0$，其中 $\tau_j$ 是温和惯性生成元。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=40#L29)

### L42 primeBelowPlus_star

实子域中的每个整数被复共轭固定。因此一个这样的整数属于 $w$ 当且仅当它也属于共轭位点，两个位点的收缩相同。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=43#L42)

### L48 exists_isLaw

设 $r>0$，$E$ 至少有四个无穷位点，并令 $K=E^+$。初始数据 $x_i$ 取在 $E$ 中不位于 $\ell$ 之上的素范数有限位点，其下方的 $K$ 的有限位点两两不同，各几何 Frobenius 固定 $\mu_{\ell^r}$。给定 $k\le\#I$ 个群元素 $y_j$，要构造满足 [IsLaw](#l32-islaw) 的 $z$ 和有限例外集 $T$，使 $z(y_j)=0$，并使 $z$ 在一个固定 $\mu_{\ell^r}$ 的元素上取单位值。 [分裂条件](#l24-issplitplace)

把 $G_E$ 看作 $G_K$ 的指数二子群，记嵌入为 $\operatorname{res}$。选复共轭 $c_0$。对 $g\in G_K$，若 $g$ 已在 $G_E$ 中便取 $p(g)=g$，否则取 $p(g)=gc_0$。这个映射连续。当 $g$ 位于外陪集时，$p(gh)=p(g)c_0p(h)c_0^{-1}$。因圆分特征在共轭下不变，$\kappa=\chi_\ell\circ p$ 是 $G_K$ 上的特征。对任一复共轭 $c$，$p(c)=cc_0$ 的圆分值为 $(-1)^2=1$。稳定无分歧给出一个全局整元，其与共轭的差为单位，因此 $K$ 的有限位点的惯性在 $E$ 上作用平凡，映进上方位点的惯性。$x_i$ 的位点为素范数，故其相对 $K$ 的剩余次数为一，$x_i$ 的几何 Frobenius 的逆给出下方位点的算术 Frobenius。 [Lean 源码 · 转到最大实子域](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=83#L48)

在 $G_K$ 上取作用为 $\kappa^{-e}\bmod\ell^r$ 的系数模 $M$。让 $S$ 由 $\ell$ 上的有限位点及上述 $x_i$ 下方的有限位点组成。对 $\ell$ 上的位点，局部条件要求余循环在分解群的 $\ker\kappa$ 部分为零。对其余位点，要求在整个所选分解群上为零。后一类位点的惯性与指定 Frobenius 在 $M$ 上都作用平凡，因而局部条件包含余边界。取 $V=G_E\cap\ker(\chi_\ell\bmod\ell^r)$，它固定 $M$ 与 $\mu_{\ell^r}$，且不含复共轭。分裂素数的对偶关系定理给一个有限指标集 $\iota$、检测点、局部常值坐标 $\pi$ 和有限例外集 $T$。对检测点求值的任一正交关系，都通过 $\pi$ 扩展到 $V$ 上，并满足对新素数的互反求和公式。 [Lean 源码 · 选局部条件与对偶关系](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=107#L84) · [分裂素数的关系定理](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerRelations.lean)

令 $Y$ 为允许在得到的分裂素数集分歧的 Selmer 余循环群。为得到至少有一个单位系数的正交关系，先估计 $Y[\ell]$。取 $\ell$-挠系数 $W=M[\ell]$，其阶为 $\ell$。令 $O$ 为在 $W$ 和模 $\ell$ 单位根上同时作用平凡的开正规子群，其指数整除 $(\ell-1)^2$，可用素于 $\ell$ 的投射性控制被平凡化的余循环。增加两个用 Chebotarev 选取的检测位点，一个控制 $\kappa(O)$ 的拓扑生成元，另一个在 $c_0\in O$ 时控制复共轭陪集。余循环若在原检测集和新检测点上取零，则先在 $V$ 上消失，再由这两个条件在 $O$ 上消失。Greenberg–Wiles 基数不等式中，非 $\ell$ 的初始局部条件各只贡献 $1$，$\ell$ 上各条件的大小至多为 $\ell$。其中实子域的无穷位点数等于 $E$ 的无穷位点数，至少为四。计入两处新增检测点和至少 $k$ 个不同的初始有限位点，得到

$$
\#Y[\ell]\cdot\ell^{k+1}\le\ell^{|\iota|}.
$$

[Lean 源码 · 计数 $\ell$ 挠余循环](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=161#L108) · [Greenberg–Wiles 基数不等式](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerRelations.lean#l22-selmerz1card_mul_pow_le)

代入本原关系引理，选一个正交向量 $n$，它在 $\pi(\operatorname{res}(y_j)^{-1})$ 处均为零且至少一个坐标为单位。取 $z(g)=n(\pi(\operatorname{res}(g)^{-1}))$。对偶关系的共轭公式给 $\chi^{e+1}$，其中一幂来自单位根配对，其余来自 $M$ 的对偶作用。对 $c_0$ 的圆分作用是 $-1$，而 $M$ 在其上平凡，所以 $z$ 在复共轭下变号。由所选坐标的分裂 Frobenius 可实现相应的单位值。 [Lean 源码 · 取本原关系并定义函数](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=171#L162) · [本原关系的计数判据](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean#l23-exists_primitive_relation)

最后检验互反条件。将偶余循环 $c$ 沿任一加性投影降到 $\mathbb Z/\ell^r$，再与 $p$ 复合为 $X$。由于 $c$ 在复共轭下不变，$p$ 的乘积规则给出 $X$ 的余循环律。由惯性的限制关系和 $c$ 的分歧条件，$X$ 在允许的有限位点之外不分歧，在初始非 $\ell$ 位点的惯性和指定 Frobenius 上为零。在 $\ell$ 上的分解群中，若 $\kappa(g)=1$，则 $g^2\in G_E$，所以 $2X(g)=X(g^2)=0$，最后一步用 $c$ 在对应分解群的圆分核上为零。对复共轭 $g$，也有 $2X(g)=X(g^2)=X(1)=0$。于是 $2X$ 满足 $K$ 上所选的局部条件。应用互反求和，其余新 Frobenius 的 $z$ 值为零，故 $2z(\phi_j)$ 消去 $X$ 在第 $j$ 个 $K$ 位点的温和生成元处的值。$E$ 在该处的指定温和生成元的值，是上述值的一个整数倍。若 $2z(\phi_j)\mid n$，其 $n$ 倍也为零。对所有加性投影重复此推导，再用 [L12 的分离点引理](#l12-eq_zero_of_mem_evenclasses)，得到原系数中的消去关系。 [Lean 源码 · 得到单个位点的互反关系](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=195#L171)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=195#L48)
