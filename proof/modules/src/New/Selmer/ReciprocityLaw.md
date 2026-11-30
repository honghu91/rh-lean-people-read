# 用互反律构造检测偶类的函数

### L12 eq_zero_of_mem_evenClasses

系数模受 $\ell^r$ 消去，其到 $\mathbb Q/\mathbb Z$ 的任一加性映射都通过 $\mathbb Z/\ell^r$ 的嵌入。这样的映射与圆分作用交换，因为模 $\ell^r$ 后的作用等于整数数乘，所以每个投影后的 $c$ 仍是连续一余循环。题设于是说所有到 $\mathbb Q/\mathbb Z$ 的特征都杀掉 $b$。这些特征分离点，故 $b=0$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=17#L10)

### L24 IsSplitPlace

给定含几何 Frobenius 的素范数位点数据 $x$，要求位点不在 $\ell$ 上，且 Frobenius 固定 $\ell^r$ 次单位根，即模 $\ell^r$ 的圆分特征为 $1$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=24#L22)

### L27 primeBelowPlus

$\operatorname{primeBelowPlus}(w)$ 是 $w$ 收缩到最大实子域 $E^+$ 的素位点。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=27#L26)

### L32 IsLaw

这是取值于 $\mathbb Z/\ell^r$ 的局部常值函数 $z$。在模圆分特征的核上，$z$ 为加性，对群内共轭按 $\chi^{e+1}$ 变化，并在指定的复共轭下变号。另有互反条件。若一组新位点在实子域下两两不同，均满足上述分裂条件，且避开有限例外集 $T$，其中除第 $j$ 个以外的 Frobenius 都被 $z$ 消去，那么对只允许在这些位点及其共轭和 $\ell$ 上方分歧、在 $\Phi$ 上为零并满足指定局部条件的偶余循环 $c$，任取自然数 $n$，只要在系数环中 $2z(\phi_j)\mid n$，就有 $n c(\tau_j)=0$，其中 $\tau_j$ 是温和惯性生成元。 [偶余循环的定义](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l136-evenclasses) · [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=40#L29)

### L42 primeBelowPlus_star

实子域中的每个整数被复共轭固定。因此一个这样的整数属于 $w$ 当且仅当它也属于共轭位点，两个位点的收缩相同。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=43#L42)

### L48 exists_isLaw

设 $r>0$，$E$ 至少有四个无穷位点，并令 $K=E^+$。初始数据 $x_i$ 取在 $E$ 中不位于 $\ell$ 之上的素范数有限位点，其下方的 $K$ 的有限位点两两不同，各几何 Frobenius 固定 $\mu_{\ell^r}$。给定 $k\le\#I$ 个群元素 $y_j$，要构造满足 [IsLaw](#l32-islaw) 的 $z$ 和有限例外集 $T$，使 $z(y_j)=0$，并使 $z$ 在一个固定 $\mu_{\ell^r}$ 的元素上取单位值。 [分裂条件](#l24-issplitplace)

把 $G_E$ 看作 $G_K$ 的指数二子群，记嵌入为 $\operatorname{res}$。选复共轭 $c_0$。对 $g\in G_K$，若 $g$ 已在 $G_E$ 中便取 $p(g)=g$，否则取 $p(g)=gc_0$。两个陪集都是开闭的，所以该映射连续。若 $g$ 在子群内，$p(gh)=p(g)p(h)$。若 $g$ 位于外陪集，$p(gh)=p(g)c_0p(h)c_0^{-1}$。因圆分特征在共轭下不变，$\kappa=\chi_\ell\circ p$ 是 $G_K$ 上的特征。对任一复共轭 $c$，$p(c)=cc_0$ 的圆分值为 $(-1)^2=1$。稳定无分歧给出全局整元 $u$，其与共轭的差为单位。若 $K$ 的有限位点的惯性在 $E$ 上作用为复共轭，该差在上方剩余域中的像就为零，矛盾。因此惯性在 $E$ 上作用平凡，映进上方位点的惯性。$x_i$ 的位点为素范数，故其相对 $K$ 的剩余次数为一，$x_i$ 的几何 Frobenius 的逆给出下方位点的算术 Frobenius。 [与共轭之差为单位的整元](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l245-stablyunramexists_isunit_sub_star) · [Lean 源码 · 转到最大实子域](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=83#L48)

在 $G_K$ 上取作用为 $\kappa^{-e}\bmod\ell^r$ 的系数模 $M$。让 $S$ 由 $\ell$ 上的有限位点及上述 $x_i$ 下方的有限位点组成。对 $\ell$ 上的位点，局部条件要求余循环在分解群的 $\ker\kappa$ 部分为零。对其余位点，要求在整个所选分解群上为零。后一类位点的惯性与指定 Frobenius 在 $M$ 上都作用平凡，故整个分解群也平凡作用。两类局部条件因此都包含余边界。取 $V=G_E\cap\ker(\chi_\ell\bmod\ell^r)$，它固定 $M$ 与 $\mu_{\ell^r}$，且不含复共轭。分裂素数的关系定理给一个有限指标集 $\iota$、分裂素数及其 Frobenius 和温和生成元、局部常值坐标 $\pi$ 和有限例外集 $T$。余循环在这些温和生成元处的求值若满足某个线性关系，关系的系数可通过 $\pi$ 扩展到 $V$ 上，并给出新分裂素数的互反求和公式。 [分裂素数的关系定理](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerRelations.lean#l56-selmerz1exists_split_primes_relations) · [Lean 源码 · 选局部条件与对偶关系](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=107#L84)

令 $Y$ 为允许在所得分裂素数处分歧的 Selmer 余循环群，令 $W=M[\ell]$，其阶为 $\ell$。取在 $W$ 和 $\mu_\ell$ 上同时作用平凡的开正规子群 $O$。其指数整除 $(\ell-1)^2$，故可对 $W$ 使用素于 $\ell$ 的 Higman 投射性。为将原分裂素数族用于 $O$，增加两个用 Chebotarev 选取的检测位点，分别控制 $\kappa(O)$ 的一个拓扑生成元，以及在 $c_0\in O$ 时控制 $c_0$。设 $y$ 为一个固定于所有选定 Frobenius 的 $q$ 单位的 $\ell$ 次根。由于 $V\subseteq O$ 且 $y^{\ell^r}=(y^\ell)^{\ell^{r-1}}$，在 $V$ 的固定域中仍为 $q$ 单位，故由原检测性质可知 $V$ 固定 $y$。若 $g\in O\cap\ker\kappa$，则 $g$ 或 $gc_0$ 在 $V$ 中，后一情形还有 $c_0\in O$，故这个根被 $O\cap\ker\kappa$ 固定。再用拓扑生成元得到它被 $O$ 固定。平凡化余循环的计数引理于是给 $W$ 的上界 $\ell^{|\iota|+3}$，指数包含两个新增位点及一项常数。每个 $Y[\ell]$ 中的余循环自然可视为该扩大族上 $W$ 值的 Selmer 余循环。记 $S_\ell$ 为 $S$ 中位于 $\ell$ 上方的处。Greenberg–Wiles 不等式中，其他初始局部条件各只贡献 $1$。对 $S_\ell$ 中的处，限制在分解群上的余循环可用 $\kappa$ 的一个拓扑生成元处的值确定，因为它在核上为零且连续，故各至多有 $\ell$ 种。因此 $|Y[\ell]|\ell^{|S|+\#\operatorname{Inf}(K)}\le\ell^{|\iota|+3+|S_\ell|}$。由 $\#\operatorname{Inf}(K)=\#\operatorname{Inf}(E)\ge4$ 和 $|S\setminus S_\ell|\ge k$，消去公因子后得到

$$
\#Y[\ell]\cdot\ell^{k+1}\le\ell^{|\iota|}.
$$

[Greenberg–Wiles 基数不等式](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerRelations.lean#l22-selmerz1card_mul_pow_le) · [Higman 投射性给出的平凡化余循环计数](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FProjectiveCount.lean#l15-splitplacescard_trivialised_of_ishigmanprojective) · [Lean 源码 · 计数 $\ell$ 挠余循环](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=161#L108)

代入本原关系引理，选一个正交向量 $n$，它在 $\pi(\operatorname{res}(y_j)^{-1})$ 处均为零且至少一个坐标为单位。取 $z(g)=n(\pi(\operatorname{res}(g)^{-1}))$。对偶关系的共轭公式给 $\chi^{e+1}$，其中一幂来自单位根配对，其余来自 $M$ 的对偶作用。对 $c_0$ 的圆分作用是 $-1$，而 $M$ 在其上平凡，所以 $z$ 在复共轭下变号。由所选坐标的分裂 Frobenius 可实现相应的单位值。 [Lean 源码 · 取本原关系并定义函数](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=171#L162) · [本原关系的计数判据](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FDiscreteUnits.lean#l23-exists_primitive_relation)

最后检验互反条件。将偶余循环 $c$ 沿任一加性投影降到 $\mathbb Z/\ell^r$，再与 $p$ 复合为 $X$。由于 $c$ 在复共轭下不变，$p$ 的乘积规则给出 $X$ 的余循环律。由惯性的限制关系、$c$ 的分歧条件和实子域下共轭位点相同，$X$ 在允许的有限位点之外不分歧。因 $S\subseteq T$，所有新位点在 $K$ 上均避开 $S$。在 $S$ 中非 $\ell$ 的位点上，惯性和指定的算术 Frobenius 的值均为零，因此在所选分解群上为零。在 $\ell$ 上的分解群中，若 $\kappa(g)=1$，则 $g^2\in G_E$，所以 $2X(g)=X(g^2)=0$，最后一步用 $c$ 在对应分解群的圆分核上为零。对复共轭 $g$，也有 $2X(g)=X(g^2)=X(1)=0$。于是 $2X$ 满足 $K$ 上所选的局部条件。把 $2X$ 代入互反求和，并取 $\operatorname{res}(\phi_i^{-1})$ 为下方位点的算术 Frobenius。求和系数正是 $z(\phi_i)$，只有第 $j$ 项可能非零。因此 $2z(\phi_j)X(\delta_j)=0$，其中 $\delta_j$ 是 $K$ 位点选定的温和生成元。因这处不在 $\ell$ 上且惯性平凡作用于 $M$，$E$ 的指定温和生成元经嵌入后的 $X$ 值是 $X(\delta_j)$ 的一个整数倍。若在模 $\ell^r$ 的环中 $2z(\phi_j)\mid n$，该值的 $n$ 倍也为零。对所有加性投影重复此推导，再用 L12 的分离点引理，得到原系数中的消去关系。 [惯性和 Frobenius 上的零值推出分解群上为零](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean#l46-discretemodulez1eq_zero_on_decompgroup) · [温和惯性值是指定生成元取值的倍数](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean#l23-istamegeneratorforexists_apply_eq_nsmul) · [偶余循环的分离点引理](#l12-eq_zero_of_mem_evenclasses) · [Lean 源码 · 得到单个位点的互反关系](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=195#L171)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FReciprocityLaw.lean&view=source&end=195#L48)
