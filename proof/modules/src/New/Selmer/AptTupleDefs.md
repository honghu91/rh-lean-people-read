# Selmer 分母论证中的行、列和适配标签

这里的行与列是 Galois 表示。记 $G_E$ 为 $E$ 的绝对 Galois 群，$g^c$ 为复共轭作用，$\chi_\ell$ 为圆分特征。 [绝对 Galois 群与位点记号](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean)

### L21 IsConjSelfDual

要求 $R$ 连续、迹配对非退化，且对每个 $g$ 有 $\operatorname{tr}R(g^c)=\chi_\ell(g)^{-(t-1)}\operatorname{tr}R(g^{-1})$。这里 $t-1$ 是自然数差，$t=0$ 时指数也为零。 [Lean 源码 · 共轭自对偶的三个条件](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=24#L19)

### L27 crudeUnit

$\operatorname{crudeUnit}(\ell,D)=v_\ell(M_k)+2^{-\ell}$，其中 $M_k=D.\mathrm{chosenGroupOrder}$。它用一个局部量统一控制选定位点的根差，尾项在对所有素数求和时可由几何级数控制。 [Lean 源码 · 局部预算的定义](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=27#L26)

### L34 SelmerLengthLe

这是对所有充分大的系数环 $O$ 的条件。需要一个 $R$ 的稳定格 $u$、角色 $\psi$ 在 $O$ 上的实现和标量 $z$ 在 $O$ 中的原像。扭转格 $\rho=\psi u$ 满足 $\rho(\gamma)=zI$、$z-1$ 为单位且 $\chi_\ell(\gamma)=1$。在模 $\ell^m$ 时，只允许在 $\ell$、指定素数和 $Q\cup\overline Q$ 上有分歧，施加晶体局部关系并要求余循环在 $\gamma$ 上为零。所得模的归一化长度至多 $(10D.f\,\#n+1)\operatorname{crudeUnit}(\ell,D)$。 [Lean 源码 · 格、余循环和长度](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=38#L30)

### L43 IsColumn

列是在参数 $t$ 上共轭自对偶、带跳跃多重集 $J$ 的表示。在额外层 $S$ 之外以及在 $\ell$ 或指定素数上方，要求局部有限型并具有 $J$ 所给的跳跃。在这个范围内，位点若不在指定素数之上，还要求局部良性。有限型在 $\ell$ 之外表示惯性像有限，在 $\ell$ 处对应潜在晶体性。良性相应为不分歧或晶体性。 [Lean 源码 · 列的局部条件](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=45#L40) · [局部良性、有限型和跳跃的定义](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean#l30-isgoodat "从这组定义或引理的第一条中文小节开始")

### L50 IsRow

行是额外层为空的列，跳跃满足规定的行型条件。每个不同于 $\ell$ 的指定素数上方，需有惯性元 $\gamma$ 和当地的单位整数 $N$，使所有惯性像的 $N$ 次幂为 $1$，并使 $\gamma$ 和相应共轭逆元的矩阵减 $1$ 后的行列式赋值都至多 $\#n\operatorname{crudeUnit}(\ell,D)$。在选定位点，规定 $\gamma$ 为给定温和生成元。 [Lean 源码 · 行的惯性条件](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=54#L47)

在充分大的系数环上，每个稳定格的 Galois 矩阵须线性张成全矩阵代数，并存在一个圆分值为 $D.g_i^{\#n}$ 的标量作用。此外，还需某个指定素数上方的惯性元按标量 $y$ 作用，满足 $|(y^{\ell^a})^j-1|_\ell=1$ 对所有 $a\ge0$ 和 $1\le j\le4\#n+2$ 成立。 [Lean 源码 · 格的张成与两个标量](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=59#L55)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=59#L50)

### L68 chiOneInv

对辅助对 $O$ 的来源角色 $O.a$ 取逆，使用代数化时的参数 $(-\#r,0)$，再取其 $\ell$ 进实现。所得一维特征 $\chi$ 用于归一化目标形式附着的表示。 [Lean 源码 · 归一化角色](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=68#L66)

### L73 chiOneInv_spec

设 $A$ 在 $w\nmid\ell$ 之上，$s^{-1}$ 的剩余域作用是 $q_w^k$ 次幂。由局部 Artin 映射选出代表 $s$ 的局部类，其赋值由 $k$ 确定。归一化角色在 $w$ 不分歧，所以取值只由这个赋值决定，即在均匀化元上的值取相应的整数幂。将代数化参数代入该值，均匀化元的取值正好给自守标量 $\nu_w=O.a.\mathrm{frobValue}(r,w)$ 的逆像，故 $\chi(s)=\iota_\ell(\nu_w)^{-k}$。 [Lean 源码 · 局部 Artin、赋值与自守标量](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=79#L70)

### L82 normalisedRep

用上一角色逐点缩放矩阵，$N(g)=\chi(g)R(g)$。对每个固定的群元素 $g$，其矩阵的本征值按标量 $\chi(g)$ 缩放。 [Lean 源码 · 表示的归一化](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=82#L81)

### L86 twistedLabel

在第 $i$ 个选定位点，以忠实剩余域角色把 $\psi_w^{-1}$ 识别为一个剩余域单位。将 $c_i$ 的每个根乘这个单位，保留重数，所得多项式为 $\widetilde c_i$。 [Lean 源码 · 归一化后的标签](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=87#L84)

### L92 IsApt

适配条件同时约束辅助对和标签。辅助对采用 $\vartheta$ 的层，温和角色为 $\omega^j\vartheta$ 且 $1\le j\le D.m$。来源秩 $\#r$ 与秩差 $t$ 都是奇数，分别至多 $D.r,D.t$。各 $c_i$ 为次数 $\#r$ 的标签，归一化后都没有根 $1$。在每个指定素数上方，至少一处用次数为 $D.r=\#r$ 的本原标签，或者在秩一情形用 $X-1$。 [Lean 源码 · 适配条件](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=100#L89)

### L104 tupleProj

先取各标签的中心幂等元的张量积 $e_c$，再用选定位点有限群在形式上的作用，将 $e_c$ 送成形式空间的投影。 [Lean 源码 · 标签投影](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=104#L102)

### L108 HasRow

要求 $R$ 为某个跳跃型的行。对任意温和扭转 $\vartheta$，取角色为基础辅助对的角色乘 $\vartheta$ 的辅助对 $V$。在 $V$ 上，任意提升指定来源形式的本征形式及其附着表示，归一化后在每个 $g$ 的迹须为 $\vartheta_\ell^{-1}(g)\operatorname{tr}R(g)+\sum_{0\le e<t}\chi_\ell(g)^{-e}$，其中 $t$ 是 $V$ 的秩差。 [Lean 源码 · 同一行适用于所有扭转](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=110#L106) · [行存在性的证明](/proof/notes?file=src%2FNew%2FSelmer%2FRowsExist.lean#l29-exists_row_for_all_twists)

### L114 IsLabelledColumn

带标签列在列条件上再加温和惯性条件。在每个选定位点，对惯性元用温和指数将标签根变成 $\ell$ 进标量。以这些数为根并保留重数的多项式满足局部消去条件。所用剩余域扩张的次数为 $(\#r)!$，是所有 $1\le d\le\#r$ 的倍数，因此容纳每个次数不超过 $\#r$ 的不可约因子的根。 [Lean 源码 · 带标签列](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=116#L112) · [温和指数与标签的定义](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l30-islabelledat)
