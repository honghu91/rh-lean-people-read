# 适配标签与 Hecke 稳定子空间

### L22 isApt_auxPair

固定提升步骤 $j$，取一个良标签族 $c$。辅助对按定义采用该扭转的层，温和部分为 $\omega^j\vartheta$。行指标的基数及目标的构造给所需秩等式、奇偶性和大小界。良标签族在每个指定素数上方都是良元组，因此每个 $c_i$ 是标签，且每个指定素数上方至少一个标签本原。 [Lean 源码 · 层、秩与本原分量](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=30#L20) · [良标签族的定义](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l308-datagoodtuplefamilies)

还需验证扭转后的标签没有根 $1$。若缩放后的多项式在 $1$ 处为零，旧标签就以温和角色 $\omega^j\vartheta$ 在此处的标签元素为根。这个角色在选定位点的值的阶整除 $M_\omega$，所以那个根的 $M_\omega$ 次幂为 $1$。良标签排除了这类根，得到矛盾。 [Lean 源码 · 用角色的阶排除根 $1$](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=30#L26) · [适配条件](/proof/notes?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean#l92-isapt)

### L34 isApt_rank_one

对秩一提升，令每个 $c_i=X-1$。它是合法的一次标签，并在每个指定素数上方满足秩一标签的备选条件。秩差 $2z-1$ 和来源秩 $1$ 都是奇数，大小界和层条件来自秩一对的假设。在选定位点上温和部分是非平凡的 $\omega^j$，故根 $1$ 乘对应的逆标签元素后异于 $1$。这核对了适配条件的最后一项。 [Lean 源码 · 验证秩一标签族](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=38#L32)

### L42 trivialLift_mem_range_tupleProj_rank_one

记秩一提升为 $u$。对每个选定有限群元 $s$，theta 映射的同变式把测试形式的 $s$ 平移送成来源端同一平移。和 $u$ 的配对由来源端类和计算，平移重排类和，因此 $\langle u,s\Xi\rangle=\langle u,\Xi\rangle$。 [Lean 源码 · 配对在群作用下不变](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=47#L40)

在 $\mathrm{GL}_1$ 中，标签 $X-1$ 的特征标是平凡角色，故该标签投影是全群平均。由上面的配对恒等式及投影自伴性，$e_cu$ 与每个测试向量的内积和 $u$ 相同。内积非退化给 $e_cu=u$，所以 $u$ 在值域中。 [Lean 源码 · 用平凡标签平均并比较配对](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=54#L48)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=54#L42)

### L59 isConjSelfDual_of_attached

设本征形式的秩为 $N>0$，其 Hecke 多项式为 $Q_w$，附着表示为 $R$。在 $w$ 与 $\overline w$ 都良性的通常分裂位点，记 $q=q_w$。球形双陪集的对偶关系给 $t_N(w)t_1(\overline w)=t_{N-1}(w)$，其中 $t_i$ 是第 $i$ 个 Hecke 本征值。带入 Hecke 多项式系数公式，得到

$$
[X^0]Q_w\,[X^{N-1}]Q_{\overline w}=q^{N-1}[X^1]Q_w.
$$

其中 $q^{N-1}$ 来自相邻的二项式指数之差。 [两处 Hecke 算子的对偶关系](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l68-heckesplit_dual) · [Lean 源码 · 应用对偶关系并取极限](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=75#L63)

对趋近 $g$ 的几何 Frobenius 取极限。共轭位点的 Frobenius 趋近 $g^c$，$q$ 的像由逆圆分特征给出。记 $C_g(X)=\det(XI-R(g))$。由于 $[X^{N-1}]C_{g^c}=-\operatorname{tr}R(g^c)$ 且

$$
[X^1]C_g=-C_g(0)\operatorname{tr}(R(g)^{-1}),
$$

极限等式可约去非零的 $C_g(0)$，得到 $\operatorname{tr}R(g^c)=\chi_\ell(g)^{1-N}\operatorname{tr}R(g^{-1})$。附着性的其余部分已经给出连续性及迹配对非退化。若 $N=0$，两个迹都是零。 [Lean 源码 · 由特征多项式系数读出共轭迹](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=77#L56)

### L83 local_clauses_of_conjPlace

令 $R'(g)=\chi_\ell(g)^{-j_{\rm pred}}R(g^{-1})^{\mathsf T}$，其中 $j_{\rm pred}=\max(j-1,0)$。这是圆分扭转的对偶表示。共轭迹关系给出 $R'$ 与 $g\mapsto R(g^c)$ 的迹相等。迹配对非退化保证可用 Brauer–Nesbitt，从而两者由固定换基矩阵共轭。 [Lean 源码 · 由迹关系得到换基](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=95#L87) · [Brauer–Nesbitt](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l144-istracenondegexists_conj_of_trace_eq)

对偶和圆分扭转保持潜在晶体性。非 $\ell$ 位点的惯性上圆分角色为 $1$，所以有限惯性条件也保持。由对偶配对，跳跃 $u$ 变成 $j_{\rm pred}-u$；权 $\kappa$ 的跳跃公式在交换一对共轭嵌入时正作同样互补。以共轭局部域传输后，仍是相同权与秩所指定的多重集。 [Lean 源码 · 局部有限型及权跳跃](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=106#L93) · [对偶配对的跳跃公式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean#l119-jump_eq_of_pairing)

设 $Q$ 满足共轭位点上惯性元 $s$ 的局部消去条件。在非 $\ell$ 位点，$R'(s^{-1})$ 为 $R(s)$ 的转置，因为惯性上的圆分因子为 $1$，故转置消去等式即可。在 $\ell$ 位点，惯性元及其逆元的 Weil 指数都为零，晶体周期的对偶配对将消去等式从 $s$ 传给对偶表示的 $s^{-1}$。由固定换基及共轭局部域的传输，$Q$ 满足原位点上 $(s^{-1})^c$ 的局部消去条件。 [Lean 源码 · 两种局部消去式的传输](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=110#L100)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=110#L83)

### L112 orthogonal_mem_invtSubmodule_hecke

设 $Z$ 在全部层外 Hecke 多项式算子下稳定。任取 $y\in Z^\perp$、$z\in Z$。$H_w(X)$ 的伴随是共轭位点的 $H_{\overline w}(\overline X)$，所以 $\langle H_w(X)y,z\rangle=\langle y,H_{\overline w}(\overline X)z\rangle=0$。右边为零因伴随也保持 $Z$。故 $Z^\perp$ 同样稳定。 [Lean 源码 · 将 Hecke 作用移到内积另一侧](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=115#L112) · [Hecke 伴随公式](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l19-levelplaceslevelforminnerat_heckepolyonforms)

### L119 le_of_isotypic_mem

将 $Z$ 单射实现为光滑形式子空间，层群固定其中的形式。对每个层外位点，题设给所有参数 $X$ 的 Hecke 多项式算子都保持该空间。选取个数比次数多一的互异复数作参数，Vandermonde 矩阵可逆，故各系数算子都是这些取值算子的线性组合，也保持该空间。各基本 Hecke 算子由相应系数得到。 [Lean 源码 · 光滑实现及提取系数](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=125#L117)

球形谱分解将这个空间写成层外球形本征向量的张成。每个这样的非零向量属于相应的同型空间，于是按假设其原形式在 $N$ 中。取线性张成并用光滑实现的单射性，得 $Z\subseteq N$。 [Lean 源码 · 用同型向量张成](/?file=src%2FNew%2FSelmer%2FHeckeStableSubspaces.lean&view=source&end=126#L119) · [球形本征向量的张成引理](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l46-le_span_issphericaloff) · [本征向量进入同型空间](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean#l100-exists_isotypic_of_issphericaloff)
