# 局部 Hecke 算子、同型分量与基准层

记 $\iota_\ell:\mathbb C\simeq\overline{\mathbb Q}_\ell$ 为选定的环同构，$O$ 为 $\overline{\mathbb Q}_\ell$ 的赋值环。固定定号空间 $V$ 与权 $\kappa$，记 $W=V.\mathrm{forms}(\kappa)$，$\pi$ 为有限阿代尔群在 $W$ 上的右平移表示。一个性质「几乎处处」成立，指除有限多个有限处外均成立。

### L25 EllAdicIntegers

用赋值环的一个同义类型表示 $O$，沿用其交换环结构及到 $\overline{\mathbb Q}_\ell$ 的代数结构。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source#L25)

### L27 类型类实例 L27

把 $\iota_\ell^{-1}$ 限制到 $O$，得到环同态 $O\to\mathbb C$，由此令 $\mathbb C$ 成为 $O$-代数。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source#L27)

### L29 iota_ell_algebraMap

对 $a\in O$，从 $O$ 映入 $\mathbb C$ 得 $\iota_\ell^{-1}(a)$，再施 $\iota_\ell$ 恢复 $a$ 在 $\overline{\mathbb Q}_\ell$ 中的像。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=30#L29)

### L33 endPreserving

给定 $W$ 中的 $O$-子模 $M$，取所有满足 $T(M)\subseteq M$ 的复线性自同态。零算子、恒等算子和 $O$ 中标量的乘法算子都满足条件，两个满足条件的算子的和与复合也满足条件。因此它们组成 $\operatorname{End}_{\mathbb C}(W)$ 的 $O$-子代数。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=35#L33)

### L41 localGroupAlgebra

令 $A_w$ 为由所有 $\pi(g)$ 生成的 $O$-子代数，其中 $g$ 在 $w,\bar w$ 以外的分量均为 $1$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=42#L41)

### L48 eigenformsAt

对分裂处 $w$，取局部最大紧子群的不变空间与各 $\ker(T_{w,j}-t_j I)$ 的交。对非分裂处，关于分裂证明取交的指标为空，所以结果为整个 $W$。以下记这个空间为 $W_w(t)$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=49#L48)

### L53 Isotypic

同型空间 $X$ 是满足下述条件的复子空间。存在一个按有限处分列的特征值系统 $t$，对任意 $f\in W$，$f\in X$ 等价于几乎处处有 $f\in W_w(t(w))$。定义允许 $X=0$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=54#L53)

### L60 Isotypic.heckeEigenvalues

对同型空间 $X$，从其定义中的存在性条件选一个见证系统 $t_X$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source#L60)

### L64 Isotypic.heckePolyAt

在 $w$ 以 $q_w$、秩 $\#n$ 和 $t_X(w)$ 作为参数，依定义组成 Hecke 多项式。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source#L64)

### L68 Isotypic.galRep

对「与 $X$ 的 Hecke 多项式系统相附」这一谓词作选择，得到表示 $X.\mathrm{galRep}$。第 L115 节在给定非零形式及所需假设时证明谓词有见证，并验证选出的表示确实相附。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source#L68)

### L72 commute_of_mem_localGroupAlgebra

若 $y$ 在 $w$ 的分量为 $1$，其在 $\bar w$ 的分量也为 $1$。因此 $y$ 和支撑在 $\{w,\bar w\}$ 上的 $g$ 逐处交换，$\pi(y)$ 和 $\pi(g)$ 也交换。与 $\pi(y)$ 交换的算子对相加、相乘和 $O$-标量乘法封闭，所以它包含 $A_w$。 [互补支撑上的元素交换](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l69-gfatplace_star_eq_one_iff "从这组定义或引理的第一条中文小节开始") [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=74#L72)

### L76 heckeFun_mem_localGroupAlgebra

展开 Hecke 算子为 $G/K$ 上的有限和形式。每项是零，或是 $\pi(\operatorname{atSplit}_w(\theta(g)))$，其中 $g$ 是一个陪集代表。后者的群元素支撑在 $\{w,\bar w\}$，故每项都属于 $A_w$。对子代数的加法封闭性应用有限和归纳。按源码所用的有限和约定，无限支撑时其值为零，也属于 $A_w$。 [Hecke 算子的求和定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l99-heckefun) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=79#L76)

### L81 hasHeckePolyAt_of_mem_eigenformsAt

在给定的分裂处 $w$，$f\in W_w(t)$ 同时给出球形不变性和 $T_{w,j}f=t_jf$。在 Hecke 多项式判据中取序列 $t$，得到 $f$ 的底层函数在 $w$ 具有由 $t$ 组成的 Hecke 多项式。 [形式及其底层函数的多项式判据](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l31-hasheckepolyat_iff) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=82#L81)

### L84 Isotypic.mem_iff_eventually

把同型空间定义中的存在见证换成 L60 选定的 $t_X$，即得
$$
f\in X\quad\Longleftrightarrow\quad
f\in W_w(t_X(w))\text{ 对几乎所有 }w\text{ 成立。}
$$

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=85#L84)

### L87 Isotypic.map_mem

设 $a\in A_v$、$f\in X$。除去 $v,\bar v$ 和 $f$ 的有限个例外处。对剩下的分裂处 $w$，支撑在 $\{w,\bar w\}$ 的群元素在 $v$ 的分量为 $1$，故由 L72，其平移算子与 $a$ 交换。因此 $af$ 仍受局部最大紧子群固定，并且 $a$ 可移过各 $T_{w,j}$，从而 $T_{w,j}(af)=a(t_{X,j}(w)f)=t_{X,j}(w)af$。非分裂处没有额外条件。由 L84 得 $af\in X$。 [平移等变映射与局部 Hecke 算子交换](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l47-map_heckesplit) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=92#L87)

### L94 Isotypic.isEigenform

$f\ne0$ 意味其底层函数非零，因为形式子空间的嵌入是单射。由 L84，几乎处处有 $f\in W_w(t_X(w))$。在这些地方，若 $q_w$ 为素数，则在稳定不分歧假设下 $w$ 分裂，可用 L81 得到指定多项式。两项合起来就是底层函数对 $X$ 的多项式系统为特征形式。 [素数范数处的分裂判据](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FInertResidue.lean#l31-issplit_of_q_prime) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=96#L94)

### L100 exists_isotypic_of_isSphericalOff

假设给出了 $f\ne0$，并在每个 $w,\bar w$ 均不在 $S$ 的分裂处给出球形性和 Hecke 多项式。对这样的 $w$，按多项式判据选出一个特征值序列 $t(w)$，其他处任意补齐。令 $X$ 为几乎处处满足 $W_w(t(w))$ 条件的形式集合。零形式满足条件。若两形式分别在各自的例外集外满足条件，则任意复线性组合在两个例外集的并之外仍满足条件，因为每个 $W_w(t(w))$ 都是子空间。这给出复子空间 $X$，系统 $t$ 使其成为同型空间。$f$ 在 $S$ 与其共轭的并之外都满足所需条件，故 $f\in X$。 [用局部特征值刻画已有 Hecke 多项式](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l31-hasheckepolyat_iff) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=105#L100)

### L107 Isotypic.iSupIndep_val

取有限多个互异的同型空间 $X_i$ 及 $f_i\in X_i$，设 $\sum_i f_i=0$。去掉各 $f_i$ 的例外处的有限并后，在每个余下的分裂处 $w$，所有 $f_i$ 都是每个 $T_{w,j}$ 的特征向量，特征值为 $t_{X_i,j}(w)$。这些处的联合特征值系统区分每对不同指标。如果两个系统在这些分裂处全相同，它们给出的 $W_w$ 几乎处处相同，因为非分裂处总给整个 $W$。由 L84 就会有 $X_i=X_{i'}$。

于是同时特征空间的和为直和。具体地，若关系中有至少两个非零项 $f_i,f_{i'}$，选一个算子 $T$ 使它们的特征值 $\lambda_i,\lambda_{i'}$ 不同。对关系施加 $T-\lambda_{i'}I$，消去第 $i'$ 项而保留非零的第 $i$ 项。若存在非平凡关系，取其非零项数最少的一个，这一步得到矛盾。仅有一个非零项也不能和为零。因此所有 $f_i$ 都为零，正是族的独立性。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=113#L107)

### L115 Isotypic.attached_galRep

给定非空秩、$V$ 的标准性及 Weil 数据。把非零 $f\in X$ 沿标准性等式视为标准空间上的形式。L94 给出它的特征形式性质。标准定号酉群的 Galois 相容性定理提供至少一个与该多项式系统相附的表示。对 L68 的选择应用存在见证的选择性质，得到 $X.\mathrm{galRep}$ 与该系统相附。 [任意正秩的球形相容性](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FSphericalAllRanks.lean#l16-sphericalcompat_std) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=117#L115)

### L126 TaylorWilesPlaces

此数据由一族 Frobenius 数据 $x_j$、其处 $w_j$ 的互异性和全部交叉不共轭条件，以及每个 $j$ 上的可除性 $m\mid(q_{w_j}-1)$ 组成。共轭不相等也包括 $j$ 与自身配对的情形。 [处族的互异与不共轭条件](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l107-isconjapart) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=130#L126)

### L135 TaylorWilesPlaces.w

从第 $j$ 个 Frobenius 数据读出其有限处 $w_j$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=136#L135)

### L142 BaseLevel

数据包括有限处集合 $S$ 和形式子空间 $Y$。要求：任何与所有 $\pi(\operatorname{componentOn}_S(k))$（$k\in K_f$）交换的算子保持 $Y$。对这个截断表示，存在某开子群 $K$ 与特征 $\chi$，使 $Y$ 包含于对应的 $(K,\chi)$ 层空间。另要求每个双陪集代表 $g$ 的稳定子阶数 $\#(\Gamma_f\cap gK_fg^{-1})$ 整除 $m$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=148#L142)

### L156 BaseLevel.ellIntegralForms

要求 $g$ 在所有 $\ell$ 上方的有限处为整群元素时，$f(g)$ 每个坐标经 $\iota_\ell$ 都进入 $O$。零形式满足条件。相加由赋值环对加法封闭而保持条件。对 $a\in O$ 作数乘时，L29 表明每个新坐标的 $\ell$-进像等于 $a$ 乘以原像，仍在 $O$，故得到 $O$-子模。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=158#L156)

### L160 BaseLevel.localGroupAlgebra_le_endPreserving

若 $w\nmid\ell$，则 $\bar w$ 也不在 $\ell$ 上方，因为共轭固定有理整数。于是支撑在 $\{w,\bar w\}$ 的所有 $y$ 在 $\ell$ 上方分量皆为 $1$。若 $g$ 在这些处为整群元素，$gy$ 仍如此，所以 $\pi(y)f$ 满足 L156 的整性条件。由 L33 的子代数封闭性，全部 $A_w$ 都保持整型形式。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=162#L160)

### L166 BaseLevel.repOff

先把群元素在 $S\cup\bar S$ 上的分量替换为 $1$，再施右平移表示；该复合定义了补集上的分量作用。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source#L166)

### L170 BaseLevel.formsOfLevel

在 $Y$ 内取对 L166 的表示下层子群 $\mathrm{levelOf}(L,\{1\})$ 不变的形式。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source#L170)

### L174 BaseLevel.Eigensystem

取那些与 L170 所定义空间的交含非零向量的同型空间。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source#L174)

### L178 BaseLevel.IsOffLevel

要求 $w,\bar w\notin S$ 且 $w\nmid\ell$。另要求每个 L174 的同型空间与层空间交中的所有形式都属于该系统在 $w$ 的 $W_w$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=179#L178)

### L181 BaseLevel.repOff_eq_of_mem_trivialOn

若 $k$ 在 $S$ 的分量均为 $1$，它在 $\bar S$ 的分量也为 $1$。因此补集截断在每个有限处分量上都与 $k$ 相同。由有限阿代尔群的逐处外延性，截断等于 $k$，对等式施 $\pi$ 即得结论。 [共轭分量单位判据与补集支撑](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l64-gfmem_supportedon "从这组定义或引理的第一条中文小节开始") [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=182#L181)

### L186 BaseLevel.FormEnd

取层空间的全体复线性自同态，并沿 $O\to\mathbb C$ 视为 $O$-代数。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=187#L186)

### L191 BaseLevel.integralEnd

先把整型形式子模沿层空间的包含映射拉回，得到层空间中的整型形式，再取保持这个子模的自同态子代数。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=192#L191)

### L194 BaseLevel.formsOfLevel_base_le

空处族的约化目标为平凡群，因此对应层子群为整个 $K_f$。一般处族 $L$ 的层子群包含于 $K_f$。对于同一个补集表示，被整个 $K_f$ 固定的向量也被其中的层子群固定。两侧都与 $Y$ 相交，便得所述包含。 [层子群的定义和成员判据](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l113-kfreducefamily "从这组定义或引理的第一条中文小节开始") [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FBaseLevel.lean&view=source&end=195#L194)
