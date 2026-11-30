# 局部一般线性群的基本 Hecke 双陪集

设 $F=E_w$，整环为 $\mathcal O$，极大理想为 $\mathfrak p=(\varpi)$，剩余域为 $k$，令 $N$ 为矩阵阶数，$K=\operatorname{GL}_N(\mathcal O)$。源码使用乘法赋值 $v(\varpi)=\exp(-1)$。基本集合 $D_j$ 由条件 $g,\varpi g^{-1}\in M_N(\mathcal O)$ 与 $\operatorname{ord}_w(\det g)=j$ 刻画。证明先将整性条件转成剩余核的包含关系，再用核分类陪集，最后在 $K$ 固定向量上展开 Hecke 作用。 [基本集合的定义](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l77-basicdoublecoset)

构造陪集代表时，需要把选定的剩余可逆矩阵提升到 $K$。 [局部整可逆矩阵的约化满射](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l41-reducegl_surjective)

将这些代表代入作用时，可以直接引用固定向量上的有限陪集求和引理。 [抽象 Hecke 有限求和](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l54-heckefun_eq_sum)

## 主同余子群

### L19 局部整环的紧性

有限位点的完备化是非阿基米德局部域，闭单位球即局部整环。调用该球的紧性定理，在子空间拓扑下取得整环的紧空间结构。 [Lean 源码 · 局部整环的紧性](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source#L19)

### L21 局部整一般线性群的紧性

将矩阵与其逆一起记录。整可逆矩阵对应整矩阵对 $(g,h)$ 中满足 $gh=hg=I$ 的闭子集。环境是有限个紧整环的乘积，因此这部分也紧，给 $K$ 紧空间结构。 [Lean 源码 · 调用整可逆群的紧性](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source#L21) · [紧性的一般证明](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l50-iscompact_intgl)

### L28 localCongruence

第 $m$ 层是 $K_m=\{g\in K:g-I\in M_N(\mathfrak p^{m+1})\}$。即要求每个差项的乘法赋值至多 $\exp(-(m+1))$。 [Lean 源码 · 定义同余子群](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=29#L26)

### L34 isOpen_localCongruence

整环在 $F$ 中开。由于赋值离散，非严格的阈值 $v(x)\le\exp(-(m+1))$ 等价于严格条件 $v(x)<\exp(-m)$，所以差项条件也开。对有限个矩阵条目同时施加这些条件，即得 $K_m$ 开。 [Lean 源码 · 将离散非严格界改写为开球](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=35#L34)

### L37 mem_localCongruence_zero

对 $g\in K$，逐项约化为恒等矩阵恰等价于每项 $g_{ab}-I_{ab}$ 落入 $\mathfrak p$。这就是第零层的差项条件。因此 $g\in K_0$ 等价于 $g$ 带有整可逆的见证，且其约化等于 $I$。 [Lean 源码 · 逐项识别约化等于单位](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=40#L37)

### L44 eventually_localCongruence_subset

给定 $I$ 的任意邻域，先用可逆群的拓扑选一个足够小的逐项差项邻域。理想 $\mathfrak p^{m+1}$ 随 $m$ 增大最终包含在任意给定零邻域中。将同余子群代入这组逐项条件，便得到从某个 $m$ 起 $K_m$ 全落在原邻域内。 [Lean 源码 · 指数阈值趋于零并应用同余群邻域引理](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=48#L42)

### L52 pow_pow_mem_localCongruence

设自然数 $q$ 在 $w$ 处的像属于 $\mathfrak p$，且 $g\in K_0$。对 $r$ 归纳证明 $g^{q^r}\in K_r$。当 $r=0$ 时即为假设。设 $A=g^{q^r}$，则

$$
A^q-I=(A-I)\sum_{a=0}^{q-1}A^a.
$$

约定 $q=0$ 时和为空。第一因子的条目属于 $\mathfrak p^{r+1}$。由 $A\equiv I\bmod\mathfrak p$，第二因子约化为 $qI=0$，其条目属于 $\mathfrak p$。两者相乘落入 $\mathfrak p^{r+2}$，而 $A^q$ 仍在 $K$。归纳给出所求层数。 [Lean 源码 · 幂的几何和及两项赋值界](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=58#L50)

## 剩余核与双陪集

### L62 residueOrZero

对 $x\in F$，若 $x\in\mathcal O$，取其在 $k$ 中的像。否则定义其值为零。 [Lean 源码 · 按整性分支定义](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=62#L60)

### L66 residueKer

对有 $N$ 列的矩阵 $Z$，逐项应用 L62 的映射得到 $\bar Z$，定义剩余核为列向量变换 $u\mapsto\bar Z u$ 的核。 [Lean 源码 · 逐项约化及列向量核](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=66#L64)

### L68 residueOrZero_coe

整环元素已带有 $v(x)\le1$ 的证明，故定义直接选取通常的约化。 [Lean 源码 · 取定义的整元素分支](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source#L68)

### L70 residueOrZero_eq_zero

整元素的约化为零恰当 $v(x)<1$，等价于在已有 $v(x)\le1$ 下排除 $v(x)=1$。非整元素满足 $v(x)>1$，定义也将其送到零。合并即得 L62 的值为零当且仅当 $v(x)\ne1$。 [Lean 源码 · 检查分支并用极大理想的赋值判据](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=71#L70)

### L74 map_residueOrZero_mul

设两个因子的条目都整。矩阵乘积的每一项是整环内积的有限和。剩余映射是整环上的环同态，故可以依次换过求和与乘积，得到 $\overline{ZY}=\bar Z\bar Y$。 [Lean 源码 · 将逐项乘积在整环内约化](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=77#L73)

### L79 card_sub_rank

对矩阵 $Z$ 使用秩与零化度公式。列向量空间的维数是列数 $N$，线性映射的像维数是矩阵秩，所以 $\dim\ker Z=N-\operatorname{rk} Z$。 [Lean 源码 · 应用列映射的秩与核维数公式](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=80#L79)

### L84 index_stabilizer_line

设底域有 $q$ 个元素。第 $i$ 列只有第 $i$ 项可能非零，等价于矩阵保持坐标直线 $k e_i$。一般线性群在所有直线上作用传递，因此稳定子的指数等于直线数。每条直线上有 $q-1$ 个非零向量，它们分割全体 $q^N-1$ 个非零向量，于是指数为 $\sum_{a=0}^{N-1}q^a$。 [Lean 源码 · 识别稳定子并计算射影空间基数](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=88#L82)

### L93 diagGL_mem_basicDoubleCoset

取坐标子集 $S$，令 $d$ 的对角元在 $S$ 上为 $\varpi$，其余为 $1$。$d$ 整，$\varpi d^{-1}$ 的对角元为 $1$ 或 $\varpi$，也整。行列式为 $\varpi^{|S|}$，故 $d\in D_{|S|}$。约化后恰好 $S$ 上的对角元变零，因此剩余核是这些坐标线的和，维数为 $|S|$。 [Lean 源码 · 对角条目、行列式与剩余秩](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=97#L90)

### L101 mul_mul_mem_basicDoubleCoset

设 $g\in D_j$ 与 $k,k'\in K$。则 $kgk'$ 整，且 $\varpi(kgk')^{-1}=(k')^{-1}(\varpi g^{-1})k^{-1}$ 整。两个 $K$ 因子的行列式都是单位，因此乘积的行列式阶数仍为 $j$。 [Lean 源码 · 逐项整性与单位行列式](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=104#L101)

### L109 v_mul_inv_le_one_iff

设 $g\in D_j$，且 $Z$ 有 $N$ 列。若 $Zg^{-1}$ 整，则 $Z=(Zg^{-1})g$ 整，而 $\bar Z=\overline{Zg^{-1}}\,\bar g$ 给出 $\ker\bar g\subseteq\ker\bar Z$。

反过来，设 $Z$ 整且满足此核包含。令 $C=\varpi g^{-1}$。$C$ 整并满足 $gC=\varpi I$，因此 $\bar C$ 的像含于 $\ker\bar g$，进而 $\bar Z\bar C=0$。故 $ZC=\varpi Zg^{-1}$ 的每个条目可被 $\varpi$ 整除，除回 $\varpi$ 就得 $Zg^{-1}$ 整。 [Lean 源码 · 从乘积约化为零推出除去均匀化元后的整性](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=115#L106)

### L117 mul_inv_mem_Kw_iff

若 $g,g'$ 分别属于基本集合，$g(g')^{-1}$ 在 $K$ 中恰当该矩阵及其逆 $g'g^{-1}$ 都整。把上一条用于两个方向，得到两个剩余核互相包含。因此 $Kg=Kg'$ 恰当 $\ker\bar g=\ker\bar g'$。 [Lean 源码 · 双向整性化成核相等](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=119#L117)

### L121 exists_residueKer_mul_eq

设 $U$ 与 $\ker\bar g$ 同维。延拓两组子空间基到底空间基，得到将 $U$ 送到 $\ker\bar g$ 的 $\bar b\in\operatorname{GL}_N(k)$。利用约化满射，把 $\bar b$ 提升成 $b\in K$。取 $a=gb$，则 $a\in D_j$，$\ker\bar a=\bar b^{-1}\ker\bar g=U$，并且 $a^{-1}g=b^{-1}\in K$。 [Lean 源码 · 延拓子空间同构并提升剩余可逆矩阵](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=129#L121)

### L133 basicCosetRep

对 $k^N$ 的子空间 $U$，选取 $\dim U$ 个坐标，先用相应的对角矩阵取得一个在 $D_{\dim U}$ 中的元素。再用 L121 改造它的剩余核，将所得元素选作 $\gamma_U$。 [Lean 源码 · 从对角代表选择剩余核指定的代表](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=134#L131)

### L136 basicCosetRep_spec

展开 L133 的选择。存在性见证的前两项给出 $\gamma_U\in D_{\dim U}$ 及 $\ker\bar\gamma_U=U$。 [Lean 源码 · 取所选元素的两个性质](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=137#L136)

### L139 finrank_residueKer

设 $g\in D_j$，取 $U=\ker\bar g$。按构造，$\gamma_U$ 和 $g$ 的剩余核相同。L117 给出 $\gamma_U g^{-1}\in K$，故它的行列式是单位。比较行列式的阶数便得到 $\dim U=j$。 [Lean 源码 · 同核代表的行列式阶数相等](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=141#L139)

### L145 basicDoubleCoset_eq

固定 $g\in D_j$。任意 $x\in D_j$ 的剩余核也有维数 $j$。对 $g$ 和子空间 $\ker\bar x$ 应用 L121，得到 $a=gb$，其中 $b\in K$ 且 $\ker\bar a=\ker\bar x$。L117 给出 $xa^{-1}\in K$，所以 $x=(xa^{-1})gb\in KgK$。反向包含由 L101 给出。 [Lean 源码 · 用两次单侧陪集比较得到双陪集](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=148#L143)

### L150 le_card_of_mem_basicDoubleCoset

若 $D_j$ 有元素，则按 L139，$j$ 等于其中一个剩余核的维数。它是 $k^N$ 的子空间，故 $j\le N$。 [Lean 源码 · 将指标换成列数减矩阵秩](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=151#L150)

### L155 剩余子空间的有限枚举

$k$ 有限，所以有限维坐标空间 $k^N$ 有限。子空间由其底层集合决定，因而可从有限的子集类型得到子空间类型的有限枚举。 [Lean 源码 · 把已有有限性转成有限类型](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source#L155)

### L157 transposeGL_mem_basicDoubleCoset

转置交换矩阵条目的两个坐标，保持整性。转置与取逆交换，且转置保持行列式，因此 $D_j$ 的三个条件全部等价。 [Lean 源码 · 交换条目指标并化简行列式](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=158#L157)

### L162 isBiInvariant_basicDoubleCoset

空的 $D_j$ 对应零函数。如果 $D_j$ 非空，由 L145 写为 $KgK$。它在左右乘 $K$ 下不变，并且是紧集。它在离散商 $\operatorname{GL}_N(F)/K$ 中的像紧且有限，故指标函数只有有限个非零陪集。 [Lean 源码 · 非空时应用紧开子群的双陪集引理](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=165#L162) · [紧开双陪集引理](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l40-isbiinvariant_doublecoset)

## 在球面向量上展开

### L172 heckeFun_basicDoubleCoset_inv

设 $u$ 被 $K$ 固定。由 L117、L136 与 L139，$D_j$ 中的陪集 $Kg$ 与 $j$ 维剩余子空间一一对应。取逆得到 $D_j^{-1}$ 中的陪集 $\gamma_U^{-1}K$，每个陪集的 Hecke 权重都是 $1$。由于 $\pi(gk)u=\pi(g)u$，每项可在所选代表上计算，故逆双陪集的指标函数作用为 $\sum_{\dim U=j}\pi(\gamma_U^{-1})u$。 [Lean 源码 · 按剩余核选出互异且完整的陪集代表](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=176#L169) · [固定向量上的一般 Hecke 求和](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l54-heckefun_eq_sum)

### L181 heckeGL_eq_sum

令 $a(g)=(g^{-1})^{\mathsf T}$。它是保持 $K$ 的群自同构。由 L157，$1_{D_j}(a(g))=1_{D_j}(g^{-1})$。因此在表示 $\pi\circ a$ 中对逆双陪集应用 L172，就等于在 $\pi$ 中对 $D_j$ 求和。由于 $a(\gamma_U^{-1})=\gamma_U^{\mathsf T}$，得到

$$
T_ju=\sum_{\substack{U\le k^N\\\dim U=j}}\pi(\gamma_U^{\mathsf T})u .
$$

[Lean 源码 · 用逆转置自同构变换 Hecke 求和](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=185#L178)

### L190 heckeGL_dual

设 $N=i+j$，记 $s=\varpi I$。对 $g\in D_i$，矩阵 $h=sg^{-1}$ 整且 $\varpi h^{-1}=g$ 整，行列式阶数为 $N-i=j$。同一变换是对合，因此 $D_j=sD_i^{-1}$。左平移 Hecke 支集相当于在求和结果上施加 $\pi(s)$，所以逆 $D_i$ 的算子再接 $\pi(s)$ 正好是 $T_j$。 [Lean 源码 · 左平移指标后比较两个双陪集的赋值条件](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=193#L187) · [Hecke 算子的左平移公式](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l78-apply_heckefun)

### L195 heckeGL_zero

L181 中零维子空间只有 $\{0\}$。它对应的转置代表属于 $D_0$，因此矩阵整且行列式为单位，属于 $K$。它固定 $u$，从而 $T_0u=u$。 [Lean 源码 · 识别唯一零维项及其整可逆性](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean&view=source&end=197#L195)
