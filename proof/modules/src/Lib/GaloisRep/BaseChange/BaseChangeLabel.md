# 带局部标签的素数次循环基变换

### L17 inflateConj

在整局部一般线性群上，先取矩阵的剩余类，再取给定函数 $\chi$ 的复共轭值。群的其余元素赋值零。所得测试函数只依赖整矩阵模有限位的约化。[Lean 源码 · 定义](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=17#L15)

### L23 exists_rep_inflateConj

固定标准形式的一个局部子表示 $W$，取其中由主同余核固定的部分 $V$。该核是整紧群的正规子群，故 $V$ 由整群作用保持，且核作用平凡。整群到剩余一般线性群的约化满射，因而作用通过剩余群分解为 $\rho$。将共轭类函数 $\bar\chi$ 膨胀到整群并求 Hecke 作用时，以每个剩余类的一个整提升为代表。展开求和就得到 $\sum_x\overline{\chi(x)}\rho(x)$。主同余不变性已满足，因此 $\mathrm{HasLabel}$ 等价于该群代数元素在向量上的值非零。[Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=36#L23)

### L38 reduceGL_map_locMap

取原局部矩阵的一个整条目。用底域整数的像代表它的剩余值，则两者的差的局部赋值严格小于 $1$。扩域嵌入保持严格小于 $1$ 的条件，所以这两个元素在扩域剩余域仍同余。由给定的剩余域同态和底整数相容，新矩阵该条目的剩余值就是原剩余值的像。逐项比较得到矩阵的约化与扩域交换。[Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=44#L38)

### L58 isLocalMatching_shintani

设 $E'/E$ 是素数次循环扩张，在分裂位点 $w$ 惰性，唯一上方位点为 $u$，且定义扩张的角色在 $w$ 平凡。剩余域的 Frobenius $\phi$ 有全扩张阶，取延拓它的全局 Galois 元 $\sigma$。使用主同余层的基变换和局部收缩关系，在连续局部群上先比较正规化的层同余类与相应扭曲范数。[Lean 源码 · 选择 Frobenius 与层](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=71#L55)

对整矩阵 $\delta$，先形成剩余半直积元素 $(\bar\delta,\phi)$。由 L38 对每次相乘约化，归纳得到它的第 $m$ 次幂的矩阵部分是连续扭曲范数 $\delta\,\sigma(\delta)\cdots\sigma^{m-1}(\delta)$ 的约化，Galois 部分是 $\phi^m$。因此在满周期幂后，矩阵部分可用下降到 $w$ 的范数剩余类描述。

Shintani 的下降条件把半直积中 $(\bar\delta,\phi)$ 上的值化为底域类函数在该范数类上的值。类函数性给出扭曲共轭下的不变性。主同余层和局部收缩的比较同时处理可匹配的支持与它们的平均归一化。逐类应用上述范数关系，得到膨胀到两边整群的共轭测试函数在 $\sigma$ 下满足局部匹配。[Lean 源码 · 扭曲幂的约化与匹配](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=88#L72)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=88#L58)

### L93 exists_baseChange_hasLabel

设 $f$ 的底域标签为字符 $\Xi$，并给定它的 Shintani 提升 $\Xi'$。从提升取剩余半直积的一个字符 $S$。L58 给出两边测试函数的匹配，其底域测试经 L23 就是 $\Xi$ 的加权群代数作用。

为了应用弱基变换，需检验相应局部测试的迹非零。在包含 $f$ 的局部有限维空间上，若该迹为零，字符平均的消失判据使整个 $\Xi$ 加权算子为零。这与 $f$ 的标签作用非零矛盾。因而弱基变换给出一个新特征形式，它由上域的扭曲测试作用得到，且具有所需的层外特征系统。[字符平均的消失判据](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l63-ischargroupalgelem_eq_zero_iff) · [Lean 源码 · 匹配与非零迹](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=104#L90)

记 $A$ 为上域剩余群上由 $\overline{S(g,1)}$ 构造的群代数元素，$B$ 为由 $\overline{S(g,\phi)}$ 构造的元素。任何有限维表示若被 $A$ 消去，取迹所得的字符内积为零。对半直积的字符应用带平移的平均消失引理，推出 $B$ 也消去这个表示。因此按群代数的中央块判据，可写 $B=UAB$。弱基变换所得非零向量来自 $B$ 的作用，若它再被 $A$ 消去，这个分解会使它为零。所以它的 $A$ 作用非零。$S(g,1)$ 的下降等于 $\Xi'(g)$，这正给出上域标签。[群代数的中央块判据](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l20-irreducible_criteria_of_isclassfunction) · [Lean 源码 · 将扭曲测试转为标签非零](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=110#L105)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=110#L93)
