# 带局部标签的素数次循环基变换

### L17 inflateConj

在整局部一般线性群上，先取矩阵的剩余类，再取给定函数 $\chi$ 的复共轭值。群的其余元素赋值零。所得测试函数只依赖整矩阵模有限位的约化。[Lean 源码 · 定义](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=17#L15)

### L23 exists_rep_inflateConj

固定标准形式空间的局部子表示 $W$，取其中由主同余核固定的部分 $V$。该核在整紧群中正规，故 $V$ 由整群保持，且核作用平凡。整群到剩余一般线性群的约化满射，所以作用下降为表示 $\rho$。将 $\bar\chi$ 膨胀到整群并求 Hecke 作用，以每个剩余类的一个整提升为代表，展开得到 $\sum_x\overline{\chi(x)}\rho(x)$。同余不变性已经满足，故 $\mathrm{HasLabel}$ 等价于该算子在给定向量上的值非零。 [Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=36#L23)

### L38 reduceGL_map_locMap

取原局部矩阵的一个整条目。用底域整数的像代表它的剩余值，则两者的差的局部赋值严格小于 $1$。扩域嵌入保持严格小于 $1$ 的条件，所以这两个元素在扩域剩余域仍同余。由给定的剩余域同态和底整数相容，新矩阵该条目的剩余值就是原剩余值的像。逐项比较得到矩阵的约化与扩域交换。[Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=44#L38)

### L58 isLocalMatching_shintani

设 $E'/E$ 为素数次数的循环扩张。在底域的分裂位点 $w$，假设上方只有位点 $u$，且剩余次数等于扩张次数。另假设 $\mu$ 在 $w$ 的局部 idèle 上平凡。取剩余域 Frobenius $\phi$，其阶为扩张次数，并取提升它的 Galois 元 $\sigma$。使用主同余层的基变换与分裂处的局部收缩，比较正规化的同余陪集和相应的扭曲范数。 [主同余层的基变换](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean#l57-exists_basechange_level) · [分裂处的局部收缩](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean#l62-islocalretraction_atsplit) · [Lean 源码 · 选择 Frobenius 与层](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=71#L55)

对整矩阵 $\delta$，形成剩余域半直积元素 $(\bar\delta,\phi)$。逐次使用约化与扩域的相容性，归纳得到第 $m$ 次幂的矩阵分量是连续扭曲范数 $\delta\,\sigma(\delta)\cdots\sigma^{m-1}(\delta)$ 的约化，Galois 分量为 $\phi^m$。所以在满周期幂后，矩阵分量由下降到 $w$ 的范数的剩余类描述。 [约化与扩域交换](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean#l38-reducegl_map_locmap)

Shintani 的下降条件把半直积中 $(\bar\delta,\phi)$ 上的值化为底域类函数在该范数类上的值。类函数性给出扭曲共轭下的不变性。主同余层和局部收缩的比较同时处理可匹配的支持与它们的平均归一化。逐类应用上述范数关系，得到膨胀到两边整群的共轭测试函数在 $\sigma$ 下满足局部匹配。[Lean 源码 · 扭曲幂的约化与匹配](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=88#L72)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=88#L58)

### L93 exists_baseChange_hasLabel

设 $f$ 的底域标签由字符 $\Xi$ 给出，且已给 Shintani 提升 $\Xi'$。从提升选择剩余域半直积的一个字符 $S$。局部匹配引理给出两边的测试函数，而底域测试的作用由约化后的表示写成带 $\Xi$ 权的群代数作用。 [Shintani 局部匹配](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean#l58-islocalmatching_shintani) · [测试函数的群代数作用](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean#l23-exists_rep_inflateconj)

在包含 $f$ 的有限维局部子表示内，若底域测试的迹为零，字符平均的消失判据使带 $\Xi$ 权的算子为零。这与标签要求它在 $f$ 上非零矛盾。因此弱基变换定理给出上域特征形式，其本身是扭曲测试算子的一个非零像，并在 $w$ 之外具有所需的特征系统。 [由匹配测试函数得到弱基变换](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean#l151-exists_isweakbasechange_of_matching) · [字符平均的消失判据](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l63-ischargroupalgelem_eq_zero_iff) · [Lean 源码 · 匹配与非零迹](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=104#L90)

记 $A$ 为上域剩余群上系数为 $\overline{S(g,1)}$ 的群代数元素，$B$ 的系数为 $\overline{S(g,\phi)}$。若 $A$ 在某个有限维表示上作用为零，取迹得到零字符平均。再对半直积字符用带平移的消失引理，得到 $B$ 在该表示上也作用为零。群代数的中央块判据于是给出 $B=UAB$。弱基变换所得的非零向量在 $B$ 的像中，若 $A$ 将它消去，这个分解就使它为零。因此它的 $A$ 作用非零。Shintani 提升在恒等 Galois 分量的限制给出 $S(g,1)=\Xi'(g)$，所以该向量具有上域标签。 [带平移的字符平均消失](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l56-ischargroupalgelem_eq_zero) · [群代数的中央块判据](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l20-irreducible_criteria_of_isclassfunction) · [Lean 源码 · 将扭曲测试转为标签非零](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=110#L105)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean&view=source&end=110#L93)
