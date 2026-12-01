# 粗界使用的同余条件与几何集合

填充论证要同时检查辅助位点处的约化、框架向量的配对以及无穷位盒中的大小。以下把这些条件写成后面可直接引用的定义。 [约化条件所在模块](#l16-fillingreduction_apply_congr "从这组定义或引理的第一条中文小节开始")

## 辅助位点的向量稳定子

### L16 Filling.reduction_apply_congr

两个整矩阵在 $(a,b)$ 处的项相等，将该等式送入位点 $w$ 的剩余域即可。约化逐项进行，所以两个约化矩阵在该项仍相等。 [Lean 源码 · 对相同项应用剩余域商映射](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=17#L16)

### L19 Filling.exists_reduceAboveG_eq

对每个选定位点 $w$ 与布尔指标 $b$，取目标剩余值 $t_{w,b}$ 的一个整提升 $a_{w,b}$。记 $e_w$ 为在 $w$ 取 $1$、其余有限位点取 $0$ 的幂等元。对于直接约化，取 $a_{w,0}e_w$。对于约化前要取共轭的情形，取 $\overline{a_{w,1}e_w}$，支撑于 $\bar w$。将所有这些整阿代尔相加得到 $y$。选定位点各自不同，且与任何选定位点的共轭不交，所以取任一要求的直接或共轭约化时，只有指定项贡献，并且贡献正是 $t_{w,b}$。 [Lean 源码 · 用位点幂等元把剩余值分别提升](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=23#L19)

### L27 Filling.vectorFixer

给定选定位点 $w$ 及一个非零框架坐标向量 $v$。先用框架包含矩阵把 $v$ 嵌入全空间。对约化矩阵 $s$，若布尔指标为假，要求它在 $w$ 的分量固定此向量。若为真，要求酉形式给出的逆转置共轭矩阵固定此向量。两种情形都是把一般线性群的向量稳定子沿群同态拉回。 [Lean 源码 · 向量稳定子的拉回](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=29#L25) · [数学证明 · 共轭约化与逆转置的等式](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l130-intgl_map_reduceaboveg)

### L33 Filling.FixesNormAtLeast

在两颗辅助素数上方的选定位点和共轭位点中，选一个有限集。若其剩余域阶的乘积至少为 $x$，且 $s$ 在每个位点都固定某个非零框架向量，就记为 $\mathrm{FixesNormAtLeast}(s,x)$。允许各位点使用不同向量。 [Lean 源码 · 按剩余域阶和存在的固定向量定义](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=34#L31)

### L38 Filling.fixingSet

对第一颗辅助素数的一组选定位点 $\Sigma$ 指定固定向量，要求 $s$ 在 $\Sigma$ 的每个位点固定对应向量。若 $\Sigma$ 已包含第一颗素数的全部选定位点，这就是全部条件。若未包含全部，还要求存在一个该素数上方的选定位点，使 $s_w$ 的框架乘积矩阵的每个前导子式非零。 [Lean 源码 · 固定向量和前导子式的条件](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=39#L36)

## 链接与框架条件

### L45 Filling.zFormPair

取中间形式矩阵中 $z$ 对应的一行，将两份该行排成块对角矩阵。作用在一对中间向量上，分别给出两向量与 $z$ 的配对。 [Lean 源码 · 两份 $z$ 行构成的块对角矩阵](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=45#L43)

### L51 commonLink

先取 $\gamma$ 和 $\gamma'$ 的链接的交。再要求向量对的两分量都与 $z$ 正交，即取与上一个矩阵核的交。最后投影到第一分量的 $X_0$ 坐标，所得子空间就是共同链接。 [Lean 源码 · 两次相交再取 $X_0$ 投影](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=52#L49)

### L56 HasCommonFlagVector

在框架 $F$ 及其像 $\gamma F$ 上分别取系数 $x,y$。两者都只用截至第 $a$ 个的框架向量，在第 $a$ 处的系数分别指定为 $c,c'$。若可选到这些系数使 $Fx=\gamma Fy$，则两条旗标在该层有一个规定首项的共同向量。 [Lean 源码 · 共同向量的系数等式及高次项消失](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=57#L54)

### L61 IsNormalForm

对所有 $a\ge j$，要求存在上面的共同向量，且首项系数是同一个 $c$ 与 $1$。常数 $c$ 满足 $c\bar c=1$。这定义第 $j$ 层所用的正规形条件。 [Lean 源码 · 将各层共同向量以同一个单位模系数归一](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=62#L59)

### L68 Filling.ratGram

有理形式在两个外侧方向由双曲对配对，中央由 $X_0\oplus Ez$ 的中间形式给出。取该分块形式的 Gram 矩阵作为 $\mathrm{ratGram}$。 [Lean 源码 · 有理全空间 Gram 矩阵](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=68#L66)

### L72 Filling.linkForm

在两个中间空间的直和上取第一份的形式减第二份的形式。其 Gram 矩阵为 $\operatorname{diag}(T,-T)$，用于检查链接子空间的正交性。 [Lean 源码 · 链接的差形式](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=72#L70) · [数学证明 · 链接等于其正交补](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal)

### L76 Filling.classCoord

类 $c$ 的格基矩阵将格坐标送入有理框架。其逆把有理坐标写回类 $c$ 的格基坐标，定义为 $\mathrm{classCoord}(c)$。 [Lean 源码 · 以类格基的逆定义坐标矩阵](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=76#L74)

### L80 Filling.classCoordX₀

若向量原在 $X_0$ 中，先作用类代表的逆 $c^{-1}$，再用中间格基的换基矩阵 $C$ 读出坐标。因此标准 $X_0$ 基向量在该类的中间格中的列为 $C c^{-1}$。 [Lean 源码 · 对 $X_0$ 限制类格坐标](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=80#L78)

### L85 Filling.countWeight

记 $\overline{\mathcal S}$ 为 Bessel 子群的有限约化像、$C$ 为列类集、$\tau$ 为尾部尺度。第 $i$ 层计数的权为 $|\overline{\mathcal S}|\,|C|\,N^{-k f}(2\tau^2)^i$。它记录约化像、列类以及每层的尺度因子。 [Lean 源码 · 计数权的定义](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=86#L82)

### L92 Filling.HasLevel

第 $j$ 层同时要求正规形成立且第 $j$ 个前导子式非零。对于 $j\le\varrho$，框架判别量必须为零。对于 $j>\varrho$，判别量必须非零。 [Lean 源码 · 前导子式和判别量一起确定层条件](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=93#L90)

### L97 Filling.CongruentTerms

固定两端列类 $c,c'$。有理元 $\gamma,\gamma'$ 同余，指存在同一个有限剩余类 $s$，使两者都是 $(c,s,c')$ 的项。 [Lean 源码 · 同余项共享有限约化类](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=98#L95)

### L102 Filling.termDiscNorm

对框架判别量 $\mathrm{termDisc}(\gamma)$ 在每个无穷位取复绝对值，再相乘，得 $\mathrm{termDiscNorm}(\gamma)$。 [框架判别量的定义](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l167-fillingtermdisc) · [Lean 源码 · 取判别量的无穷位绝对值乘积](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=102#L100)

## 无穷位盒与相位

### L106 Filling.boxedPoints

取每个分量 $y_v$ 同时落在给定尺度的框架盒与 Bessel 截断区域的无穷点 $y$。这样同时控制框架向量大小和截断函数的支撑。 [Bessel 截断区域](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l33-incut) · [Lean 源码 · 在每个无穷位取框架盒和截断区域的交](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=107#L104)

### L111 Filling.IsNear

若存在盒中的 $y$，使 $\gamma_\infty^{-1}y$ 也在盒中，则 $\gamma$ 满足近项条件。等价地，无穷位盒与它在 $\gamma_\infty$ 下的左移相交。 [Lean 源码 · 以两个点都在盒内定义近项](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=111#L109)

### L115 Filling.CharsAgree

对每一对有理幺幂元 $u,u'$，若 $u\gamma=\gamma u'$，要求有限幺幂字符在 $u$ 和 $u'$ 上的值相同。就是说，在交群 $\mathcal U\cap\gamma\mathcal U\gamma^{-1}$ 上，字符与经 $\gamma$ 共轭拉回的字符一致。 [Lean 源码 · 有理幺幂共轭时比较两个字符值](/?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean&view=source&end=116#L113)
