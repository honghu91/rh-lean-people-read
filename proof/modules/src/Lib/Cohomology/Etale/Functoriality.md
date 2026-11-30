# Ext 的函子性和比较映射

### L18 abbrev

用加法性以及保持有限极限、有限余极限来记录函子的正合性。在这里的阿贝尔范畴中，这些条件保证保持短正合列。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L18)

### L20 H.smul_eq_push

系数作用将 $r$ 送到 $F$ 的自然自同态。Ext 上的标量作用定义为在第二变量中沿这个自同态推前，所以等式是定义本身。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=22#L20)

### L27 类型类实例 L27

阿贝尔群值函子范畴的过滤余极限及正合性逐对象计算，故从阿贝尔群继承 AB5 条件。自由阿贝尔群化的可表函子在各对象检测自然变换，给出分离对象所需的生成族。源码通过双反范畴等价 `opOpEquivalence` 将预层函子范畴的分离对象实例传到这里。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=28#L27)

### L33 H.dimension_shift_induction

对次数归纳。次数零的每个类由 `mk₀_bijective` 来自一个态射，适用起始条件。对 $x\in\operatorname{Ext}^{n+1}(N,F)$，把 $F$ 嵌入一个内射对象 $I$，取余核 $Q$，得到短正合列 $0\to F\to I\to Q\to0$。因 $I$ 内射，$\operatorname{Ext}^{n+1}(N,I)=0$。长正合性给 $x$ 是某个 $y\in\operatorname{Ext}^n(N,Q)$ 的连接像。连接映射是与短正合列的扩张类作 Yoneda 复合。归纳假设给 $P(y)$，由题设的传递条件得到 $P(x)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=36#L33)

### L43 mapExactFunctor_mapExactFunctor

按维数移位归纳。零次两边都把原态射送到同一复合函子的像。升次时，正合函子保持 Yoneda 复合，并把短正合列的扩张类送到像短正合列的扩张类。连续两次取像列等于取复合函子的像列，低次类的两种像由归纳假设相等，故升次类的两种像也相等。 [Ext 类的维数移位归纳](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean#l33-hdimension_shift_induction) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=44#L43)

### L46 mapExactFunctor_naturality

在次数零，等式是自然变换 $\eta$ 的自然性方块。按 L33 将升次类写为低次类与短正合列扩张类的 Yoneda 复合。$\eta$ 在此列的三项上给出两条正合像列间的态射。`extClass_naturality` 给出其扩张类拉回与推前相等。将这等式、低次自然性的归纳假设和 Yoneda 复合结合律合并，就得升次自然性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=49#L46)

### L53 H.map_id

拉回是预合成源箭头的零次 Ext 类。恒等态射的零次类是 Yoneda 复合的单位，因此拉回保持 $x$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L53)

### L55 H.map_comp

复合态射的零次 Ext 类等于两个零次类的 Yoneda 复合。用结合律，可先沿 $\alpha$ 拉回，再沿 $\alpha'$ 拉回，等于沿 $\alpha'\gg\alpha$ 一次拉回。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L55)

### L57 H.push_comp

推前是沿系数端的零次 Ext 类后复合。复合系数箭头对应两个零次类的复合。由结合律，先推前 $\beta$ 再推前 $\beta'$ 等于沿复合推前。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L57)

### L60 H.mapHom

固定系数及次数，将源箭头送到它诱导的拉回。零次嵌入 `mk₀` 及 Yoneda 复合在该变量可加，因此这是从范畴 Hom 群到加法同态群的加法映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L60)

### L62 H.map_push

拉回在左端预复合 $\alpha$ 的零次类，推前在右端后复合 $\beta$ 的零次类。Yoneda 结合律说明这两次复合可以交换执行顺序。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L62)

### L66 H.mapₗ

在 `H.map` 的加法性之外，还需证明与 $R$ 倍乘交换。用 L20 把倍乘写作系数端推前，再用 L62，直接得所需相容性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=67#L66)

### L69 H.mapExactFunctor_restrictAlong_id

沿恒等函子限制在每个对象与箭头上保持原数据。按 L33，次数零可直接检查；连接类由同一短正合列给出，而正合函子保持 Yoneda 复合。因此由归纳，映射固定每个 Ext 类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=70#L69)

### L74 IsCohomEquiv.of_isIso

若 $\alpha$ 可逆，沿 $\alpha^{-1}$ 拉回是沿 $\alpha$ 拉回的双侧逆。这由 L55 和 L53 分别对两个复合给出，所以各次拉回都双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=75#L74)

### L77 Comparison.pull_push

展开比较映射为限制、系数推前、源拉回。限制把沿 $\gamma$ 的推前送到沿 $\phi^*\gamma$ 的推前。题设的系数方块使这条路线与先推前 $c$ 的系数箭头再推前 $\gamma'$ 相同，见 L57。最后用 L62 把末端推前移过源拉回，得到右边。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=78#L77)

### L80 Comparison.id_pull

比较数据取 $F$ 上的恒等。限制部分由 L69 固定 Ext 类，恒等系数的推前也固定它。所剩的就是沿 $\alpha$ 的拉回，故两个映射各次相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=81#L80)

### L85 Comparison.trans

将 $\phi':C''\to C'$ 接到 $\phi:C'\to C$ 之前。系数箭头先沿 $\phi'$ 拉回第一个比较的系数箭头，再接第二个比较的系数箭头。这样得到从 $F$ 限制到 $C''$ 后到 $F''$ 的自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source#L85)

### L89 IsCohomEquiv.comp_iff

逐次用 L55 把沿 $\alpha'\gg\alpha$ 的拉回写成先沿 $\alpha$ 再沿 $\alpha'$。后者已逐次双射，消去它，复合双射恰当且仅当沿 $\alpha$ 的拉回双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=90#L89)

### L94 Comparison.pull_id_eq_push

测试范畴的限制取恒等，由 L69 可去掉。源的比较箭头也取恒等，其拉回由 L53 消去。于是整个比较就是沿 $\beta$ 推前。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=95#L94)

### L97 Comparison.pull_whiskerRight

把 $\eta:\phi\to\psi$ 诱导的限制函子之间的自然变换用于 L46。它说明在限制后，将 $\eta$ 用于系数端推前等价于用于源端拉回。再沿 $\beta$ 推前、沿 $\alpha$ 拉回，并用 L57、L55、L62 合并复合，得到所述等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=99#L97)

### L101 Comparison.map_pull_eq_pull_map

把左边的比较展开。随后沿 $a'$ 的拉回与比较中的源拉回合成沿 $a'\gg a$ 的拉回。用题设方块把此复合替成 $b$ 后接 $\phi^*\alpha$。沿 $\phi^*\alpha$ 的拉回来自对原沿 $\alpha$ 拉回的限制，且可和系数推前交换。将它移回到第一步，余下的就是沿 $b$ 的比较。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=102#L101)

### L104 Comparison.pull_trans

连续两次比较，先把第一次比较的限制、系数推前及源拉回沿第二个测试函子搬过去。L43 合并两次限制，L57 合并系数推前，得 L85 的系数箭头。用 L62 交换异侧的拉回和推前，再由 L55 合并源拉回，此处源箭头为 $\alpha'$ 后接第一个源箭头的限制。所得正是右边的复合比较。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FFunctoriality.lean&view=source&end=105#L104)
