# 总 Ext、杯积及其自然性

### L20 addCommGrp_tensor_hom_ext

把两个加群同态看成 $\mathbf Z$-线性映射。由 TensorProduct.ext'，若它们在每个纯张量上相等，则线性映射相等，再由 toIntLinearMap_injective 与 AddCommGrpCat.hom_ext 得原箭头相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=22#L20)

### L26 abTensorMap

把 $f,g$ 视为 $\mathbf Z$-线性映射，取 TensorProduct.map，随后忘到底层加群。它将 $a\otimes b$ 送到 $f(a)\otimes g(b)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=27#L26)

### L31 abTensor

先在乘积范畴上定义张量函子。对象对 $(F,G)$ 在 $c$ 处的值为 $F(c)\otimes_{\mathbf Z}G(c)$，箭头在每个分量上取 abTensorMap。自然性及两层函子律均可在纯张量上用两因子的函子律检验。最后用 curryObj 得到二变量函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=33#L31)

### L35 abTensor_hom_ext

对每个 $c$ 用 addCommGrp_tensor_hom_ext，把纯张量上的相等推广到该分量的相等。再用 NatTrans.ext。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=36#L35)

### L39 HasFlatValues

HasFlatValues 的见证为每个对象 $c$ 指定 $F(c)$ 的 $\mathbf Z$-平坦性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L39)

### L41 类型类实例 L41

在 $c'$ 处，复合函子的值为 $F(\phi(c'))$，直接使用 $F$ 在 $\phi(c')$ 处的平坦性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L41)

### L43 类型类实例 L43

在每个 $c$ 和 $a\otimes b$ 上，固定左因子后张量两个箭头的和，按 tmul_add 等于两个张量箭头之和。用 abTensor_hom_ext。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L43)

### L45 类型类实例 L45

固定右因子，在纯张量上用 add_tmul，再用 abTensor_hom_ext。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L45)

### L47 类型类实例 L47

对一条短正合列逐对象求值，得到阿贝尔群中的短正合列。因 $F(c)$ 平坦，Module.Flat.lTensor_exact 给出左张量后的逐对象正合性。由 exact_of_app 及 ExactFunctor.exact_tfae 所用的正合性判据，左张量函子正合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=49#L47)

### L51 类型类实例 L51

同样先逐对象求值，再用 Module.Flat.rTensor_exact 对右因子 $F(c)$ 张量。由 exact_of_app 和短正合列判据，右张量函子正合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=53#L51)

### L59 H.add

同一次数的两个类在原有 Ext 加群中相加。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L59)

### L61 addCommGroupH

取 Ext 原有的阿贝尔群结构，用定义相同的 H.add 表达加法，所有公理由原结构给出。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L61)

### L64 TotalH

取各个非负次数 $n$ 的 $\operatorname{Ext}^n(N,F)$ 的直和，元素只有有限个非零分量。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L64)

### L68 TotalH.comp

对次数 $a,b$ 的分量，用 bilinearComp 取 Yoneda 复合，并嵌入次数 $a+b$。该配对双加，依次用 DirectSum.toAddMonoid 在两个变量上延拓，得到总群的双加映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=69#L68)

### L71 TotalH.comp_of

在两个直和生成分量上，DirectSum.toAddMonoid 的求值公式给出次数 $a+b$ 的 Yoneda 复合。用给定的次数等式识别为第 $n$ 分量。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=72#L71)

### L76 CategoryTheory.Abelian.Ext.toTotalH

把齐次类 $x$ 沿 DirectSum.of 嵌入其次数 $n$ 的分量。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L76)

### L82 TotalH.map

在每个次数用正合函子的加性映射 mapExtAddHom，再用 DirectSum.map 把这些映射合成总群上的映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=83#L82)

### L85 TotalH.map_map

在齐次分量上，等式化为 mapExactFunctor_mapExactFunctor。两个总群映射可加，由直和的零、齐次生成元及加法推广。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=86#L85)

### L90 TotalH.mapThenComp

先对 $x$ 用正合函子 $\Phi$ 诱导的总群映射，再在右边与固定的总类 $u$ 作 Yoneda 复合，两步均可加。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L90)

### L94 TotalH.comp_assoc

等式对三个变量分别可加，故用 DirectSum.induction_on 化到齐次类。此时两侧在次数 $a+b+c$ 且由 Ext.comp_assoc 相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=95#L94)

### L98 TotalH.homClass

把普通箭头 $f$ 通过 Ext.mk₀ 识别成零次 Ext 类，再嵌入总群。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L98)

### L102 TotalH.pullbackAlong

固定零次类 $\mathrm{homClass}(f)$ 作左边的 Yoneda 因子，得到沿 $f$ 的拉回同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L102)

### L104 TotalH.map_of

DirectSum.map 在一个齐次生成元上的值是在同一次数施加 $\Phi$ 所诱导的 Ext 映射，再嵌入直和。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L104)

### L106 TotalH.map_homClass

先用 map_of 化到零次，再用 mapExactFunctor_mk₀，即 $\Phi$ 送 $\mathrm{mk}_0(f)$ 到 $\mathrm{mk}_0(\Phi f)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L106)

### L108 TotalH.map_comp

分别按 $x,y$ 作直和归纳。零与和由可加性处理，齐次情形由 comp_of、map_of 及 mapExactFunctor_comp。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=109#L108)

### L113 TotalH.map_homClass_comp

在 map_comp 中把左因子取为 $\mathrm{homClass}(f)$，再用 map_homClass。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=114#L113)

### L116 TotalH.homClass_comp

把两零次类用 comp_of 复合。Ext.mk₀ 保持普通箭头的复合，故结果是 $f\mathbin{\gg}g$ 的零次类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L116)

### L118 TotalH.map_extClass

化到扩张类所在的一次分量，由 mapExactFunctor_extClass，正合函子把短正合列的扩张类送到映射后短正合列的扩张类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L118)

### L120 TotalH.homClass_comp_of

由 comp_of，拉回一个齐次类就是与 $f$ 的零次类在左边 Yoneda 复合。这正是该次数的 H.map。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L120)

### L122 TotalH.of_comp_homClass

由 comp_of，右合 $f$ 的零次类保持次数，并在该次数施行 H.push。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L122)

### L124 TotalH.comp_id

在每个齐次分量上，后合恒等的零次类给回原类。由可加性推广到总群。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L124)

### L126 TotalH.comp_homClass_eq

两个同态在第 $n$ 个生成分量上均由 homClass_comp_of 给出第 $n$ 次 H.map，故由 DirectSum 同态的外延性相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L126)

### L128 TotalH.id_comp

代入 comp_homClass_eq，逐次数用 H.map_id。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L128)

### L130 TotalH.map_id

按直和分量比较，用 mapExactFunctor_restrictAlong_id 处理每一次数。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L130)

### L132 TotalH.naturality

两个表达式都关于 $x$ 可加，故只需比较一个齐次类。此时左边是沿 $\eta_F$ 推前 $\Phi(x)$，右边是沿 $\eta_N$ 拉回 $\Psi(x)$，由 mapExactFunctor_naturality 相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=133#L132)

### L135 TotalH.smul_eq_comp

在齐次分量上，系数 $r$ 的标量作用由 H.smul_eq_push 识别为沿 $\mathrm{CoeffAction.act}(r)$ 推前，等于右合其零次类。由直和的可加性推广。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=136#L135)

### L138 TotalH.comp_smul

由 smul_eq_comp 把两边的数乘都改写为右合相同的零次类，再用 TotalH.comp_assoc。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L138)

### L142 TotalH.comp_assoc_of_eq

用 $e$ 将 $z$ 换为 $\mathrm{comp}(x,y)$，然后用 TotalH.comp_assoc。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=143#L142)

### L147 TotalH.homClass_comp_homClass_comp

两次拉回为依次左合 $g,f$ 的零次类。按 TotalH.comp_assoc 重排，再用 homClass_comp 把两零次类合为 $f\mathbin{\gg}g$ 的零次类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=148#L147)

### L152 TotalH.map_comp_assoc

先用 map_comp 将 $\Phi(x\cdot y)$ 展为 $\Phi(x)\cdot\Phi(y)$，再按 TotalH.comp_assoc 改变括号。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=154#L152)

### L156 TotalH.mapThenComp_comp

展开 mapThenComp，用 map_comp_assoc，最后以 $z$ 代换 $\mathrm{map}(\Phi)(x)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=157#L156)

### L159 TotalH.comp_assoc_of_sq

把左右两边都用 TotalH.comp_assoc 写成先复合前两个因子再右合 $u$，代入给定等式 $h$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=160#L159)

### L163 TotalH.exact_precomp

设 $\xi$ 的次数为 $e$，$\zeta$ 的次数为 $b$。由复合的结合律与 $\zeta\cdot\xi=0$，第一同态的像包含于第二同态的核。反过来，若总类 $y$ 满足 $\zeta\cdot y=0$，则取其第 $b+n$ 分量，得到 $\zeta\cdot y_n=0$。该分量公式可在直和生成元上检验，因为 $b+i=b+n$ 当且仅当 $i=n$。按假设，$y_n=0$ 或存在 $a,x$ 满足 $e+a=n$ 及 $\xi\cdot x=y_n$。因此 $y$ 的每一个齐次分量都在第一同态的像中。$y$ 是其有限个支撑分量的和，故也在像中。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=168#L163)

### L173 TotalH.exact_triangle

对 $0\to S_1\xrightarrow{f}S_2\xrightarrow{g}S_3\to0$ 用 LongExactSeq.contravariant。三条相邻复合皆为零，分别对应 $g\circ f=0$、边界前的拉回以及边界后的拉回。应用 exact_precomp 将问题化到各次数。在 $S_2$ 和 $S_1$ 处分别用 L.exact_f_g 与 L.exact_g_delta。对 $S_3$，正次数 $n+1$ 用 L.exact_delta_f，前像在 $S_1$ 的次数 $n$。零次时 $g^*$ 是单射，故核只含零。由此三处皆正合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=178#L173)

### L182 TotalH.sectionEquiv

由 homReprEquiv 和 Ext.addEquiv₀，$G(c)$ 与 $\operatorname{Ext}^0(\mathbf Z[h_c],G)$ 加法同构。$\mathbf Z[h_c]$ 是自由阿贝尔可表函子，故为射影对象，正次数 Ext 为零。零次分量的嵌入由 DirectSum.of_injective 单射，每个总类又等于其零次分量的嵌入，因此该嵌入双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=184#L182)

### L188 IsCohomEquiv.bijective_totalH

由 comp_homClass_eq，总群拉回是各次数拉回的直和。IsCohomEquiv 使各分量双射，用这些分量的同构及其逆构造直和同构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=189#L188)

### L195 TotalH.cup

先在 $y$ 左侧张量 $M$，得到从 $M\otimes N$ 到 $M\otimes G$ 的总 Ext 类。再与 $x$ 右侧张量 $G$ 后的类复合，得到从 $M\otimes N$ 到 $F\otimes G$ 的类。两个张量函子由设定的逐点平坦性而正合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source#L195)

### L197 TotalH.cup_comp_homClass_left

由 map_comp，右张量 $G$ 后，$x$ 右合 $\beta$ 变成 $(x\otimes G)$ 右合 $\beta\otimes G$ 的零次类。用结合律把这一末端因子移到整个杯积之后。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=198#L197)

### L200 TotalH.cup_comp_homClass_right

由 map_comp，$M$ 左张量后，$y$ 右合 $\gamma$ 给出中间的零次箭头 $M\otimes\gamma$。对自然变换 $-\otimes\gamma$ 用 TotalH.naturality，该箭头越过 $x$ 的张量类后变成末端的 $F\otimes\gamma$。再用结合律。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=202#L200)

### L208 cup

用正合函子 $M\otimes-$ 作用于 $y$，用 $-\otimes G$ 作用于 $x$，依此顺序作 Yoneda 复合，次数由 $b+a=n$ 指定。最后沿 $\mu:F\otimes G\to K$ 推前。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=209#L208)

### L211 TotalH.cup_of

对两个齐次类先展开 TotalH.cup，由 map_of 与 comp_of 得次数 $b+a=n$ 的齐次 Yoneda 复合，再以 of_comp_homClass 将后合 $\mu$ 写成同次数的推前。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=212#L211)

### L216 cup_map

设 $z$ 为 $x$ 沿 $-\otimes G$ 张量后再沿 $\mu$ 推前的类。对自然变换 $\alpha\otimes-$ 及类 $y$ 用 mapExactFunctor_naturality，得到沿 $\alpha\otimes G$ 推前 $M'\otimes y$ 等于沿 $\alpha\otimes N$ 拉回 $M\otimes y$。把此等式右合 $z$。利用 Yoneda 结合律与函子保持复合，把 $\alpha$ 和 $\beta$ 的拉回写成源端箭头 $\gamma'\mathbin{\gg}(\alpha\otimes 1)\mathbin{\gg}(1\otimes\beta)=\gamma$。因而积的两次因子拉回与沿 $\gamma$ 拉回整个积给出相同类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=220#L216)

### L228 TotalH.pull_twist

展开 $y=c.\mathrm{pull}(A)(x)$。对 $\sigma:\psi\to\phi\mathbin{\gg}\psi$ 用 Comparison.pull_whiskerRight，把沿系数端 $\sigma_F$ 的推前移成沿空间端 $\sigma_N$ 的拉回。系数方块给出 $\beta\mathbin{\gg}s=\sigma_F\mathbin{\gg}\phi^*\beta$，空间方块给出 $\alpha\mathbin{\gg}\phi^*A=A\mathbin{\gg}\sigma_N$。限制的复合律将两侧写成所得的同一拉回，再嵌入总群。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=232#L228)

### L237 Comparison.pull_comp_restrictAlong

沿站点函子限制保持 Yoneda 复合。对 $\eta$ 诱导的两限制函子间的自然变换与 $\xi$ 用 mapExactFunctor_naturality，得到在 $N$ 端沿 $\eta_N$ 的推前可改为在 $N'$ 端沿 $\eta_{N'}$ 的拉回。右合限制后的 $x$ 及系数映射，用结合律和限制的复合律，正得到两种 Comparison.pull 的公式。最后嵌入次数 $n$ 的分量。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=241#L237)

### L246 Comparison.pull_cup

将 $x,y$ 沿 $c.\phi$ 限制后沿 $\beta=c.\mathrm{coeffHom}$ 推前，记为 $x',y'$。限制按对象与张量交换，并由 mapExactFunctor_comp 保持 Yoneda 复合。对自然变换 $-\otimes\beta$ 和限制后的 $x$ 用 mapExactFunctor_naturality，把来自 $y'$ 的中间系数箭头移过 $x$。末端系数箭头的复合成为 $(\beta\otimes\beta)\mathbin{\gg}\mu'$，由 $h_\mu$ 等于限制后的 $\mu$ 再合 $\beta$。故推前限制后的积就是以 $\mu'$ 作配对的 $x',y'$ 的积。

在源端，$\eta$ 作用于 $N\otimes N'$ 的箭头等于 $\eta_N\otimes\eta_{N'}$，由纯张量上的公式验证。用 cup_map 将沿该箭头的拉回移到两个因子上，再消去恒等拉回，即得结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FCupProduct.lean&view=source&end=253#L246)
