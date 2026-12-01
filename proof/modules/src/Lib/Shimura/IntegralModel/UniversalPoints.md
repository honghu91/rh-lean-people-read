# 主级、分裂位同源与通用族的复点

### L20 levelGU_inf_one

主级 $K(\mathfrak N)$ 的元素都是整酉相似变换。没有素位包含 $1$，因此由 mem_levelGU_of_local，每个这样的元素在 $K(1)$ 中。取交得到原群。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=21#L20)

### L25 exists_level_conj_mem

对原有限集及 $(1,1)$ 中每个 $(\mathfrak m,g)$，共轭 $k\mapsto g^{-1}kg$ 在单位处连续。由两个级参数非零，其整同余条件的交是单位的开邻域。取这些条件逆像的有限交，再用 exists_congruenceGL_subset 选包含其中的主同余邻域，记其级为 $m\ne0$。共轭保持 $GU$，故对 $K(m)$ 的元素得到所需的两个主级条件。对新添的 $(m,1)$，第二个条件正是原成员关系，第一个已由 $(1,1)$ 的条件给出。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=32#L25)

### L36 NonzeroTorsion

NonzeroTorsion 是阿代尔挠模中被非零 $\mathfrak m$ 杀掉的元素所成子模里，进一步要求底元素非零的子类型。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L36)

### L38 finite_torsionBy

被 $\mathfrak m$ 杀掉等价于被主理想 $(\mathfrak m)$ 杀掉。由 card_torsionBySet_adelicTorsion，这个子模的基数是非零的理想范数幂，故该类型有限。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=40#L38)

### L42 类型类实例 L42

由 $\mathfrak m\ne0$，该主同余条件在紧群 $\mathrm{GL}_n(\widehat O_E)$ 中给出开子群，故其指数有限。$K(\mathfrak N)$ 是整群的子群，限制到它时取交，所得相对指数仍有限。这就是 subgroupOf 在此处的指数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=44#L42)

### L56 exists_residue_torsion_emb

对剩余域向量 $x$ 取整数向量提升 $\tilde x$，在 $w$ 分量放入 $\varpi_w^{-1}\tilde x$，其余分量取零，记所得向量为 $v$。v_uniformizer_inv_mul_le_one_iff 说明 $[v]=0$ 当且仅当 $\tilde x$ 模 $w$ 为零。因此取类的映射之核恰是到剩余域向量空间的满射之核。沿此满射的商等价下降，得到良定义的单射 $\rho$。
 
$\rho$ 的像被理想 $w$ 杀掉。由 card_torsionBySet_adelicTorsion 与剩余域基数公式，两者都具有 $q_w^n$ 个元素，故像等于全部该挠子模。若先作用整矩阵 $g$，向量仍只在 $w$ 分量可能非零，该处分子改为 $g_w\tilde x$。同一个整性判据使其扭类为零等价于 $\bar g_w x=0$，即 $x$ 属于相应的 residueKer。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=71#L56)

### L79 smul_torsionClass_eq_zero_iff

标量倍在商上由逐项乘 $a$ 给出，结果为零等价于每个分量整。用赋值保持乘法，并把 $a$ 的局部赋值认成 $u.\mathrm{intValuation}(a)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=81#L79)

### L83 heckeIsogeny_inv_at_eq_basicCosetRep

安全性中的分裂条件使 $w$ 在二次子域下方的位不同于其共轭位，故中心标量在 $w$ 处为 $1$。conjAtSplit 在 $w$ 取逆转置，与构造时的转置相合为 basicCosetRep 的逆。对整个同源元素取逆，即得该代表。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=85#L83)

### L87 heckeIsogeny_inv_mulVec_of_ne

取 $u$ 分量与矩阵乘向量交换。由下方位的假设，中心标量在该分量为 $1$，并且 $u$ 也非 $w$ 的共轭位。由 evalAt_conjAtSplit_of_ne，局部嵌入因子为恒等，故逆作用不改变该处向量。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=90#L87)

### L92 isScalarFrame_heckeIsogeny

设 $j$ 为 $C$ 的剩余域维数。用 finIdeleAbs_adeleNorm 将中心逆标量的模数算回 $w$，再用局部范数公式得 $q_w^j$。由 centralScalar_mem_GU，中心部分是该有理倍的标量框架。另一个因子为酉变换，乘上它保留这个框架关系。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=95#L92)

### L97 heckeIsogeny_torsionClass

记 $g$ 为 heckeIsogeny，$t=D.\beta-b$。若 $[v]$ 在给定级的挠子模中，在含 $\mathfrak N$ 的素位，安全性与 L87 使 $g^{-1}v$ 和 $v$ 分量相同。在其他素位，因 $\mathfrak N$ 局部为单位，$v$ 已整，而 $g^{-1}$ 逐项整，故差也整。逐位取商即得 $[g^{-1}v]=[v]$。
 
再设 $t^N[v]=0$ 且 $[g^{-1}v]=0$。在 $w$ 处，L83 将后一条件写为 $A v_w$ 整，其中 $A$ 是 basicCosetRep。由基本双陪集条件，$\varpi_w A^{-1}$ 整，故 $\varpi_w v_w$ 整，每个 $a\in w$ 都使 $av_w$ 整。在 $u\ne w$ 且 $t\notin u$ 时，$t$ 是局部单位，前一条件说明 $v_u$ 整。若 $t\in u$，则 $u$ 无法位于 $w$ 下方素位的共轭之上，因为 $D.\beta$ 来自二次子域，这会由共轭把 $\overline{D.\beta}-b$ 送入 $w$，与互素条件矛盾。于是 L87 给出 $v_u=(g^{-1}v)_u$，也整。结合各位知任意 $a\in w$ 杀掉 $[v]$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=113#L97)

### L126 UniversalFamily

通用族的数据包括 Dedekind 基环 $R$、其上的基概形及 theta 族。基概形承载射影嵌入且相对光滑维数为 $|D.\mathrm{Index}|-1$。对每个解析族参数有复点和对应环面模型，并要求在解析参数与一致化变量上全纯，且这些复点在底空间稠密。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=136#L126)

### L143 类型类实例 L143

有限离散图的极限就是有限积。$\mathrm{Over}(S)$ 具有这些积，由既有极限实例得到 HasLimit。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L143)

### L147 ThetaFamily.fibrePower

fibrePower 是在底概形的切片范畴中，以 $\kappa$ 为下标取阿贝尔概形 $X.A$ 的重复有限积。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L147)

### L151 ThetaFamily.proj

先取切片范畴中该积的第 $i$ 个投影，再取其底层概形态射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L151)

### L155 ThetaObject.pointOf

以群换基的点等价把 $Q_i$ 变为在同一底点上的阿贝尔族各分量。用切片范畴的积泛性质配成唯一的积点，取其底层态射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=156#L155)

### L163 ThetaFamily.IsPointOf

IsPointOf 的见证是相应框架和反射上的周期映射及 TorusModel。该模型把非零 $\mathfrak m$ 挠类和各 $P_i$ 分别送为阿贝尔概形的截面，要求用 L155 配出的点正好是 $t$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=165#L163)

### L167 ThetaObject.pointOf_hom

L155 构造的是切片范畴中的态射，故它与积的结构映射复合等于给定的底点 $y$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=168#L167)

### L170 ThetaObject.pointOf_proj

由积泛性质，从配对态射投到第 $i$ 分量得到所输入的箭头。取底层态射，按群换基点等价展开即为先取 $Q_i$ 再到族。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=171#L170)

### L175 UniversalFamily.datumPoint

exists_ball_family 将 $a$ 的周期数据放进某个球上的解析族，并在参数零处恢复原数据。用通用族给出的该处模型构造 L155 的挠点及 $P_i$ 组合点。存在性允许选定其中一个作为 datumPoint。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=176#L175)

### L178 fibrePower_ext_iff

相同的点显然有相同的结构映射复合及分量。反过来，先用共同底点把它们视为同一切片范畴中的箭头，再用积投影的联合外延性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=179#L178)

### L188 ThetaFamily.IsPointOf.of_generic

泛点属于给定模型的条件与 L167 给出其对象是原弧对象在泛点的拉回。exists_model_over_arc 因而将模型延到整个弧，并使各挠点和一致化点在泛点相符。由 L167、L170，比对的两个积点在泛点相等。泛点映射概形论支配，目标在基上分离，应用 ext_of_isDominant_of_isSeparated 得它们在弧上相等，从而得到所需见证。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=191#L188)

### L196 ThetaFamily.IsPointOf.eq_iff

先设 $s=u$。由 L178，模型的底对象及记录的全部点相同。对底对象的恒等同态用 exists_matrix_of_hom 得 $z\in\mathrm{GL}_n(E)$，它共轭反射、保持 Riemann 形式，并将两个一致化比较为沿 $z$ 的作用。记 $k=b.x^{-1}za.x$。torsionPoint_comp 说明在扭类上比较是乘 $k$。全级单射性使 $k$ 和 $k^{-1}$ 保持整向量，逐个试标准基得两者逐项整。由极化形式的等式和非退化迹配对，两个极化矩阵经 $z$ 共轭相符。结合它们的框架等式，得 $k$ 的标量框架条件可取有理比例 $1$，故 $k\in GU$。
 
全级标记使 $k$ 固定被 $\mathfrak N$ 杀掉的扭类。纤维幂以每个非零 $\mathfrak m$ 扭类为一个坐标指标，因此积点相等使 $k$ 固定每一个这样的类，零类也自动固定。对任一级参数 $d$，在 $d^{-1}e_j$ 的扭类上使用固定性，得到 $(k-I)e_j$ 逐项属于 $d\widehat O_E$，故 $k\in K(\mathfrak N)\cap K(\mathfrak m)$。最后，各 $P_i$ 的像相等，沿 $z$ 比较一致化后，等价于差 $zP_i-P'_i$ 在目标框架格中。合并得到 IsLevelIso。
 
反过来，给定 $z$ 满足上述级、反射及格条件。级条件给出整性以及逆矩阵的比例 $1$ 框架。用 exists_isogeny 得整数环线性的同源，它保持 Picard 类、比较两一致化，并在扭类上作用为 $k$。若 $k-I$ 逐项被 $d$ 整除，$k$ 固定所有 $d$ 扭类，因为 $(k-I)v$ 是某个整矩阵作用于整向量 $dv$。对 $d=\mathfrak N$ 得级点相容，再由 eq_of_hom 的刚性结论得底对象相等且同源与族映射相容。对 $d=\mathfrak m$ 得积中的扭点分量一致，格条件使所有 $P_i$ 分量一致。由 L178 得 $s=u$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=232#L196)

### L238 UniversalFamily.GraphClosure

对每个 $a$，第 $j$ 个积坐标取 $a$ 施行 $g_j$ 后、以 $\mathfrak m_j$ 标记的 datumPoint。GraphClosure 是这些复点元组在有限个相应纤维幂的积中的约化闭包。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L238)

### L242 UniversalFamily.isPointOf_datumPoint

datumPoint 是从满足 IsPointOf 的存在命题中选出的点。应用这一选择的伴随性质。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L242)

### L244 UniversalFamily.IsPt.eq_datumPoint

$u$ 与 datumPoint 均是同一 $a$ 的模型积点。$z=1$ 满足 L196 的级、反射及格条件，因此两点相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=245#L244)

### L247 UniversalFamily.datumPoint_eq_iff

切片态射相等当且仅当其底层态射相等。两边的底层点由 L242 属于各自的模型，对此应用 L196。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=248#L247)

### L250 UniversalFamily.类型类实例 L250

ThetaFamily 的数据已给出其阿贝尔概形的线性系统及射影嵌入。直接以该系统为 HasProjEmbedding 的见证。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L250)

### L252 UniversalFamily.类型类实例 L252

各因子由 L250 射影可嵌入。用恒等态射作为纤维幂到自身的闭嵌入，再用 HasProjEmbedding.pi。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L252)

### L254 UniversalFamily.类型类实例 L254

GraphClosure 的定义给出到各纤维幂的积的闭嵌入。各因子满足 L252，故用 HasProjEmbedding.pi 得其射影性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source#L254)

### L256 UniversalFamily.GraphClosure.exists_level_point_eq

对 $\gamma$ 的有限像用 L25 选主级 $m$。若 $z$ 在此级给出 $a,b$ 的同构，则施行各 $g_j$ 后的级矩阵是原级矩阵被 $g_j$ 共轭，因而在 $K(\mathfrak N)\cap K(\mathfrak m_j)$ 中。反射条件保留。原标记点差在 $b.x$ 的框架格中，而 $g_j^{-1}$ 整，由 realVecAction_mem_frameLattice 该差仍在 $b.x g_j$ 的框架格中。故 L247 给出每个积坐标相等。约化闭包嵌入积，逐坐标外延性推出其点相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=261#L256)

### L266 UniversalFamily.fibrePower_spec

被 $1$ 杀掉的非零挠类组成空类型，只剩 $\nu$ 个阿贝尔族因子。归纳构造有限积，零个因子的结构态射为恒等。每加入一个因子，都沿原积基变换该阿贝尔概形的光滑态射。相对维数相加，积在通用底上光滑，相对维数为 $\nu\,\mathrm{abelianDim}$。再复合通用底到 $R$ 的光滑态射，所得相对维数为 $|D.\mathrm{Index}|-1+\nu\,\mathrm{abelianDim}$。
 
通用底的模型复点稠密。对任一这样的底点及其纤维上的复点，逐坐标用模型一致化的满射性选择原像。把这些原像用作 $P_i$，L178 和 L244 说明所得 datumPoint 是选定的纤维点。由光滑映射上的逐纤维稠密性引理，所有 datumPoint 在总空间稠密。
 
最后在第 $i$ 个因子施行乘 $\alpha_i$，由积泛性质得到 $R$ 上的自态射。对 datumPoint 的任一模型，这一操作由一致化的等变性对应于在解析数据中把 $P_i$ 乘 $\alpha_i$。用 L178 比各投影，再用 L244，得到要求的点作用公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean&view=source&end=281#L266)
