# theta 模空间的解析浸入、图闭包和普遍族

### L27 AnalyticFamily.holomorphic_immersive

令 $\psi(b',z)$ 为均匀化到全族的点。令 $z=0$ 并投影到族底空间，由题设的全纯性得 $b'\mapsto x(b')$ 在 $b$ 全纯。设方向 $v$ 上其一阶变化为零。写 $d(w)=D_v[Q_{b'}(Q_b^{-1}w)]_{b'=b}$。由 AnalyticFamily.eq_zero_of_linear，只须证 $d(iw)=i d(w)$。
 
任取零处附近图上的正则函数 $r$，令 $F(b',z)=r(\psi(b',z))$。先对周期格中的 $w$ 考察路径 $b'\mapsto\psi(b',Q_{b'}(Q_b^{-1}w)/n)$，其中 $n>0$。它在乘 $n$ 后是零截面，因为同一标架的周期随 $Q_{b'}$ 移动。乘 $n$ 后在 $v$ 方向的一阶变化于是为零。由 isFirstOrderConst_of_nsmul，原路径也有零一阶变化。对充分大的 $n$，$(b,w/n)$ 落在 $r$ 的图上。链式法则给出 $DF(b,w/n)(v,d(w)/n)=0$，而零截面处 $DF(b,0)(v,0)=0$。作差并乘 $n$ 后取极限，得到
$$
DF(b,0)(0,d(w))=-D_{(0,w)}(DF)(b,0)(v,0).
$$
全纯性保证导数与差商极限存在。两侧对 $w$ 实线性，而周期格张成整个实空间，故等式对任意 $w$ 成立。右边在 $w$ 上复线性，比较 $iw$ 与 $w$ 即得 $DF(b,0)(0,d(iw)-i d(w))=0$。对所有正则图坐标均成立，所以该纤维方向的一阶变化为零。由 Uniformisation.immersive_of_isPullback，$d(iw)-i d(w)=0$。于是 $v=0$，得到全纯浸入。 [从倍乘后的常值恢复一阶常值](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean#l240-holomorphicatisfirstorderconst_of_nsmul) · [均匀化的浸入性](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean#l232-uniformisationimmersive_of_ispullback) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FUniversalFamily.lean&view=source&end=56#L27)

### L60 ModuliPoint.exists_finite_reps

按非零水平理想 $\mathfrak m$ 的双陪集给带符号标架取代表，并由 exists_ball_family 给代表选解析族。水平主同余子群开，finite_isSignedFrame_classes 给出类有限。对任意模点，双陪集相等可写成一个有理变换和一个允许的水平变换。用有理变换搬运标架、反射及标记向量，所得点具有选定代表的标架，故在相应解析族的球域中出现。逆向读取该变换及水平陪集条件，便得到所需 IsLevelIso。 [球模型覆盖同一标架的点](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean#l139-exists_ball_family) · [带符号标架类的有限性](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean#l20-finite_issignedframe_classes) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FUniversalFamily.lean&view=source&end=68#L60)

### L75 UniversalFamily.isHolImmersionAt_datumPoint

先由 holomorphic_immersive 得到底参数映射的全纯浸入。纤维幂的各投影联合单态，其分量由解析周期映射和族的均匀化组成；在水平扭点分量用固定的扭点提升，在标记点分量用相应纤维变量加固定向量。因此由 HasGermAt.of_jointly_mono 得整个点映射全纯。若方向的一阶变化为零，投影到底空间后，底参数方向由底浸入为零。再投影到每个标记的纤维分量，用链式法则和均匀化浸入性知该分量方向为零。有限积各分量皆零，故原方向为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FUniversalFamily.lean&view=source&end=90#L75)

### L95 UniversalFamily.GraphClosure.holomorphicAt_point

图闭包的各投影联合单态。与第 $j$ 个投影复合，是相应 Hecke 平移族的 datumPoint。上一条给出各复合全纯，故由全纯芽的联合单态判据得闭包点映射全纯。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FUniversalFamily.lean&view=source&end=98#L95)

### L103 UniversalFamily.GraphClosure.exists_arc

用 GraphClosure.exists_level_point_eq 选一个水平，使同一水平的等价模点给出相同闭包点。对该水平用 exists_finite_reps 选有限个解析族。其球域乘纤维空间仍开且连通，点映射全纯，故 exists_generic_member 为每族选一个点，特化到该族域内全体点。闭包的模点分离族稠密，且每个模点可由某族代表，因此这有限个一般点稠密。任取 $z$，用赋值弧引理取 $\alpha:\operatorname{Spec}V\to W$，闭点映到 $z$，复数泛点映为某个 $C.\mathrm{point}(b)$。闭点的剩余域因子给出 $\rho$ 及所需复合式。若 $C.\mathrm{point}(b)$ 经 $u$ 是给定 datumPoint，$\alpha\gg u$ 的泛点具有该模型。由 IsPointOf.of_generic，模型条件传到整个赋值环点。 [全纯参数族的一般点](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l29-exists_generic_member) · [通过给定点的赋值弧](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l21-exists_arc) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FUniversalFamily.lean&view=source&end=114#L103)

### L119 UniversalFamily.GraphClosure.point_surjective

任取闭包的复点 $t$，将它写成其底点 $z$ 的剩余域经某嵌入到 $\mathbb C$ 的因子。由 exists_arc 取穿过 $z$ 的赋值弧 $\alpha$ 和一般点 $b$，再用 exists_ringHom_complex_extend 将该剩余域嵌入扩展到弧的剩余域，使 $t$ 是 $\alpha$ 的相应复特化。假设 hc 与弧的模型性质，在 $c$ 分量给出赋值环上的模型。拉回它的全水平结构到复特化，应用 exists_torusModel，得到周期数据和均匀化 $m$。因为 $m.\pi$ 满射，可为各标记截面的特化选周期空间中的原像，以此装成候选模点。
 
用闭包的联合投影逐个检验候选的像。第 $i$ 个 Hecke 分量由弧的模型性质同样给出一个赋值环模型。Hecke 标架数据的正乘数可取相应正整数，exists_isogeny 给出它与原模型间的线性同源态射及 Picard 类倍乘式。将它基变换到复特化，对目标再取均匀化。由 exists_matrix_of_hom 得有理矩阵 $z$，它在两个均匀化之间实现该态射。于是该分量的标记点是所选原像经 $z$ 作用的像。水平同余条件可用全扭结构检验：对每个标准坐标上的任意扭类，比较同源态射前后所得扭截面，再用目标全结构单射，得到对应矩阵列的差经任意阿代尔倍数都为整。由 eq_zero_of_forall_mul_integral，矩阵列的差为零，得到所要求的水平矩阵关系。应用 IsPointOf.eq_iff，候选的 Hecke 分量与 $t$ 的第 $i$ 个分量相同。对各投影重复，联合单态给出候选的闭包点就是 $t$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FUniversalFamily.lean&view=source&end=148#L119)

### L158 nonempty_universalFamily

**射影闭包及其族。** $R$ 是整数环的非零元局部化，故为 Dedekind 环。假设 $R$ 的每个极大理想在整数环中的原像均为 PEL 数据的良好素理想。水平扭群有限。对每个解析参数及每个水平扭点，以非零 theta 向量定义射影点，取这些点在相应射影空间之积中的约化闭包 $C$。各超平面线丛的拉回 $c_\omega$ 给出线性系统，积给出 $C$ 的射影嵌入。取出的生成点的齐次坐标按构造正确。
 
对任何给定有限稠密子族，验证 exists_thetaFamily_of_points 的假设。取 $C$ 的任一点，利用射影态射闭性把它特化到底空间某极大理想之上的点。exists_arc 给过该点的赋值弧，其一般点来自有限子族。极大理想上的良好假设通过弧读入赋值环，用 hasGoodReduction_and_val_card_eq_one 得一般 theta 环面的良好约化和扭群阶赋值为 $1$。每个水平向量在弧上用相应图的单位坐标归一化；过渡函数公式识别其约化坐标。对任一额外 theta 向量，用赋值最大的非零坐标归一化。由 isCutOutAt_reduction，弧的几何闭点具备所需切出条件。再用乘性范数所得 exists_peak，连同扭点平移公式，选择使指定三组坐标非零的指标；弧上的单位条件给特化点的开图条件，并由开性传到其泛化。结构嵌入的限制为指定 CM 嵌入。$\bar\beta-\beta$ 与扭群阶在 $R$ 中为单位，可逐极大理想由良好条件的互素性验证。这样以 exists_thetaFamily_of_points 得到 $C$ 上配有各复点模型的 theta 族。相同构造可用于任意非空参数子族的约化闭包，特别是两个点的闭包。
 
**稠密性与全纯性。** 在每个解析域，用 exists_analytic_thetaCoord 乘上局部非零的公因子，再将解析周期提升代入各水平坐标。有限积坐标解析，所以 $C$ 的点映射全纯。取非零给定水平的有限解析代表族，在每族用 exists_generic_member 选特化到整族的参数。任意原始解析点与某代表水平等价；对二者的两点闭包使用上面的族模型，再由 IsPointOf.eq_iff 识别它们的所有水平坐标，因而在 $C$ 中相同。故这些有限一般点稠密，上一段给出 $C$ 上的族及所有 TorusModel。对总空间的均匀化，用全族嵌入与底空间嵌入的积坐标：纤维因子是经解析缩放的 theta 向量，底因子是全纯底点的局部解析齐次坐标，因此联合全纯。
 
**光滑性。** 对每个 $z\in C$，取上述一条一般点来自有限稠密族的良好赋值弧。由 holomorphic_immersive，弧的一般点处底族全纯浸入。用 exists_model_over_arc 延拓模型，得到全水平结构和剩余域纤维的刚性。对 smooth_of_immersion 的每个平方零测试变形，由 tangent_bound 得切空间维数至多 $|D.\mathrm{Index}|-1$。底环嵌入、特化族及弧的一般点公式提供其余假设。该判据产生含弧像、相对维数为 $|D.\mathrm{Index}|-1$ 的光滑开集。弧的闭点是 $z$ 的特化，故开集也含 $z$。这些开集覆盖 $C$，由光滑性的局部性，连同射影嵌入、theta 族、均匀化与稠密性，得到 UniversalFamily。 [赋值弧上的良好约化及扭群阶赋值](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FArcReduction.lean#l23-thetatorushasgoodreduction_and_val_card_eq_one) · [将模型延拓至赋值弧](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean#l295-thetaobjecttorusmodelexists_model_over_arc) · [平方零变形的切空间维数界](/proof/notes?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean#l60-tangent_bound) · [全纯浸入的光滑性判据](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSmoothnessCriterion.lean#l16-smooth_of_immersion) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FUniversalFamily.lean&view=source&end=237#L158)
