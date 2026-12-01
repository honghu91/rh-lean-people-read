# 从稠密的 theta 点构造族

### L20 LineBundle.IsHomogCoords.pi

在每个因子上用 $h_l$ 给出的齐次坐标。积线丛的指标是选取每个因子一个指标的函数 $\mu$，对应的开集为各坐标开集的交，过渡函数为各因子过渡函数的积。因此在所选图上，坐标 $\prod_l\theta(\mu(l),w_l)$ 满足相应的单位条件和过渡比值等式。这正是 IsHomogCoords 对积线丛的要求，也适用于空积。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFamilyFromPoints.lean&view=source&end=22#L20)

### L29 exists_isAbelianScheme

设 $s$ 为所有 $e_i(z)$ 构成的分离族。用 IsSeparatingFamily.prod、底空间有限稠密子族 $h_\eta$、纤维中的分离性和相应纤维积的平坦性，得到 $A\times_S A$ 和 $A\times_S A\times_S A$ 上由同纤维复点对和复点三元组给出的分离族。在这些点上，$m,o,f(-1)$ 分别限制为加法、零元和取负。用 hm、ho、q 代入，左右单位律、交换律、结合律和两条逆元律成为 $V$ 中的恒等式，再由分离性推出态射相等。以 $x\mapsto f(d)\circ x$ 为 $d$ 在任意测试对象的点上的作用。其对 $x$ 的可加性由普遍点上的加法恒等式推出，对 $d$ 的可加性、乘法复合律和单位律则先在 $e_i(z)$ 上由各环同态 $F_i$ 验证，再由分离性推出。预合成与标量作用相容来自复合的结合律。

任取 $y\in A$。取 red 给出的代数闭域几何特化点 $t$。因为 $A\to S$ 是闭映射，$y$ 有一个位于 $t$ 的像之上的特化 $x$。几何纤维非空且约化，在完美域上有非空光滑开集。用 AddObj.of_chart 将这个开集按群律平移，得整个几何纤维光滑。取包含 $t$ 的像和 $x$ 的相容仿射邻域。几何纤维光滑沿剩余域扩张的忠实平坦拟紧态射下降，所以 $x$ 的剩余域纤维光滑。仿射环映射平坦且有限呈示，应用纤维形式光滑判据可知 $x$ 位于光滑轨迹。光滑轨迹是开集，故也包含 $x$ 的泛化 $y$。

适当性已知。对任意非零自然数 $m$，由分离族底点覆盖的满射性判据，只需使每个 $e_i(z)$ 经过乘 $m$ 态射分解，而 $e_i(m^{-1}z)$ 提供原像，由 q 及自然数标量与重复加法的一致性可验。于是得到 IsAbelianScheme。hm 和 ho 使每个 $e_i$ 成为加法同态，q 给出所要求的标量作用公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFamilyFromPoints.lean&view=source&end=70#L29)

### L78 exists_thetaFamily_of_points

**闭包与态射。** 对非零向量 $\theta_i(z)$ 应用平坦闭包引理。次数假设来自 PEL 数据。复数的平凡赋值给出整坐标，在各指定点用良好约化及 hx 得到切出条件，其他几何特化由 cl 处理。闭包引理给出平坦适当的射影嵌入 $A/S$、线丛 $N$、带给定坐标的复点 $e_i(z)$、纤维约化条件和分离族 $s_1$。用 $S$ 的分离族和射影坐标延拓引理，从 $c(\omega)$ 构造截面 $\sigma(\omega)$，使 $\sigma(\omega)(\eta_i)=e_i(\operatorname{torsionLift}_i\omega)$，且拉回线丛等于 $c(\omega)$。乘积引理再给出 $A\times_S A$ 的分离族 $s_2$。 [平坦闭包](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FFlatClosure.lean#l94-exists_flat_closure) · [分离点族的乘积](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FFlatClosure.lean#l42-isseparatingfamilyprod)

**延拓加法和整数环作用。** 对满足范数和条件的 $(a,c)$，取 $P_1=\operatorname{paddingTuple}(a,c)$ 和 $P_0=\operatorname{paddingTuple}(1,0)$。两者满足 IsRiemannTuple，分别取两种次序的 doubledCoeffs。$P_0,P_1$ 一侧给出沿第一、第二投影或零截面拉回的坐标积，另一侧给出相应线性组合点的坐标积。在任意基点和任意坐标，令 $y$ 为相应的加权指标差，用 cv 选 $o$ 使所需的 $o$ 和 $y-o$ 坐标可作分母。用两截面在图上的乘积、$|D.T|$ 的逆和 Riemann 关系中的相对指数平方根得到正则系数。代入 hx 和 Riemann 关系，两套坐标积的每一项均能在该图上写成正则系数乘另一套坐标的有限和。在两个方向都用这个关系，延拓另一套坐标为同一 Picard 类的线性系。再借乘积射影嵌入和分离族 $s_2$ 得到态射 $g$。各分量在复点上满足所需线性公式，两套线丛类相等。取 $c=-1$ 和第一个填充元组，得到差、和及 $a_l$ 的作用。可延拓的整数环元素包含 $1$，在取差下封闭，又包含全部 $a_l$，因此包含这些元素的整数张成，也就是整个 $\mathcal O_E$。将这些态射、和映射及 $\sigma(0)$ 代入阿贝尔概形构造。 [Riemann 关系](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean#l78-thetatorusriemann_relation) · [由两套坐标延拓线性系](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FFlatClosure.lean#l66-exists_islinearsystem) · [阿贝尔概形构造](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FFamilyFromPoints.lean#l29-exists_isabelianscheme)

**线丛类和周期。** 对任意周期 $l$，在 $l$ 处的 theta 向量是在零处的 theta 向量乘以同一个非零乘子。齐次坐标的唯一性给出 $e_i(l)=e_i(0)$。对测试点 $y,z$，用分离性把 $g$ 的分量识别为 $c_1y+c_2z$，再沿 $(y,z)$ 拉回前面的 Picard 类等式。对两个填充元组及 $c$ 的 $1,-1,\beta,-\bar\beta$ 取值，比较在零截面与在相应线性组合处得到的四对等式。展开 Pic.pairing 并代入 $\bar\beta=1-\beta$，得到平行四边形律、$\langle\beta y,z\rangle=\langle y,\bar\beta z\rangle$ 和 $N_y=\langle\beta y,y\rangle+N_0$。沿 $\eta_i$ 基变换，用 IsGroupBaseChange.pointEquiv 将 $e_i$ 提升为纤维中的线性点映射。平行四边形律、齐次坐标、分离性及周期消失式满足稠密点均匀化引理，于是该点映射的核恰为指定周期格，维数为 $\operatorname{abelianDim}(E,D.\mathrm{Index})$。在分离族上确定纤维维数后得到全族的相对维数。截面 $\sigma$ 的可加性和标量相容性也在稠密点上检验。扭点两个提升的差是周期，已知其像为零。 [由稠密点得到均匀化](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean#l50-periodmapexists_uniformisation_of_dense) · [由纤维确定相对维数](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FSpecialisation.lean#l49-addobjsmoothofrelativedimension_of_fibres)

**族的其余条件。** 对任意局部仿射测试点 $t$ 及群的基变换，用 thetaShift_thetaCoord 和 cv，以两组坐标过渡比的乘积在适当开集上构造正则函数 $r_{l,m}$，在 $\eta_i$ 上等于对应双特征。由 $S$ 的分离性质延拓单位、乘法和双线性恒等式。利用同一平移公式在 $A$ 的分离点上检验坐标比恒等式，构造层截面提升，其中指标由 $l$ 改为 $u l-s$。对 Lagrange 子群的平移不变性用 thetaCoord_eq_of_mem_lagrangian 在分离族上检验。群阶在局部环中为单位由 hT 给出。对不在 Lagrange 子群的 $s$，所用平方特征在该子群上非平凡，特征和为零，再由正则函数相等判据延拓。这样得到 theta 结构。

对任意整数 $b$，先在局部测试点取切空间图。用 stalk_eq_zero_of_dense 将签名条件化为稠密复纤维上的切空间关系。在每个这样的纤维，均匀化识别切空间和给定 PEL 复空间；用其指定分解中的第一向量及第一分量投影验证签名，ho 识别标量，hβ 使 $\bar\beta-\beta$ 仍为单位。最后，两底点若在 $\operatorname{Spec}\mathcal O_E$ 的像相同且各截面的拉回线丛相同，由 hd 使它们在 $\operatorname{Spec}R$ 的像相同，再由 $\pi$ 的积坐标射影嵌入判定为同一点。上述数据构成 ThetaFamily。原均匀化和 $\sigma$ 的复点公式给出每个 TorusModel，其 theta 坐标按构造正是给定的 $\theta_i$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFamilyFromPoints.lean&view=source&end=201#L78)
