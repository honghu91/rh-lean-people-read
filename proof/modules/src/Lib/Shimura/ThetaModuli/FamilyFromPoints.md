# 从稠密的 theta 点构造族

### L20 LineBundle.IsHomogCoords.pi

在每个因子上用 $h_l$ 给出的齐次坐标。积线丛的指标是选取每个因子一个指标的函数 $\mu$，对应的开集为各坐标开集的交，过渡函数为各因子过渡函数的积。因此在所选图上，坐标 $\prod_l\theta(\mu(l),w_l)$ 满足相应的单位条件和过渡比值等式。这正是 IsHomogCoords 对积线丛的要求，也适用于空积。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFamilyFromPoints.lean&view=source&end=22#L20)

### L29 exists_isAbelianScheme

设 $s$ 为所有 $e_i(z)$ 构成的分离族。用 IsSeparatingFamily.prod、底空间有限稠密子族 $h_\eta$、纤维中的分离性和相应纤维积的平坦性，得到 $A\times_S A$ 和 $A\times_S A\times_S A$ 上由同纤维复点对和复点三元组给出的分离族。在这些点上，$m,o,f(-1)$ 分别限制为加法、零元和负号。用 hm、ho、q 代入，左右单位律、交换律、结合律和两条逆元律成为 $V$ 中的恒等式，再由分离性推出态射相等。以 $x\mapsto x\circ f(d)$ 为 $d$ 在任意测试对象的点上的作用。其对 $x$ 的可加性由普遍点上的加法恒等式推出，对 $d$ 的可加性、乘法复合律和单位律则先在 $e_i(z)$ 上由各环同态 $F_i$ 验证，再由分离性推出。预合成与标量作用相容来自复合的结合律。

任取 $y\in A$。取 red 给出的代数闭域几何特化点 $t$。因为 $A\to S$ 是闭映射，$y$ 有一个位于 $t$ 的像之上的特化 $x$。几何纤维非空且约化，在完美域上有非空光滑开集。用 AddObj.of_chart 将这个开集按群律平移，得整个几何纤维光滑。取包含 $t$ 的像和 $x$ 的相容仿射邻域。几何纤维光滑沿剩余域扩张的忠实平坦拟紧态射下降，所以 $x$ 的剩余域纤维光滑。仿射环映射平坦且有限呈示，应用纤维形式光滑判据可知 $x$ 位于光滑轨迹。光滑轨迹是开集，故也包含 $x$ 的泛化 $y$。

适当性已知。对任意非零自然数 $m$，由分离族底点覆盖的满射性判据，只需使每个 $e_i(z)$ 经过乘 $m$ 态射分解，而 $e_i(m^{-1}z)$ 提供原像，由 q 及自然数标量与重复加法的一致性可验。于是得到 IsAbelianScheme。hm 和 ho 使每个 $e_i$ 成为加法同态，q 给出所要求的标量作用公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFamilyFromPoints.lean&view=source&end=70#L29)

### L78 exists_thetaFamily_of_points

**闭包与态射。** 用 exists_flat_closure 作用于非零向量 $\theta_i(z)$。次数假设来自 PEL 数据。复数的平凡赋值给出整坐标，isCutOutAt_reduction 将各处良好约化及 hx 化为切出条件，其他几何特化点由 cl 处理。得到平坦适当的射影嵌入 $A/S$、线丛 $N$、复点 $e_i(z)$ 及其坐标，并得到纤维约化假设和所需分离族 $s_1$。用 $S$ 的分离族和投影坐标延拓引理，从 $c(\omega)$ 构造截面 $\sigma(\omega)$，满足 $\sigma(\omega)(\eta_i)=e_i(\operatorname{torsionLift}_i\omega)$ 且拉回线丛等于 $c(\omega)$。再由乘积引理得到 $A\times_S A$ 的分离族 $s_2$。

**延拓加法和整作用。** 对满足范数和等于 $r$ 的 $(a,c)$，取 $P_1=\operatorname{paddingTuple}(a,c)$ 与 $P_0=\operatorname{paddingTuple}(1,0)$。两者满足 IsRiemannTuple，取各自经过 doubledCoeffs 的系数。$P_0,P_1$ 一侧给出由第一、第二投影或零截面拉回的坐标积，另一侧的目标为相同方式组合的线性点。在任意基点和任意坐标，令 $y$ 为相应的加权指标差，用 cv 选择 $o$，使所需的 $o$ 和 $y-o$ 坐标可作分母。用这两个截面在图上的积、$|D.T|$ 的逆及 Riemann 关系中的相对指数平方根得正则系数。代入 hx 和 riemann_relation 后，两套坐标积的每一项都在该图上等于正则系数乘另一套坐标的有限和，两种布尔方向都成立。由 exists_isLinearSystem 延拓另一套坐标，保留原 Picard 类，再以乘积射影嵌入和 $s_2$ 延拓成态射 $g$。可读取每个分量在复点上的指定线性公式及两套线丛类的等式。代入 $c=-1$ 和第一个填充元组，得到差、和及 $a_l$ 的作用。可延拓的整数环元素包含 $1$，由差封闭，并包含所有这些 $a_l$，故其包含 $a_l$ 的整数张成，即整个 $\mathcal O_E$。用这些态射、和映射及 $\sigma(0)$ 应用 exists_isAbelianScheme。

**线丛类和周期。** 对任何周期 $l$，theta 函数在 $l$ 处的向量是其在零处的向量乘同一个非零乘子，所以从齐次坐标的唯一性得到 $e_i(l)=e_i(0)$。对任意测试点 $y,z$，用分离性把 $g$ 的分量识别为对应的 $c_1y+c_2z$；将前述 Picard 类等式拉回到 $(y,z)$。依次取两个填充元组及 $c$ 的 $1,-1,\beta,-\bar\beta$ 变体，对照源码中四个等式差，展开 Pic.pairing 和 $\bar\beta=1-\beta$，得到平行四边形律、$\langle\beta y,z\rangle=\langle y,\bar\beta z\rangle$ 和 $N_y=\langle\beta y,y\rangle+N_0$。沿 $\eta_i$ 基变换，IsGroupBaseChange.pointEquiv 将 $e_i$ 提升为纤维中的线性点映射。由平行四边形律、齐次坐标、分离性及刚证的周期消失式，应用 exists_uniformisation_of_dense，得到原点映射的均匀化，核恰为指定周期格，维数为 $\operatorname{abelianDim}(E,D.\mathrm{Index})$。由 smoothOfRelativeDimension_of_fibres 得到全族的相对维数。截面 $\sigma$ 的可加性和标量相容性可在稠密点上检验，因为扭点的两个提升之差为周期，已知其像为零。

**族的其余条件。** 对任意局部仿射测试点 $t$ 及群的基变换，用 thetaShift_thetaCoord 和 cv，以两组坐标过渡比的乘积在适当开集上构造正则函数 $r_{l,m}$，在 $\eta_i$ 上等于对应双特征。由 $S$ 的分离性质延拓单位、乘法和双线性恒等式。利用同一平移公式在 $A$ 的分离点上检验坐标比恒等式，构造层截面提升，其中指标由 $l$ 改为 $u l-s$。对 Lagrange 子群的平移不变性用 thetaCoord_eq_of_mem_lagrangian 在分离族上检验。群阶在局部环中为单位由 hT 给出。对不在 Lagrange 子群的 $s$，所用平方特征在该子群上非平凡，特征和为零，再由正则函数相等判据延拓。这样得到 theta 结构。

对任意整数 $b$，先在局部测试点取切空间图。用 stalk_eq_zero_of_dense 将签名条件化为稠密复纤维上的切空间关系。在每个这样的纤维，均匀化识别切空间和给定 PEL 复空间；用其指定分解中的第一向量及第一分量投影验证签名，ho 识别标量，hβ 使 $\bar\beta-\beta$ 仍为单位。最后，两底点若在 $\operatorname{Spec}\mathcal O_E$ 的像相同且各截面的拉回线丛相同，由 hd 使它们在 $\operatorname{Spec}R$ 的像相同，再由 $\pi$ 的积坐标射影嵌入判定为同一点。上述数据构成 ThetaFamily。原均匀化和 $\sigma$ 的复点公式给出每个 TorusModel，其 theta 坐标按构造正是给定的 $\theta_i$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFamilyFromPoints.lean&view=source&end=201#L78)
