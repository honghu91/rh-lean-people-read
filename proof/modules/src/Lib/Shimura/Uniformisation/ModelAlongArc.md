# PEL 环面的一致化、同源与解析族

### L18 exists_matrix_torsionClass_eq

对第 $j$ 个坐标和每个 $x\in E$，选 $\varphi(xe_j)$ 的阿代尔代表。要找该列 $a_j$，使 $xa_j$ 给出所有这些类。在 $x=1$ 的代表加整阿代尔格的紧集内，每个条件闭，因为扭类映射局部常值。有限多个条件可用一个非零整分母 $m$ 清除：取 $a_j$ 为 $m$ 乘 $\varphi(m^{-1}e_j)$ 的代表，$\mathcal O_E$ 线性保证所有指定等式。紧性给同时满足全部条件的列。以这些列组装矩阵，再将一般 $y$ 写成坐标向量之和，得到结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=29#L18)

### L37 ThetaObject.TorusModel

要求基环同态在复泛点诱导指定的 $\Phi_{v_0}$，并给出向量空间上的一致化及与给定 Riemann 形式相容的 theta 坐标和乘子。一致化与整数环作用交换，将指定的扭点提升送到级结构点，且核等于周期映射的周期格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=45#L37)

### L50 PeriodMap.exists_uniformisation_of_dense

先用射影嵌入与光滑性取一个已知一致化 $u$，并对线丛用 Appell–Humbert 得实际格上的正形式 $B'$ 和 theta 坐标。给定点映射 $e$ 由题设 theta 坐标在零处全纯，故经一致化的泛性质唯一写成 $u\circ F$，其中 $F$ 复线性。把实际 theta 坐标沿 $F$ 拉回到 $Y$ 的格；同一射影线丛的坐标给 Riemann 形式等式 $F^*E'=E_Y$，故 $F$ 单射。 [同一线丛的 Riemann 形式比较](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean#l134-hasthetacoordsriemannform_eq_of_isframe)

为证明它满射，取任意使 $E'(F\Lambda_Y,b)$ 的相位平凡的 $b$。沿 $b$ 平移实际线丛，再把其坐标拉回到 $Y$ 的格。平凡相位使这些坐标在同一 theta 空间；对拉格朗日的平移公式及 theta 空间张成引理，将它们写成给定的标准坐标的线性组合。坐标比在相应开集正则，分离点族使这些比可拼成线丛商的截面。由 exists_theta_of_isSection 还原为实际格上的 theta 函数 $G$。两套射影坐标都逐点无共同零点，故 $G(Fz)$ 处处非零。商的 Riemann 形式为零，应用 apply_smul_of_nonpos 及 $G(0)\ne0$，得到其在实际周期格上的乘子平凡，即 $E'(\Lambda_u,b)$ 的相位也平凡。若 $b$ 真正正交于 $F$ 的像，这个论证也适用于 $b$ 的所有实数倍；于是 $b$ 正交于生成底层实空间的实际周期格。$E'$ 非退化，故 $b=0$。因此 $F$ 的像为全空间。 [theta 空间的张成判据](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l204-isappellhumbertthetaspace_le_of_thetashift_mem) · [从线丛商的截面得到 theta 函数](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean#l120-hasthetacoordsexists_theta_of_issection)

由 $F$ 可逆和 $u$ 满射得 $e$ 满射。已知 $\Lambda_Y\subseteq\ker e$；若 $Fz\in\Lambda_u$，对 $Y$ 的每个对偶格元素经 $F$ 应用上面的相位推论，得 $z$ 对该对偶格的相位平凡。双对偶格判据给 $z\in\Lambda_Y$。用线性同构 $F$ 把 $u$ 的浸入性和泛性质传给 $e$，得到核格恰为 $\Lambda_Y$ 的所需一致化。最后 $F$ 保复维数，Y.isPeriodMap.finrank_eq_abelianDim 给维数公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=90#L50)

### L98 ThetaObject.TorusModel.π

先用周期映射 $Y.Q$，再用模型的一致化指数映射，得到基环上的群概形截面。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source#L98)

### L102 ThetaObject.TorusModel.exists_unit_on_roots_of_unity

每个有限加法特征值是单位根，对 $O$ 整，故因赋值环整闭而来自 $O$ 中的元素。取两份整有限阿代尔的紧积，要求第一因子描述 $\varphi$ 在特征值上的作用，第二因子在特征值上撤销第一因子；这些是闭条件。有限多个参数可用一个共同分母 $N$ 清除，涉及的值都是第 $N$ 次单位根的幂。$O$ 中本原根的像在 $\varphi$ 下仍本原，因为分圆多项式保根，故可选互逆的指数 $k,l$ 给有限多个条件。紧性给同时适用的 $(a,c)$。由全部有限 Fourier 特征分离阿代尔，$ac=1$，故 $a$ 给所需单位 $\varepsilon$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=119#L102)

### L123 ThetaObject.TorusModel.fullStructure

对扭类取有理代表，用周期映射送入 $V$ 再一致化。两个同类代表的差在周期格中，所以所得截面与代表无关；同一判据和一致化、周期映射的线性性给可加性和整数环相容。级结构部分用模型的 level_eq。对任一基嵌入，先用周期标架的 Fourier 因子，再乘 L102 给出的单位来传输单位根。由 lift_commutator_iff_weil_pairing，配对公式化为一致化的 Riemann 形式；以 fourierChar_polarisationForm 写为有限 Fourier 特征，并用 $s,t$ 与选定有理提升之间的整格差及 $T$ 条件消去多出的相位。这样得到 FullStructure 余下的配对条件。 [平移提升的交换子与 Weil 配对](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FComplexComparison.lean#l55-lift_commutator_iff_weil_pairing) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=135#L123)

### L140 ThetaObject.TorusModel.torsionPoint_frameTorsionClass

ratLift 所选代表与 $z$ 给同一个 frameTorsionClass，故两者的周期点相差格元素。它们在一致化下有相同像，这就是展开 fullStructure 后的等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=142#L140)

### L146 ThetaObject.TorusModel.exists_isTranslationLift_of_dualLattice

模型格是周期格，其对偶由 dualLattice_periodLattice 描述为从 $D.T$ 提升的点。card_nsmul_mem_periodLattice 给 $|D.T|$ 倍落在格。对相应级点应用 theta_law，得保持坐标张成子模的线丛平移提升；用 L140 与 level_eq 识别此级点为 $b$ 的一致化像。 [周期格的对偶格](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean#l165-periodmapduallattice_periodlattice) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=151#L146)

### L155 ThetaObject.TorusModel.multiplier_eq_canonicalMultiplier

模型的整数环等变性使标量 $c$ 的拉回线丛有沿 $Y.\operatorname{intAction}(c)$ 拉回的 theta 坐标。Picard 配对的类关系把原线丛的平方与沿 $\beta$ 拉回的线丛的张量积，等同于沿 $\beta+1$ 拉回的线丛。由 riemannForm_eq_of_isFrame 比较乘子，得格上的等式 $\chi(l)^2\chi(\beta l)=\chi((\beta+1)l)$。用 Appell–Humbert 半特征公式展开右端，消去非零因子 $\chi(l)\chi(\beta l)$，得 $\chi(l)=\exp(\pi i E(\beta l,l))$。 [同一线丛的乘子比较](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean#l134-hasthetacoordsriemannform_eq_of_isframe) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=164#L155)

### L176 ThetaObject.TorusModel.torsionPoint_comp

有理向量的标架坐标在有限阿代尔中稠密。两侧只依赖各自的扭类，而扭类映射局部常值，故只需在这些有理坐标上证明。L140 把两侧写为有理周期向量的一致化；给定的交换式和标架坐标公式将像认作 $g'^{-1}zg$ 乘原坐标。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=183#L176)

### L188 ThetaObject.TorusModel.exists_matrix_of_hom

以目标一致化的泛性质将 $\psi\circ\pi$ 在复空间上提升为复线性映射 $F$。拉回线丛的类是原类的 $\mu$ 倍，故用 theta 坐标比较得 $F^*E'=\mu E$。任一有理向量在有限阿代尔扭模中被某正整数杀死；其像在目标一致化下也被该数杀死，故 $F$ 的对应向量的这个倍数落在目标格。nsmul_mem_latticeOver 遂将像写成目标的有理周期向量。$F$ 与整数环作用交换，可在一致化像上用等变性及线性提升唯一性检验。因此 $F$ 在有理周期向量上给整数环线性映射，延标到 $E$ 得矩阵 $z$，再由有理向量稠密把等式延到实空间。$\mu\ne0$ 与 $F^*E'=\mu E$ 的非退化性给 $z$ 单射，有限维下可逆。比较复结构得到 $z\ell z^{-1}=\ell'$，按周期映射的形式等式改写 $F^*E'$, 得所列极化关系。 [格的有理饱和判据](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean#l126-periodmapnsmul_mem_latticeover) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=210#L188)

### L217 ThetaObject.TorusModel.exists_isogeny

由反射共轭条件，沿周期映射传输 $z$ 得复线性同构 $F$。$k=g'^{-1}zg$ 整说明 $F$ 把源格送入目标格。标架的 IsScalarFrame 条件给 $F^*E'=\mu E$，L155 的规范乘子公式及标量作用交换给相应的乘子关系。沿 $F$ 拉回目标 theta 坐标，借这些关系得源线丛的 $\mu$ 次坐标数据。源对偶格上保持坐标子模的平移提升由 L146 提供，所以 exists_hom_of_hasThetaCoords 构造概形态射 $\psi$，实现给定一致化映射及 Picard 类等式。两个基映射在复泛点同为 $\Phi_{v_0}$，由分式域嵌入单射性相等。$F$ 可逆给泛点满射，拉回射影线丛的正幂给局部拟有限，真阿贝尔概形的 finite_flat_of_quasiFinite 遂给同源。整数环作用的相容性可在一致化的分离点族上核对，扭点公式由 L176。 [由 theta 坐标构造概形同态](/proof/notes?file=src%2FLib%2FShimura%2FExtension%2FArcExtension.lean#l71-exists_hom_of_hasthetacoords) · [从拟有限得到同源](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean#l49-finite_flat_of_quasifinite) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=243#L217)

### L250 AnalyticFamily

数据是在连通开域 $U$ 上、共用标架的 theta 环面族。每个固定向量的周期值关于参数解析；如果沿某切向量的周期变化与复结构交换，则该切向量为零。另要求极化矩阵和按周期坐标表示的形式恒定，每个纤维形式的实部正定。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=260#L250)

### L267 AnalyticFamily.exists_analytic_thetaCoord

用 $Q_b=Q(b)Q(b_0)^{-1}$ 在各纤维间输送参考格。拉格朗日的 Poincaré 级数可给归一化次数的 theta 截面；由 theta 空间张成结果，适当选中心后，它等于标准截面乘一个仅依赖 $b$ 的标量 $c(b)$。Poincaré 级数解析引理适用，因为参数在开域内、周期随参数解析、形式恒定且实部正定。沿 $Q_b$ 重标格并代入级数各项，得到 $c(b)$ 乘参考坐标在 $(b_0,z)$ 的联合解析性。选在 $b_0$ 令级数非零的评价点，局部连续性使其在附近仍非零，故 $c(b)$ 在附近可逆。其余坐标由参考坐标作有解析参数的归一化平移并乘指数，因而同样联合解析。 [Lagrangian 子格上的 Poincaré 级数](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l128-isappellhumbertpoincareseries_spec) · [Poincaré 级数的联合解析性](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l105-isappellhumbertsummable_and_analyticat_tsum) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=288#L267)

### L295 ThetaObject.TorusModel.exists_model_over_arc

由真性，赋值环上的截面与复泛点的截面经泛点限制双射。结合给定拉回的群基变换，把原一致化按这个线性同构运回 $O$ 上，保持核格和满射性，且由拉回识别在泛点的值。浸入性可在复泛点比较；对需要提升的同态先限制到泛点，用原一致化的全纯提升泛性质，再用截面比较得到新泛性质。线丛拉回等式允许使用原 theta 坐标和乘子；基映射、整数环等变性及级点也通过同一拉回等式传递。于是得到所需延拓模型和逐截面公式。 [截面与泛点截面之间的双射](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean#l40-bijective_restrict_genericpt) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean&view=source&end=311#L295)
