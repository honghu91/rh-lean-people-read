# 射影直线公式、标准 étale 图与有限投影拉回

### L46 TotalH.bijective_of_two_triangles

由 $db$ 双射，$b$ 单射且 $d$ 满射。若 $cf(x)=0$，由第一三角的正合性写 $f(x)=b(w)$。施 $d$ 得 $db(w)=0$，故 $w=0$。第二三角给 $x\in\operatorname{im} e$，而 $d$ 满射且 $ed=0$，故 $e=0$，得到 $x=0$。
 
对任意 $v\in B$，因 $ba(v)=0$ 且 $b$ 单射，有 $a(v)=0$；取 $r\in I$ 使 $c(r)=v$。取 $w$ 使 $db(w)=d(r)$，则 $r-b(w)$ 在 $\ker d=\operatorname{im} f$ 内。由 $cb=0$，它在 $c$ 下仍映到 $v$，故 $cf$ 满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=52#L46)

### L61 toda_squares

把 $\delta'\colon W'\to W'$ 与 $i\colon W'\to W$ 作推出，记推出为 $P$。交换式 $w$ 给 $D\colon P\to W$，其在两支上分别为 $i,\delta$。记 $K=\ker D$、$J=\operatorname{coim}D$，再令 $B$ 为单射 $J\to W$ 的余核。得短正合列 $S_0=(J\to W\to B)$ 与 $T_0=(K\to P\to J)$。取 $\omega$ 为二者扩张类的 Yoneda 复合，取 $y$ 为 $z$ 经 $W\to P$ 向 $K$ 的分解，因 $z$ 后接 $\delta$ 为零。
 
映射 $(\alpha_1,0)$ 沿推出给 $P\to S_1$，相容性由 $S.f$ 单射、$e_1,e_2,w$ 得到。接 $S.f$ 后等于 $P\to J\to W\xrightarrow f S_2$，故它经余像商唯一分解为 $J\to S_1$。于是 $f$ 给短正合列态射 $S_0\to S$，在余核上的分量记为 $j$。由 $e_3$，$(\alpha,\kappa\mathbin{\gg}T.f)$ 给 $P\to T_2$。后接 $T.g$ 等于先到 $J$，再沿刚构造的 $J\to S_1$ 接 $n$；这在两条推出支上由 $n_1$ 及 $T.f\mathbin{\gg}T.g=0$ 验证。因此限制到 $K$ 后经 $T_1\to T_2$ 得分解 $u\colon K\to T_1$，组成 $T_0\to T$，并由 $T.f$ 单射得到 $u\circ y=\kappa\circ z$。
 
若 $g$ 同时杀死 $i$ 和 $\delta$，便杀死 $D$，故它下降为 $B\to Q$。该下降后接 $r$ 在 $W$ 上等于沿 $B\xrightarrow j S_3\xrightarrow s R$ 的复合，由题设及余核商满射性，两者在 $B$ 上也相等。
 
最后施正合函子 $\Phi$。若 $\Phi(\operatorname{coker}i)$ 的各次 Ext 为零，则 $i$ 在总 Ext 上给拉回双射。推出的 $W'\to P$ 是单射且余核与 $i$ 的余核同构，同样给拉回双射。其后接 $D$ 是 $i$，所以 $D$ 的拉回也是双射。对 $S_0,T_0$ 的两条 Ext 正合三角应用 L46，中间两箭头的复合即沿 $D$ 拉回，所得对侧复合即沿 $\omega$ 前复合。因此后者双射。两个短正合列态射的扩张类自然性给 $j^*(\eta m)=\omega^*(u^*m)$，这里各箭头与类均已施 $\Phi$。若同一左端又等于 $\omega^*s$，就由单射性得 $u^*m=s$。沿 $\tau$ 后接 $\Phi(y)$ 拉回，并用 $u\circ y=\kappa\circ z$，得到所求等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=90#L61)

### L95 TorsionCoeff.sliceEquiv_mulClass

sliceEquiv 是先限制到点的元素范畴，再沿重言截面前复合。乘类运算与限制相容，且限制后的 $\eta$ 由 map_restrictAlong_etaClass 给出。用 mulClass_eq_comp_etaAt 计算此重言截面上的拉回，得到限制后的 $v$ 与 cupClass 的复合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=98#L95)

### L103 etaAt_swap

写 $o(q,r)=q^*x\cdot\eta_r$。exists_etaClass_supported_diagonal 给一个相容理想族，其零点上 $q=r$，并给支撑类提升 $\eta_q+\eta_r$。因此两个截面的张量映射在零点上相同。由 mulClass_congr_of_eq_on_zeros，它们对这个支撑类的乘积给相同值。用 mulClass_eq_comp_etaAt 展开，即
$o(q,q)+o(q,r)=o(r,q)+o(r,r)$。
 
令 $r$ 为基点。基点上的 $x$ 由假设拉回为零，而与基点的 $\eta$ 乘积由 comp_etaAt_basePt 为零，故 $o(q,q)=0$。对任意 $q,r$，消去两个对角项，得到交换式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=110#L103)

### L115 line_formula_of_mulClass_injective

记 $L$ 为在平坦 $S$ 上乘 $\eta$ 的映射，$r$ 为基点处的拉回。由 comp_etaAt_basePt 和 mulClass_eq_comp_etaAt，$rL=0$。$r$ 有截面，即沿 $S\otimes\mathbb Z[\mathbb P^1]\to S$ 拉回；与 sliceEquiv 对照，它是限制到点元素范畴再取 sliceEquiv 的逆。基点提升与元素投影复合是恒等，给出该截面等式。
 
取 $r(x)=0$。在射影直线的两层元素范畴中，两次重言截面给两个射影点。对限制后的 $x$ 用 L103 交换这两个点，基点拉回仍为零；用 L95、限制自然性和复合结合律将此等式经 sliceEquiv 改写，恰得题中 $s$ 的前提。于是 $x\in\operatorname{im} L$。结合 $L$ 的单射性，得到以 $L,r$ 为箭头的分裂短正合列。由 splitSurjectiveEquiv，沿截面的零次项加上 $L$ 的二次项给双射。用两指标的有限支撑族与一对系数的等价，再施 sliceEquiv。由 L95，二次项变为 cupClass 乘积，零次项为限制后的恒等类，这就是 $\Theta$ 的 Leray–Hirsch 映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=135#L115)

### L143 hasLineFormula_tiltTheory

记 $\Theta$ 为 tiltTheory。用 exists_tilt_lift_of_character 将选定的分圆根系提升为倾斜上的特征 $\chi$。对用 $(u,v)$ 表示的射影点，取单位 $\varepsilon$ 使 $(1+uv,v)$ 等于 $\varepsilon$ 乘选定的代表行。记 $F_c(u,v)$ 为行余循环扩张中由 $\varepsilon$ 及该点生成元组成的元素。add_rowUnit_eq 说明这些元素沿态射自然。令 $\rho_c$ 为先取 untilt 再映入泛纤维环的乘法映射；untilt_tiltMap 同时给它的自然性和它在基底上的取值。
 
在 L61 中，令 $i$ 为两个完美圆盘的 gluing，$\delta',\delta$ 为环面与圆盘上由 $\chi$ 扭转得到的 $1-\mathrm{twist}$。oneSub_comp_gluing 给交换式。$z$ 取 true 圆盘的原点，扭转固定原点，故 $\delta z=0$。两条短正合列取射影行余循环的扩张与 Kummer 列，$n$ 为恒等。映射 $f$ 在圆盘生成元上取 $F_c(0,0)$ 减去圆盘点的 $F_c$，两个图表的行分别为 $(\rho_c(T),1)$ 与 $(1,\rho_c(T))$。映射 $\alpha$ 在环面支把 $t$ 送到 Kummer 中项的特征 $r\mapsto\rho_c(t(T^r))$，点支取零；$\alpha_1$ 为其在 $1$ 的评价。$\kappa$ 在 true 圆盘取 Tate 生成元，在另一支取零。
 
逐生成元验证 L61 的兼容式。环面上，两个行 $(a,1)$ 与 $(1,a^{-1})$ 相差单位 $a$，故粘合后的 $F_c$ 之差是 Kummer 评价经行扩张的包含；点支在圆盘原点给零。扭转在圆盘坐标取值时乘 $\chi(\pm1)$ 的 untilt，此值为 $1$，所以 $\delta$ 后接 $f$ 为零。扭转对环面特征的改变是基底分圆特征，按 gluing 的差符号给 $i$ 后接 $\kappa$ 在 Kummer 中项的像。这样 L61 的二次类是 $\eta$，且 $\kappa z$ 是 Tate 生成元。
 
用 lerayHirsch_bijective_of_repr，只需对可表函子的自由阿贝尔化 $S$ 验证 L115。isCohomEquiv_gluing_tilt 和 subsingleton_coker_gluing 给 $S$ 张量粘合余核对 $\Theta$ 无环，故可在 L61 中施正合的 $S$ 张量函子。若 $v\cdot\eta=0$，取 $m$ 为 $v$ 张量 Tate 模后接 Tate 作用所得类；L61 取右侧见证为零，给 $m$ 沿 $\kappa z$ 的拉回为零。tateGen_comp_tateAction 将此拉回识别为 $v$，得单射。
 
若 $x$ 满足 L115 的乘积等式，用 L61 中沿 $\omega$ 复合的满射将 $j^*x$ 写为 $\omega^*w$，取候选原像 $y^*w$。沿元素范畴投影限制后再用 L61。此处无环性可按交换两个张量因子的同构与 sliceEquiv 归回粘合余核无环性。L115 的乘积等式与 L95、$\eta$ 的限制自然性将 $j^*x=\omega^*w$ 变为该次 L61 的相容前提。由 L61 的等式及 tateGen_comp_tateAction，候选原像乘 $\eta$ 的 sliceEquiv 像等于 $x$ 的像。sliceEquiv 单射，故候选原像确实成立。L115 与可表递推遂给全公式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=187#L143)

### L207 line_formula_of_basis

令 $S$ 为自由单点函子。由 L95 和 lerayHirsch_single，乘 $\eta$ 经 sliceEquiv 就是先把系数放在 $i$ 位再施基映射。由于 $h$ 单射且单支撑嵌入单射，乘 $\eta$ 单射。
 
对满足 L115 乘积等式的 $x$，用 $h$ 的满射把 sliceEquiv 的像写为 $\theta$ 基映射作用于 $w$ 的值。逐项乘 $\eta$，由 mulClass_naturality，得到的基像等于 $x$ 只放在 $i$ 位的基像，这里用题中相等式及 $\theta_i=\mathrm{cupClass}$。$S\otimes\mathbb Z[\mathbb P^1]$ 与 $\mathbb Z[\mathbb P^1]$ 同构，故 $h'$ 使该基映射单射。比较 $i$ 分量给 $x=w_i\cdot\eta$。两个条件都已满足，应用 L115。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=215#L207)

### L219 etaOneClass

在射影直线点的元素范畴，取局部常值理论的二次 cupClass。沿 oneLocConst 在第一变量拉回，把输入换为自由单点函子，再沿从 $h_c$ 到单点的映射拉回。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=220#L219)

### L222 pull_etaOneClass

展开 etaOneClass 和比较拉回后，用结合律把自由化上的零次态射与 $\eta$ 类分开。etaAt_naturality 将限制后的局部常值 cupClass 与系数 $M$ 的 cupClass 通过给定的 $T$ 交换。剩下的第一变量前复合是比较用的 $u$ 接到单点再经 oneLocConst；在自由生成元上它取常值 $1$，所以就是沿新系数范畴的 oneLocConst 拉回。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=229#L222)

### L235 TestOver.resScalars

先将测试 $k$-代数纳入所有 $k$-代数，再沿 $A\to k$ 限制标量。底环未变，仍满足测试环条件，故提升到 TestOver $A$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=236#L235)

### L240 TestOver.structurePt

代数闭域 $k$ 可视为 $A$ 上的测试。对每个测试 $k$-代数选结构映射 $k\to B$。每条 $k$-代数箭头与结构映射交换，因此这些点组成所需截面。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=242#L240)

### L244 hasUnivPoints_structurePt

给定测试 $A$-代数 $B$ 及 $A$-代数箭头 $y\colon k\to B$，用 $y$ 在同一个底环 $B$ 上赋予测试 $k$-代数结构。以其单点及底环恒等映射为泛点。任何兼容箭头的底层环同态由所给底层箭头确定，兼容式保证它保持新赋予的 $k$-结构，所以恰有一个提升。系数映射是局部常值函子作用于恒等底环得到的同构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=248#L244)

### L251 TestOver.ofSelf

用 $A$ 的恒等结构映射将其视为自身的代数。绝对整闭局部整环及预赋值环条件经 isTest_of_preValuationRing 给测试环性质。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=252#L251)

### L254 pointMap_ofSelf_bijective

对任一测试 $A$-代数，从 $A$ 出发的代数箭头只能是结构映射，且它存在。可表函子在每个对象因此恰有一点，相应到单点函子的映射逐点双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=256#L254)

### L263 hasLineFormula_of_cupClass_ne_zero

用 lerayHirsch_bijective_of_repr 归结到可表函子的自由化，再由 isDetectedAtPoints_projLine 和 lerayHirsch_bijective_of_fields 归结到测试域 $k$。该域代数闭，$\ell$ 在其中仍可逆，其极大理想为零。沿 L235 在测试 $k$-代数上取局部常值理论；用 exists_lerayHirsch_basis 在射影直线点的范畴取基，指定希望纳入的类是二次 cupClass。
 
验证这类在沿 oneLocConst 拉回后非零。若它为零，由 L222 对恒等类的公式及 L244 在元素范畴上的比较双射，$\mathrm{etaOneClass}(k)=0$。取 $Q=\ker(A\to k)$，该箭头经剩余域 $\kappa(Q)$ 分解。对 $A$ 上 $\mathrm{etaOneClass}(A)$ 的限制，沿 $A\to\kappa(Q)\to k$ 所得类就是 $\mathrm{etaOneClass}(k)$。域扩张比较由 isDetectedAtPoints_projLine 单射，因此 $Q$ 属于该类的消失域。该消失域是开集，故含 $Q$ 也含其泛化 $(0)$，得到 $\mathrm{etaOneClass}(\kappa(0))=0$。题设 $hg$ 使每个 $g(d)$ 的结构箭头经 $\kappa(0)$ 唯一分解，组成自然截面。对任意点上的 $M$ 上同调类，comp_oneLocConst_surjective 可将它沿 oneLocConst 提升；L222 与 $\mathrm{etaOneClass}(\kappa(0))=0$ 说明它乘 $\eta$ 后为零。这和题设 $ne$ 矛盾。
 
因此选出的基含 cupClass，并在全部可表测试上给 Leray–Hirsch 双射。用 L254 把 $k$ 所表出的函子识别为单点，得到单点的基条件；对射影直线，用单指标幂的逐点同构与 isAffinelyCovered_projLinePow 上的 dévissage，得到直线的基条件。L207 给测试 $k$-代数上的直线公式，再由 L244 和 HasLineFormula.bijective_iff_of_hasUnivPoints 把双射传回原来 $k$ 所表出的对象。前述两次递推给出局部常值理论的公式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=290#L263)

### L293 hasLineFormula_locallyConstant

忠实标量作用使 $A\to\mathbb C_\ell$ 单射，因此每个非零 $a\in A$ 在 $\mathbb C_\ell$ 及沿其结构映射的各测试泛纤维中成为单位。令 $\pi=p^\flat$，$N=O^\flat/(\pi)$。$\pi N=0$，故 isAcyclicAt_almostCoeff 给所需无环性，构成 L143 的倾斜理论。
 
若该理论的点上所有二次基像都为零，L143 的基映射单射性和单支撑嵌入的单射性将给点的总 Ext 为零。单点可逐点识别为 $O^\flat$ 所表出的函子的倾斜限制，因为 $O^\flat$ 是初始 $O^\flat$-代数。用无环比较与零次截面等价，得到 $O^\flat\otimes_{O^\flat}N\otimes_{O^\flat}\mathfrak m$ 为零。消去第一因子后，特别有 $\overline1\otimes\pi=0$，其中 $\pi$ 非单位，故属 $\mathfrak m$。由 LinearMap.ker_tensorProductMk 的商张量核公式，这要求 $\pi\in\pi\mathfrak m$。由于 $\pi\ne0$ 且 $O^\flat$ 是整环，消去 $\pi$ 得 $1\in\mathfrak m$，矛盾。因此二次基像中有非零值，L263 即适用。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=303#L293)

### L308 IsProperOver.isCohomDense_of_coincidences

对每个有限指标上的相等要求族 $\varepsilon$，取由所有 $P_i(y)=P_j(y)$（$j\in\varepsilon(i)$）共同定义的子函子。其稳定性来自自然性。固定一个底点，闭对角线为每一对要求提供刻画重合的理想；取这些理想的和，可把全部要求表达为零点条件。因此各子函子相对仿射，且要求族只有有限种。
 
给定代数闭域赋值子环 $O$ 上的 $y$，令 $z$ 是到该域的像，并取 $\varepsilon$ 为在 $z$ 上重合的全部指标对。由 ValuativeDensity 中的 injective_map_valuationSubring，$y$ 满足这些重合条件。任何满足同一要求的测试点 $x$ 都使其 $P_i(x)$ 族经过 $P_i(z)$ 族分解，故依 $H$ 属于 $U$。由 IsCohomDense.of_affine_cover，所述 $U$ 上同调稠密。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=315#L308)

### L331 multihomIdeal

对 $\Phi$ 的每个单项式指标 $m$，用两坐标 $r_i=(a_i,b_i)$ 写为 $\prod_i a_i^{m_i}b_i^{\deg_i\Phi-m_i}$，系数沿 $\phi$ 映入 $B$。把这些项相加再乘 $\prod_i b_i$。取所得元素生成的理想与 $\phi$ 扩张的 $J$ 之和。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=333#L331)

### L335 map_multihomIdeal

理想扩张保持和，也可逐次扩张，故只需比较单个生成元。施 $f$ 后，每个第 $i$ 坐标对相差单位倍数 $l_i$。因每个非零单项式的 $m_i\le\deg_i\Phi$，在和内每项都带来 $l_i^{\deg_i\Phi}$，外部的 $b_i$ 再带来 $l_i$。所以两个生成元相差单位 $\prod_i l_i^{\deg_i\Phi+1}$，生成同一理想。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=340#L335)

### L344 testSpec

先将测试 $A$-代数纳入交换 $A$-代数，再取 $T$ 的协可表函子，故在 $c$ 上给 $A$-代数箭头 $T\to c$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source#L344)

### L348 testSpec.asAlgHom

取测试点底层范畴态射中的 $A$-代数同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source#L348)

### L352 testUnitLocus

在 $c$ 上保留把 $a$ 送成单位的点。沿任一测试箭头后复合时，环同态保持单位，故得子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=353#L352)

### L356 testUnitLocus.nonempty_iso_away

沿 $T\to L$ 限制 $L$ 的点，$a$ 的像可逆，故得到单位域中的点。反过来，由局部化泛性质，每个把 $a$ 送成单位的 $T$-点唯一延拓到 $L$。两操作互逆由 IsLocalization.lift_eq 与局部化的外延性给出；同一唯一性使构造与后复合相容。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=361#L356)

### L365 affineToLines

在第 $i$ 个射影直线上取点 $(\psi(e(X_i)):1)$。环映射保持该仿射参数，见 map_affinePt，因此各坐标组成自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=369#L365)

### L370 类型类实例 L370

若两个点的射影像相等，对每个坐标用 affinePt_injective 得它们在 $e(X_i)$ 上相等。经 $e$ 后因此在所有多项式变量及来自 $A$ 的系数上相同，故两代数映射相同。逐点单射给单态射实例。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=371#L370)

### L373 multihomIdeal_eq_top_iff

若 $q$ 已在仿射图中，用唯一的 $\psi$ 表示。对标准坐标行 $(X_i,1)$ 施 $\psi\circ e$ 后，与 $q$ 的选定行只差单位因子。由 L335，相关理想是 $\psi(a)$ 的主理想，因为 $J=0$ 且标准行的第二坐标全为 $1$。它是单位理想当且仅当 $\psi(a)$ 可逆，由 L370 恰等价于 $q$ 在相应单位域的像中。
 
若假设 $q$ 在仿射图外而该理想是单位理想，生成元可逆，其中每个第二坐标都是因子，因而都可逆。将各行除以第二坐标得仿射参数 $x_i$，用 $e^{-1}$ 后接在 $x_i$ 上求值构造 $\psi$。由 affinePt_eq_map，其像就是 $q$，与假设矛盾。仿射图外又不可能在单位域的像中，故等价成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=383#L373)

### L389 offClosedFibre

沿 $Y$ 到单点的映射拉回由 $\mathfrak m_A$ 扩张而来的理想族的单位理想域。也就是保留那些底环中 $\mathfrak m_A$ 生成单位理想的全部 $Y$ 点。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source#L389)

### L396 ComparedTheory.isGood_iff_of_locally_bijective

以 $u$ 诱导相对自由化之间的映射。对任意限制后的 Zariski 下降系数，用 LocalIso.isCohomEquiv 检查它。对同像的一对生成元，条件 $i$ 与下降使它们的差局部为零；若生成元落在 $u^{-1}U$，其相对类本身为零。由 mem_of_map_eq_zero，这两类关系控制整个核，故核截面都局部为零。
 
对余核，只需在目标生成元上检查，再用 mem_of_mk_mem 延拓。由 $s$ 与下降，局部上该点有 $u$ 的原像，或已落在 $U$ 中。在前一情形取原像的相对类，在后一情形取零，故余核局部为零。由此在所有所需系数下得上同调等价，再用 isGood_iff_of_isCohomEquiv 转移 IsGood。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=406#L396)

### L410 ComparedTheory.mulClassOp

在每个理论上先沿 $\pi$ 拉回，再以限制后的 $\xi$ 作乘类运算，最后沿 $p$ 拉回。$N$ 的逐点平坦性使乘类所需的张量成立。由 mulClass_naturality 与拉回同复合的相容性，这三步同理论的任何比较交换，故组成所需自然运算。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=415#L410)

### L419 ComparedTheory.isGood_of_prod_projLine

记 $U_1$ 为射影直线上第一坐标可逆的图。comp_etaClass_eq_zero_of_isUnit 给 $\eta$ 沿 $U_1$ 拉回为零，故由相对自由化的正合三角，$\eta$ 来自相对类 $\xi$。在较小的相对自由化上，先沿模 $\ell$ 投影拉回，再乘 $\xi$，用 relFreeAb.prod 把它送到题给的乘积对。反向运算把直线坐标选为新的射影参数，随后沿该参数积分。沿所选截面拉回与理论比较交换，因此这给一个自然运算。
 
计算它们的复合。生成元上的 relFreeAb.prod 方块和 $\xi$ 提升 $\eta$ 的等式，连同 L95，把积分前的类写为模 $\ell$ 拉回后的输入乘重言 cupClass。integrate_mul_cupClass 说明积分后正好是这个输入，因而复合就是沿模 $\ell$ 投影拉回。将这一对运算作为单项代入 isGood_of_retract，得到 $Y,V$ 的 IsGood。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=430#L419)

### L439 ComparedTheory.rootPairs

在两个单位域的乘积中，保留 $\psi(f)$ 与 $\psi(X)-w(\mathrm{root})$ 相伴、且 $w,\psi$ 对 $R$ 的限制相同的点对。$w$ 的根关系已由其定义域保证。环同态把单位送到单位，且保持基底取值等式，所以所得集合逐点组成子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=442#L439)

### L444 ComparedTheory.exists_notMem_of_rootPairs

由两映射在 $R$ 上相同且 $\psi(X)=w(\mathrm{root})+t$，对多项式 $p$ 作 Horner 归纳，得到 $\psi(p)-w(\overline p)=r_p t$，且 $r_p\equiv\psi(p')\pmod m$。常数取 $r_p=0$。乘 $X$ 时差商成为 $\psi(p)+w(\mathrm{root})r_p$，模 $m$ 等于积的导数，因为 $t\in m$。
 
对 $f$，根处的值为零，故 $\psi(f)=r_f t$。对 $g$，两值模 $m$ 相等，而至少一边为单位，故两者都在 $m$ 外。标准 étale 条件的多项式关系模 $m$ 后杀掉 $f$ 项，$g$ 的像非零，迫使 $\psi(f')$ 的像非零。因此 $r_f\notin m$。取 $a=w(\overline g)\psi(g)\varepsilon r_f$，由素性 $a\notin m$。沿任何使 $a$ 可逆的箭头，四个因子都可逆，且 $\psi(f)$ 与差值 $t$ 相伴，基底取值仍相同，故得到 rootPairs。最后应用 $s$ 给出 $S(d,f)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=455#L444)

### L462 ComparedTheory.isGood_principal_open

记 $X=(\mathbb P^1)^d$，$Q$ 为基底极大理想的扩张族，$V$ 为仿射图中 $a$ 可逆的像。对任意 $J\subseteq A$，按 L331、L335 用各点的射影行定义相容理想族 $I_J$。在射影点的元素范畴取 $I_{\mathfrak m_A}$ 的零点系数 $F$。Theory.isCohomDense_botLocus 给 $I_{\mathfrak m_A}=0$ 的域对 $F$ 稠密，故由包含关系，$Q=0$ 的域也稠密。proper base change 的 isDetectedAtPoints_of_proper 适用于 $X$，因为在 $I_{\mathfrak m_A}=0$ 处系数商逐点双射。由 exists_lerayHirsch_basis 取得 $F$ 的基类，在杀死 $Q$ 的可表测试上给双射。$Q=0$ 域稠密且在那里局部常值系数至 $Q$ 的零点商逐点双射，故 L363 允许把基类提升为以该零点商为第一变量的类 $\theta_i$。
 
若两个点函子之间的映射在 $Q=0$ 的测试上逐点双射，分别应用 L363 于源系数和目标系数，再用 lerayHirsch_mapRange_comp 的方块，$\theta$ 的基性质便沿此映射传递。对一般可表测试 $c$，取其除以 $\sqrt{Q_c}$ 的商测试。L368 的唯一分解给两可表函子在 $Q=0$ 域逐点双射。商测试上，旧基映射是先沿系数商取像再施新基映射，因为 $\theta_i$ 提升旧类。源端在可表对象上由零次截面计算，系数商给满射，所以从旧基双射得到新基双射，进而传回 $c$。再用 IsAffinelyCovered.devissage_bijective，把新基性质推到有仿射覆盖的点函子。
 
令 $W$ 为 $I_{\mathfrak m_A}$ 为单位理想的域。由 L373 及理想求和公式，$V\cup\mathrm{offClosedFibre}\subseteq W$。在 $Q=0$ 的测试上 $V\to W$ 逐点双射。$V$ 由仿射嵌入的单性及 L356 同构于局部化所表出的函子。因此上述基性质适用于 $V$，也经比较适用于 $W$；它同样适用于有仿射覆盖的 $X$。相对自由化的短正合列及 isClosedClass_lerayHirsch 给 $\theta$ 在 $\mathbb Z[X]/\mathbb Z[W]$ 上双射。另一方面，以 $L$ 给的基底相对自由化为起点，乘 $\ell$ 的短正合列把 IsGood 传给其模 $\ell$ 余核。用 isCohomEquiv_constToZeros 与 IsGood 的不变性，将其传给 $Q$ 的零点系数商。以以上 Leray–Hirsch 满射应用 isGood_topPoints_of_surjective，得 $\mathbb Z[X]/\mathbb Z[W]$ 的 IsGood。
 
最后用 Zariski 下降比较 $W$ 与 $V\cup\mathrm{offClosedFibre}$。在 $W$ 的一个点和一个极大理想 $m$ 上，若 $Q\subseteq m$，则 $I_0$ 不可能也包含于 $m$，因为 $I_0+Q=(1)$。由 L347 选 $m$ 外的元素，反转后 $I_0=(1)$，于是由 L373 落入 $V$。若 $Q\not\subseteq m$，对 $Q$ 用 L347，反转后落入 offClosedFibre。这给所需的局部稠密性，isCohomEquiv_of_le 与 IsGood 的不变性遂给题中的相对自由化。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=503#L462)

### L510 ComparedTheory.isGood_standard_etale

设 $Y$ 为根商环的 $g$ 单位域，$E$ 为多项式环的 $g$ 单位域。把 rootPairs 的 $(w,\psi)$ 送到 $Y\times\mathbb P^1$ 中的 $(w,(\psi(X)-w(\mathrm{root}):1))$，环映射保持此公式。该映射逐点单射，因为 $w$ 及差值给出 $\psi(X)$，两者在 $R$ 上相同又给出 $\psi$ 的全部系数取值。
 
使用 L396 与这一单射。对目标点 $(w,q)$ 及极大理想 $m$，记 $q$ 的选定坐标行为 $(a,b)$。若 $a\notin m$，反转 $a$ 后点进入第一坐标可逆的图。若 $a\in m$，则 $b\notin m$，因为两坐标生成单位理想。由 exists_idempotent_dvd_of_notMem，取不在 $m$ 的幂等元 $\varepsilon=bz$。定义 $\psi$ 在 $R$ 上沿 $w$，在 $X$ 上取 $w(\mathrm{root})+za$。差值 $za$ 在 $m$ 中且 $w(\overline g)$ 已可逆，故 L444 给局部化后的根对，并可要求 $\varepsilon$ 可逆。此时 $\varepsilon=1$，所以 $b\cdot za=a$，根对的仿射点正是 $q$ 的像。于是根对的像与乘积对中被除去的域局部覆盖整个目标。
 
再对 rootPairs 到 $E$ 的第二投影应用 L396，目标被除去的域取 offClosedFibre 与 $f$ 单位域的并。给定 $\psi$ 和 $m$，若 $\psi(f)\notin m$，反转它便落入该域。若 $\psi(f)\in m$，$f$ 的单首性与测试环的绝对整闭性给根 $y$，其模 $m$ 的像等于 $\psi(X)$，见 exists_root_map_eq。它定义 $w$，用 $\psi(g)$ 已可逆及 L444 得局部提升。对同一个 $\psi$ 的两个根对，若 $\psi(f)\in m$，两根之差在 $m$，因为两个与根的差值都被 $\psi(f)$ 整除。将其中一个根作为多项式取值而用 L444，得局部上零与两根之差相伴，故两根相等，两个根商映射也相等。若 $\psi(f)\notin m$，反转它使两相对生成元都为零。由根对的相伴关系，$f$ 可逆恰等价于其乘积像在第一坐标可逆图，所以两次切除使用的是同一相对域。
 
由 L462 分别对 $g$ 和 $gf$ 在 $(\mathbb P^1)^d$ 中得到 IsGood。仿射嵌入单射，而 $gf$ 可逆等价于 $g$ 与 $f$ 均可逆。故 shortExact_triple 把这两个相对自由化作为中项和商，核为刚才 $E$ 的相对自由化。由 isGood_of_shortExact，这个核满足 IsGood。依次用上述两次切除，再用 L419 对额外射影直线取回，即得 $Y$ 的相对结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=541#L510)

### L553 CutsOutLocus.IsNoetherNormalization.pullback_injective

由 exists_galois_closure 取有限群 $G$、有限且单射的代数映射 $f\colon k[X]\to B$，以及一族齐次解 $b_\sigma$，它们的 $\Lambda$ 值都是 $f(X)$。在泛纤维测试上构造辅助函子 $W$。其点由 $v\colon B\to C$ 及点族 $x_\sigma$ 给出，要求 $x_\sigma$ 具有齐次坐标 $v\circ b_\sigma$，并要求 $v(f(X))$ 生成单位理想。由题设 $E$，每个 $\sigma$ 给 $W\to O$，这些箭头到 $\mathbb P^d$ 的复合都等于由 $v(f(X))$ 给出的同一投影。exists_transfer_map 于是给 $l,\nu$，满足 $\mathbb Z[\pi]\circ\nu=|G|\,l$，其中 $\pi$ 是 $O$ 到 $\mathbb P^d$ 的映射。若共同投影的像上同调稠密，且同一投影纤维中由置换配对各 $O$ 像的子函子也稠密，则 $l$ 给上同调双射。此时 $\nu^*\pi^*=|G|\,l^*$ 单射，因为泛纤维系数的上同调是特征零域 $k$ 上的模，乘非零整数 $|G|$ 单射。因此只需验证这两处稠密性。
 
两处都用 hasZariskiDescent_genericOver。固定测试泛纤维环 $C$ 的极大理想 $m$，将 $C_m$ 识别为代数闭域 $K$ 的赋值子环，记 $C\to K$ 为 $\kappa$。对任意有限族等式，若它们施 $\kappa$ 后成立，则可用局部化的等式判据选共同的 $g\notin m$，使反转 $g$ 后全部成立。
 
先检查投影的像。给定射影点的生成坐标 $w$，$\kappa$ 后的求值 $k[X]\to K$ 沿 $f$ 延拓到 $\varphi\colon B\to K$，由 $f$ 有限整、单射及 K 代数闭。取 $B$ 在 $k[X]$ 上的有限表示。每个表示生成元的 $\varphi$ 值相对于 $C\to K$ 整，所以由测试环的绝对整闭性和 mem_range_of_isIntegralElem，可选 $C$ 中的代表。有限条表示关系在 $K$ 中成立，故取共同的 $g\notin m$ 清掉这些关系的局部化误差。沿任意使 $g$ 可逆的箭头，代表值便定义 $B$ 的映射 $v$，其 $v(f(X))$ 恰等于相应的 $w$ 的像。先在 $m$ 的剩余域使用此构造。对每个 $\sigma$，$v(b_\sigma)$ 至少有一个坐标非零，否则 $\Lambda$ 的全部坐标值会为零，与 $w$ 生成单位理想矛盾。选这些坐标的代表，乘入 $g$ 得到仍在 $m$ 外的元素。反转它后，对每个 $\sigma$ 应用 exists_universal_chart，因相应齐次解的选定坐标可逆，得到具有这些坐标的点 $x_\sigma$。这些数据给 $W$ 上的提升，且同一射影坐标保证投影回到给定点。
 
再检查成对一致的子函子。取 $W$ 中投影相同的一对点。projSpace.mk_eq_mk_iff_exists_unit 使其两组投影坐标相差一个单位 $u$。施 $\kappa$ 后，可用 Galois 闭包的性质，取 $\tau\in G$ 使对每个 $\sigma$，第二点的 $b_\sigma$ 坐标等于经 $u$ 缩放的第一点的 $b_{\tau\sigma}$ 坐标。用 $G$ 和坐标集均有限，取共同 $g\notin m$ 使这些等式在所有反转 $g$ 的箭头上成立。坐标按单位缩放给同一射影嵌入的点，由 IsUnimodCoords.ext，所对应的 $O$ 中两像相等。因此左乘 $\tau$ 给所需配对置换。两处局部条件都满足，Zariski 下降和上述传递等式给 $\pi^*$ 单射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean&view=source&end=608#L553)
