# Bessel 商上的积分与幺幂方向取平均

在 $\operatorname{Hom}(V,V')$ 中用有理矩阵记录 Heisenberg 平移。Bessel 子群 $B_Y$ 可分解为升次数的幺幂部分与正定块 $U(X)$。这里先证明有理 Bessel 点在 $B_Y$ 中余紧，再将指定行变量的周期平均从 Bessel 积分中提出。 [Bessel 子群到正定块的投影](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l108-gradingexists_besselgroup_proj)

在 Theta 周期的展开中，余紧性用于给矩阵常数项的绝对和取一致上界。 [Theta 周期的一步展开](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean#l359-gradingintegral_besselgroup_unfold)

## Hom 空间的 Weil 作用

### L20 Space.homAtPoint

若 $x,x'$ 分别为 $V,V'$ 的阿代尔标架，有理坐标中的映射矩阵 $W$ 在标架坐标中成为 $(x')^{-1}Wx$。将这一矩阵写成向量，得到 Hom 空间中的点。这个变换保持加法。 [Lean 源码 · 先改换两侧标架再向量化](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=21#L18)

### L26 Space.homBicharacter

将两个有理坐标矩阵 $A,B$ 分别通过 L20 转到 Hom 空间的标架坐标，再取该空间的 Heisenberg 双特征标，记为 $\beta(A,B)$。 [Lean 源码 · 在两个标架坐标点上取双特征标](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=27#L24)

### L31 Space.twistedPairWeil

用源和目标的指标类型选取特征标 $\alpha_\iota,\alpha_{\iota'}$。所用的 Weil 表示在 $(g,h)$ 上把 Hom 空间的底层作用乘以 $\alpha_\iota(\det h)\alpha_{\iota'}(\det g)^{-1}$。 [Lean 源码 · 指定两侧秩对应的扭转特征标](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=31#L29) · [双对 Weil 表示的定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l296-pairweil)

### L33 Space.homBicharacter_eq

Hom 空间的配对在有理矩阵坐标中给出 $\operatorname{tr}(J^{-1}B^*J'A)=\operatorname{tr}(B^\sharp A)$。具体地，将两矩阵写成标架坐标后，Hom 的 Gram 矩阵按两侧形式的 Kronecker 乘积作用。展开配对得到矩阵迹。再用 $x^*Jx$、$(x')^*J'x'$ 的标架等式及迹的循环性，消去两侧标架。代入 Heisenberg 双特征标的定义，即

$$
\beta(A,B)=\psi_E\!\left(\frac{j}{2}\operatorname{tr}(B^\sharp A)\right).
$$

[Lean 源码 · 在 Hom 配对中消去标架并识别伴随的迹](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=35#L33)

### L37 Space.finCoord_homAtPoint

对 L20 的矩阵逐项取有限分量，得到 $(x'_f)^{-1}W_f x_f$。有限 Weil 坐标还包含 datum 中规定的标量 $\alpha_{\mathrm{Weil}}^{-1}$，所以结果是这个标量乘上述矩阵后得到的向量。 [Lean 源码 · 将标架变换投影到有限分量并保留坐标标量](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=39#L37)

### L43 Space.homHeisOp

给定有理坐标形式的矩阵 $W$，先计算它在 Hom 空间的标架坐标，再在该点施加 Heisenberg 算子 $\varrho$。 [Lean 源码 · 定义由 Hom 矩阵指定的 Heisenberg 算子](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=43#L41)

### L48 Space.IsThetaLift

对任意阿基米德多项式 $P$ 与源系数泛函 $\ell$，要求存在一个目标泛函 $\ell'$，使下式对参数 $o$、有限 datum $\Phi$、源自守形式 $\phi$ 及目标群元 $h$ 同时成立。记 $F_{P,\Phi}$ 为实向量与有限 datum 积分合成的 Schwartz 向量，则所要求的恒等式为

$$
\int_{[U(V)]}\theta\bigl(\omega_{\alpha_o}(g,h)F_{P,\Phi}\bigr)\,
\operatorname{coeff}_{\ell}(\phi,g)\,dg
=\operatorname{coeff}_{\ell'}(k_o(\Phi,\phi),h).
$$

此处源、目标取各自的标准正定空间，系数使用源码规定的自守形式求值。 [Lean 源码 · 给出一个目标泛函须统一实现的积分恒等式](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=51#L45)

## 有理 Bessel 点的余紧性

### L64 Grading.isCocompact_ratBessel

设 $p:B_Y\to U(X)(\mathbb A)$ 是取正定块的投影。正定酉群有紧的有理商，故可取正定块有理点 $\delta$，使 $\delta p(g)$ 落入固定紧集 $D$。它的块嵌入也是有理 Bessel 点。于是

$$
\operatorname{incl}_X(\delta)\,g
=n\,\operatorname{incl}_X(a),\qquad a\in D,
$$

其中 $n$ 在升次数幺幂子群。接下来把 $n$ 的有理左平移控制在另一个固定紧集内。 [Lean 源码 · 先把正定块归约到固定紧集](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=72#L62) · [正定空间有理商的紧性](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l156-spaceexists_iscompact_of_definite)

令 $M$ 为 $n^{-1}$ 的有理坐标矩阵，取紧集 $A$，使 $\mathbb A_E=E+A$。构造按级数分块的有理单位三角矩阵 $R$，使 $MR$ 的所有条目落在 $A\cup\{0,1\}$。每一列都按行级数递增构造 $R_{ik}$。只在行级数严格高于列级数的条目上自由选取，其余取恒等矩阵的值。对允许的条目，有

$$
(MR)_{ik}=R_{ik}+\sum_{\lambda(l)<\lambda(i)}(M-I)_{il}R_{lk}.
$$

自由条目中的和式已由低级行确定，故可选 $R_{ik}\in E$ 将结果调整到 $A$。其余条目中，每个可能进入和式的中间行级数都严格低于列级数，所以该行在这一列取零，余下恒等矩阵的条目。由单位三角条件，$R$ 可逆。这给出有理三角子群中的有界标架见证。对该子群使用有界标架紧性定理，取得有理酉元 $\beta$，其与恒等矩阵之差仍严格升次数，且 $\beta n$ 落入固定紧集 $K$。因此 $\beta\operatorname{incl}_X(\delta)g$ 落入 $K\operatorname{incl}_X(D)$。取与闭子群 $B_Y$ 的交，便得到所需的紧代表集。 [Lean 源码 · 逐行构造有理架并用有界架回到有理酉群](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=84#L68) · [有界架紧性定理](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l132-spaceexists_iscompact_of_bounded_frame)

[Lean 源码](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=84#L64)

### L91 Grading.exists_eichlerMap

设 $x$ 只在级数大于 $\max(0,k)$ 的分量上非零，$y$ 支撑在级数 $-k$。Gram 矩阵只配对互为相反数的级数，故 $\langle x,x\rangle=0$、$\langle y,x\rangle=0$。令 $\eta=\langle y,y\rangle/2$，则 $\eta+\bar\eta=\langle y,y\rangle$。这些是 Eichler 变换

$$
v\longmapsto v+\langle y,v\rangle x-\langle x,v\rangle(y+\eta x)
$$

保持配对的条件。第一项的改动从级数 $k$ 到严格大于 $k$ 的级数。第二项改动中的输入级数小于 $-\max(0,k)$，而输出在级数 $-k$ 或 $x$ 的支撑上，也都严格升级。因此这个酉矩阵在有理坐标中给出幺幂子群的元素。 [Lean 源码 · 用分级配对验证 Eichler 变换的酉性和升次数](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=97#L88) · [Eichler 变换保持形式的引理](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l26-eichlermap_mulvec "从这组定义或引理的第一条中文小节开始")

### L101 Grading.besselMeasure

取 $B_Y$ 上的 Haar 测度，并用有理 Bessel 点的截断函数得到商积分。这一商积分记作 $\mu_B$。 [Lean 源码 · 以有理子群和 Haar 测度定义商积分](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=101#L99)

### L103 Grading.isFiniteMeasure_besselMeasure

由 L64，有理 Bessel 点在 $B_Y$ 中余紧。余紧离散子群的商测度有限，所以 $\mu_B$ 是有限测度。 [余紧离散子群的商测度有限](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l197-isfinitemeasure_quotmeasure_of_cocompact) · [Lean 源码 · 由余紧性推出商测度有限](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=104#L103)

### L106 Bessel 子群的 Haar 测度右不变

有理 Bessel 点是离散子群，由 L103 有有限共体积。具有有限共体积离散子群的局部紧群是幺模群，故其左 Haar 测度也右不变。 [Lean 源码 · 用离散子群的有限共体积取得右不变性](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=107#L106) · [有限共体积推出幺模性的引理](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l179-ismulrightinvariant_of_finite_covolume)

## 将行变量的周期平均送到正定商

### L112 Grading.integral_besselMeasure_eq_of_mean

取互异的一级串基行 $v_i$，记 $R(n)_{i,x}=c(M_n-I)_{v_i,x}$，其中 $x$ 遍历正定块。设 $\phi$ 在酉群上连续，并在有理 Bessel 点左乘下不变。假定对每个正定块参数 $a$，存在连续的有理行向量周期函数 $f_a$，使幺幂元上有 $\phi(n\,\operatorname{incl}_X(a))=f_a(R(n))$。设商平均 $M(a)$ 连续且在正定块有理点左乘下不变。

两个严格升次数的矩阵相乘至少升两级，因而乘积差项在 $X$ 到一级的条目中只保留两份原来的差项。有 $R(n_1n_2)=R(n_1)+R(n_2)$。对任意行向量 $b$，用 L91 构造 $u_b$。取 $x$ 为一级串基向量的指标函数，取 $y$ 在 $X$ 中的坐标为相应的 $c^{-1}\bar b$。串基中至多有一个一级指标，所以单射的行指标恰与这些坐标对应。Eichler 公式给出 $R(u_b)=b$，从而 $R(nu_b)=R(n)+b$，并且 $b\mapsto u_b$ 连续。 [Lean 源码 · 用 Eichler 变换实现行变量的任意平移](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=129#L118)

令 $F=\phi-M\circ p$，$H=p^{-1}(\Gamma_X)$，其中 $\Gamma_X$ 是正定块的有理点群。$H$ 闭，包含有理 Bessel 点，且这些点在 $H$ 中仍然余紧。因此 $H$ 的 Haar 测度右不变。对 $r=n_r\operatorname{incl}_X(p(r))\in B_Y$，取 $j(r,b)=u_b n_r^{-1}\in H$。若 $s\in H$，其正定块 $p(s)$ 有理。先将 $sj(r,b)r$ 写成 $su_b\operatorname{incl}_X(p(r))$，再用 $F$ 的左不变性去掉左侧的 $\operatorname{incl}_X(p(s))$。于是剩下的幺幂因子为 $\tilde n_s u_b$，其中 $\tilde n_s=\operatorname{incl}_X(p(s))^{-1}s$，从而

$$
F(sj(r,b)r)
= f_{p(r)}(R(\tilde n_s)+b)-M(p(r)).
$$

对 $b$ 取加法商的归一化平均，第一项由平移不变性平均为 $M(p(r))$，故右边平均为零。另一方面，右乘 $j(r,b)$ 保持 $H$ 的 Haar 测度。商积分消去引理用这两个性质给出 $\int_{[B_Y]} F=0$。最后沿连续满射 $p$ 推送 Haar 商积分，得到某个固定实系数 $\kappa$，使

$$
\int_{[B_Y]}\phi\,d\mu_B
=\kappa\int_{[U(X)]} M(a)\,da.
$$

[Lean 源码 · 减去行变量的平均再应用商积分消去与推送](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=144#L130) · [平均为零时的商积分消去](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l148-integral_quotmeasure_eq_zero_of_mean) · [商积分的推送公式](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l28-exists_integral_quotmeasure_push)

[Lean 源码](/?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean&view=source&end=144#L112)
