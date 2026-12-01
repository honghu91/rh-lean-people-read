# 共同载体的非零性与局部近似

### L23 carrierForm_spec

设 $m>0$ 为偶数，且有权零驯角色。共同载体的类和恒等式把载体写成有限个定号 theta 核的线性组合。有限数据 $\chi(\det X)$ 非零时 $X$ 可逆，故核快速衰减。有限右平移在数据中引入逆行列式角色，正好与 Weil 角色相消，所以核被最大紧层固定，在每个主同余层都有型。再用负块行列式幂的全纯数据公式，取正指标在前的序，得到正块权零、负块权 $3m$。有限线性组合保持层、快速衰减及全纯权。 [由有限数据的支撑推出快速衰减](/proof/notes?file=src%2FNew%2FRows%2FCarrier.lean#l42-israpid_modkernel) · [共同载体的类和](/proof/notes?file=src%2FNew%2FRows%2FCarrier.lean#l178-stdclasssum_carrierxi_eq_carrierform) · [Lean 源码 · 检查层、衰减及全纯权](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=35#L18)

### L39 carrierForm_ne_zero

将常数 $1$ 从负定秩 $m$ 的空间提升到秩 $3m$，处在 $2m<3m$ 的稳定范围。模数为一的单点真空满足 Rallis 的尖锐数据条件。若提升为零，则实 Weil 矩阵系数乘源形式的 Petersson 配对的积分必须为零。源形式就是 $1$，其 Petersson 范数平方正。用负块行列式幂的矩阵系数公式，此处实系数等于所用 Fock 向量的正范数平方，因负定一侧相应的两个全纯权均为零。该行列式多项式非零，因此积分为一个正数乘紧群的正体积，矛盾。[稳定范围下的消失条件](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l221-integral_eq_zero_of_lift_eq_zero) · [Lean 源码 · 正矩阵系数排除零提升](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=50#L37)

### L54 Data.negIndex_posRowIndex_spec

负指标选择分为附加负块和 $W_j$ 内的负块，两像不交。前一部分保持编号，后一部分用严格递增的 $\mathrm{posRank}(i)$ 取基编号，其值在 $0,\dots,r-1$ 内，故两部分都单射。正指标对固定 $h$ 亦分为原空间的编号 $h+i$ 与附加正块编号，两像不交且各自单射。按符号定义，所有取到的负指标确为负，所有正指标确为正。[Lean 源码 · 按指标所在块逐项检查](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=58#L54)

### L65 Data.exists_fNatural_approx

记 $\nu=\mathrm{nStar}(D)$、$B=5b$。要选一个与 $g$ 无关的有界函数 $K_0$，使每个第一极小值不小于 $(5b^{24})^{-1/2}$ 的点 $g$，都可用一组 $F_a^\natural$ 的线性组合在 $gy$ 逼近 $K_0(y)$，误差至多 $\epsilon\|y\|^{6\nu}$，并有 $(4B^{7\nu}+1)\epsilon<|K_0(1)|$。[Lean 源码 · 量词与误差要求](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=68#L62)

**构造固定函数。** 在共同载体 $F_{\rm car}$ 上选近极大点 $x$，使 $F_{\rm car}(x)\ne0$、处处模至多 $2|F_{\rm car}(x)|$，且 $x$ 处的格第一极小值有下界。令 $v$ 是 $\mathrm{linePoly}$ 的 Fock 向量，$C_v(u,y)=\langle v,\Omega(u,\iota(y))v\rangle$，其中 $\iota$ 在附加块取单位。取载体端的权 $\varsigma$，令 $M_\varsigma$ 为其全纯子式系数。设

$$
K_0(y)=\int F_{\rm car}(xu)\, C_v(u,y)\, M_\varsigma(u)\,du.
$$

实 Weil 表示酉，故 $|C_v(u,y)|\le\|v\|^2$。全纯子式的积分界给出 $K_0$ 关于 $y$ 的一致界。在 $y=1$，系数公式给 $C_v(u,1)=\|v\|^2 M_a(u)\overline{M_k(u)}$。权的计算表明 $F_{\rm car}(xu)M_a(u)M_\varsigma(u)$ 的权为 $k$。全纯再生式给出 $K_0(1)=F_{\rm car}(x)\|v\|^2 I_k$，其中 $I_k=\int|M_k|^2>0$。指标单射保证行列式多项式非零，故 $K_0(1)\ne0$。 [全纯子式的积分界](/proof/notes?file=src%2FNew%2FRows%2FSparseThetaSum.lean#l30-integral_mul_holminorspi_le) · [全纯权的再生积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l58-isholofweightintegral_mul_conj_holminorspi) · [Lean 源码 · 近极大点和矩阵系数](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=89#L69) · [Lean 源码 · 有界性和单位点的再生式](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=109#L97)

**由稀疏核得到近似。** 对给定 $g$，取载体点 $x$ 到添块后的 $g$ 所对应的 Hom 格。附加块在单位点的第一极小值至少一；直和与 Hom 格的极小值界，以及 $|N_1/\bar\pi_G^2|=N_1/g_{\rm prod}$，验证稀疏核引理的假设。取分离尺度 $b^7x_D$ 和衰减参数 $q=2\nu$，这里 $x_D$ 是数据的数值尺度。得到一个有限 datum，其核与 $C_v(u,y)$ 的差可按 $\|u\|^{6\nu}\|y\|^{6\nu}$ 控制。误差常数含 $(100(d+2q)/(b^7x_D)^2)^q$。重复用全纯子式积分界把 $u$ 的多项式增长吸收，对载体积分后的误差仍至多 $\epsilon\|y\|^{6\nu}$。次数和尺度界使括号内至多 $b^{-12}$，所以即使乘再生积分估计的 $B^{7\nu}$ 和隔离所需的 $4B^{7\nu}+1$，误差仍严格小于 $|K_0(1)|$。[稀疏核估计](/proof/notes?file=src%2FNew%2FRows%2FSparseThetaSum.lean#l133-norm_modkernel_sub_realinner_le) · [Lean 源码 · 尺度、非零主项及 Hom 格条件](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=141#L110)

**把所得核积分写成现有函数。** 用载体到平坦正定块的再生公式，将 $u$ 上的卷积写成有限的平坦类和多项式配对。短基的可逆性保证所选行列式多项式张成再生公式所需的紧群平移。将平坦块的标准包含 datum 与上一步的稀疏 datum 合成，再对模 $M^2$ 用迹角色展开。每个 Fourier 项的核和多项式正是一个 $F_a^\natural$ 的积分定义。将这两组有限系数相乘，得到所需的 $c_a(g)$。这把近似写成已有的有限函数族。[平坦块的再生公式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean#l100-reproducing_formula_modkernel) · [Lean 源码 · 选短行并应用再生式](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=96#L90) · [Lean 源码 · 将有限展开识别为自然形式](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=146#L142)

[Lean 源码](/?file=src%2FNew%2FRows%2FNaturalFormNear.lean&view=source&end=146#L65)
