# Theta 提升下的 Bessel 周期展开

设 $V,V'$ 带分次结构 $Y,Y'$，串基长度分别为 $s,s-1$，源和目标的级数记作 $\lambda,\lambda'$。令 $T:V\to V'$ 为标准串基映射，$A_g,B_h$ 分别表示源、目标群元的有理坐标矩阵，$\omega(g,h)$ 为扭转的 Weil 表示。记 $\beta$ 为 Hom 空间的 Heisenberg 双特征标。展开的目标是把 Theta 核的 Bessel 周期写成一个目标商上的积分，其中核只涉及 $T$ 处的常数项。 [标准映射及其伴随](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean#l37-gradingformadjoint_stringmap_mul_stringmap) · [Bessel 商测度](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l101-gradingbesselmeasure)

幺幂换元时，零项的字符由正次数对角块的行列式给出。 [正次数零项的变换公式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l58-zeroterm_omega_of_inclmatrix)

## 哪些有理矩阵的项能够留下

### L35 Grading.Survives

给定目标权重 $d$。对任意源幺幂元 $u$，若 $A_u-I$ 至少升两级，且 $W(A_u-I)$ 对权重 $d$ 的次数为正，则要求

$$
\beta(TA_u,T)=\beta(WA_u,W).
$$

左边来自通用函数的幺幂字符，右边来自 $W$ 处常数项的 Heisenberg 相位。两者相等是该项可能留在周期积分中的条件。 [Lean 源码 · 定义每个可检验幺幂方向的相位相等条件](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=38#L33)

### L43 Grading.eq_of_survives

设 $W$ 通过 L35 的相位检验。固定列向量 $v$ 和源坐标 $k$。假设 $v$ 只在 $\lambda(q)\ge\max(1,2+\lambda(k))$ 的坐标上非零，$Wv$ 在 $d(p)\le\max(\lambda(k),-1)$ 的坐标上为零，并且

$$
d(p)+\lambda(q)\le0\quad\Longrightarrow\quad W_{p,k^\vee}v_q=0.
$$

对任意阿代尔标量 $t$，取只支撑在 $k^\vee$ 的向量 $x$，令该坐标为 $\overline{j^{-1}(J^{-1})_{k,k^\vee}t}$。用 $v,x$ 构造 Eichler 变换 $u$。其差矩阵为

$$
A_u-I=v x^*J-(x+\eta v)v^*J,\qquad \eta=\tfrac12x^*Jx .
$$

逐项检查次数。$vx^*J$ 的输入列是 $k$，输出行至少高两级。$xv^*J$ 的输出级数为 $-\lambda(k)$，输入级数至多为 $-(2+\lambda(k))$。$\eta vv^*J$ 的输出至少为一级，输入至多为负一级。因此三项都至少升两级。左乘 $W$ 后，$Wv$ 的支撑级数同时严格大于 $\lambda(k)$ 和 $-1$，所以含有 $Wv$ 的两项为正次数。含 $Wx$ 的一项为正次数正是最后一个支撑条件。故 $u$ 可用于 L35。 [Lean 源码 · 选取完全由坐标 $k$ 和参数 $t$ 决定的 Eichler 方向](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=51#L43) · [Eichler 变换的分级条件](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l91-gradingexists_eichlermap)

对任意 $Z:V\to V'$，令 $Q=Z^*J'Z$，并展开 $\operatorname{tr}(Z^\sharp Z A_u)$。恒等项的迹和 $\eta v^*Qv$ 都自伴，乘以反自伴的 $j/2$ 后，在标准加法特征标下贡献为 $1$。两个交叉项为 $x^*Qv-\overline{x^*Qv}$，所以 $\beta(ZA_u,Z)=\psi_E(jx^*Qv)$。由 $x$ 的选取，$jx^*Qv=t(Z^\sharp Z v)_k$。对 $Z=T,W$ 使用 L35，得到

$$
\psi_E\!\left(t\,((T^\sharp T-W^\sharp W)v)_k\right)=1
\quad\text{对所有 }t.
$$

阿代尔加法配对非退化，故两个 Gram 算子作用在 $v$ 后的第 $k$ 个坐标相等。 [Lean 源码 · 展开迹，将相位相等换成坐标相等](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=59#L50) · [加法特征标的自伴部分](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l20-stdaddchar_half) · [阿代尔加法配对的非退化性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharBasic.lean#l79-eq_zero_of_forall_stdaddchar_eq_one)

[Lean 源码](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=59#L43)

### L65 Grading.exists_gradeOf_succ_isUnit_stringMap

设 $k$ 是目标的非负级串基指标。在源取同编号的 $a$，其级数为 $\lambda'(k)+1$。$T_{ka}$ 为非零的有理标量，故在阿代尔中可逆。若 $W$ 与 $T$ 在所有正级列的负次数部分一致，则 $W_{\ell a}=T_{\ell a}$ 对 $\lambda'(\ell)\le\lambda'(k)$ 成立。因而只支撑在这些级数上的行向量 $m$ 满足

$$
\sum_\ell m_\ell W_{\ell a}=m_k T_{ka}.
$$

这是从一个矩阵乘积中提取第 $k$ 个系数所用的等式。 [Lean 源码 · 选用同编号的源列并将求和缩减为单项](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=69#L62)

### L72 Grading.agreesWithT_mul_iff

设 $W$ 已在正级列的负次数部分与 $T$ 一致。若 $g\in B_Y$，正级列 $a$ 在 $A_g-I$ 中只支撑到更高级。若 $\lambda'(b)<\lambda(a)$，这些更高级的中间指标 $i$ 满足 $W_{bi}=T_{bi}=0$，因为 $T$ 只降一级。因此 $WA_g$ 仍与 $T$ 一致。若 $h\in B_{Y'}$，$B_h$ 不降级，所以在所考察条目上 $B_hWA_g$ 等于 $B_hT$。$T$ 的像支撑在串基上，而 $B_h-I$ 在串基列中严格升次数。因此 $(B_h-I)T$ 的次数非负，得到正向。

反过来，设 $WA_g$ 和 $B_hWA_g$ 都在指定部分与 $T$ 一致。要验证 $h$ 的 Bessel 条件，对目标的非负级串基列 $k$ 按级数递减归纳。固定 $\lambda'(b)\le\lambda'(k)$，取 $m$ 为 $B_h-I$ 的第 $b$ 行。归纳已知 $m$ 在高于 $\lambda'(k)$ 的坐标上为零。按 L65，选出对应的源列 $a$，则 $(mWA_g)_a=m_kT_{ka}$。由于 $\lambda'(b)<\lambda(a)$，两个一致条件之差又给出 $(mWA_g)_a=0$。$T_{ka}$ 可逆，所以 $m_k=0$。这就验证了目标 Bessel 子群的每个所需条目。 [Lean 源码 · 用正级列的单位系数做递减归纳](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=79#L71) · [Bessel 作用稳定 $T$ 的负次数部分](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean#l28-gradinghasdegreege_zero_mul_stringmap_mul_sub)

### L81 Grading.hasDegreeGe_of_survives

设 $W$ 已在正级列的负次数部分与 $T$ 一致，且以 $d=\lambda'$ 通过相位检验。还须处理 $\lambda(a)\le0$、$\lambda'(b)<\lambda(a)$ 的条目。按目标行的级数 $\lambda'(b)$ 递增归纳。令 $k=b^\vee$，其级数为 $-\lambda'(b)>0$。由 L65 选源列 $i$，使 $\lambda(i)=1-\lambda'(b)$ 且 $T_{ki}$ 可逆。

对 L43 取 $v=e_i$，检验坐标为 $a^\vee$。因为 $\lambda'(b)<\lambda(a)$，有 $\lambda(i)\ge 2-\lambda(a)$。在 $\lambda'(p)\le-\lambda(a)$ 的行，$We_i$ 已由正级列的一致性计算，且唯一可能的非零行 $k$ 不在其中。第三个支撑条件只须检查 $\lambda'(p)\le-\lambda(i)=\lambda'(b)-1$。这些更低行的 $W_{pa}$ 由归纳等于 $T_{pa}=0$，因为 $T$ 的非零项恰降低一级。因此 L43 给出

$$
(T^\sharp T)_{a^\vee,i}=(W^\sharp W)_{a^\vee,i}.
$$

由伴随的反转公式及同一归纳假设，$W^\sharp$ 和 $T^\sharp$ 的第 $a^\vee$ 行在高于 $\lambda'(k)$ 的列均为零。对两边分别用 L65 提取列 $k$ 的系数，消去非零的 $T_{ki}$，得到 $(W^\sharp)_{a^\vee,k}=(T^\sharp)_{a^\vee,k}$。再沿反转公式还原，便得 $W_{ba}=T_{ba}$。归纳完成所有负次数条目的比较。 [Lean 源码 · 用相位检验、伴随反转和目标级数归纳补齐剩余列](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=87#L81)

### L92 Grading.exists_agreesWithT

设 $W$ 有理，且当目标权重全为零时通过相位检验。先证明它的正级列线性无关。若 $v$ 只支撑在正级且 $Wv=0$，取一个具有最小级数的非零坐标 $e_a$。用 L43 检验坐标 $e_{a+1}$，其级数是 $\lambda(e_a)-2$。第一个支撑条件由所取的最小级数保证，第二个由 $Wv=0$ 保证，第三个由目标权重为零且 $v$ 只在正级上非零保证。因此

$$
(T^\sharp T v)_{a+1}=(W^\sharp Wv)_{a+1}=0.
$$

$T^\sharp T$ 是移位矩阵，左边恰为 $v_a$ 乘以一个非零系数，矛盾。因此 $W$ 的正级列有左逆。$T$ 的正级列也有左逆，因为各列送到不同的目标串基且系数非零。 [Lean 源码 · 用最小级非零坐标和移位检验排除列关系](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=106#L92)

对于任意两个正级指标 $i,q$，在 L43 取 $v=e_i$、$k=q^\vee$。此时 $\lambda(k)\le-1$，而目标权重为零，三个支撑条件均成立。这比较了两个 Gram 算子在条目 $(q^\vee,i)$ 的值。乘以对应 $J$ 的配对系数，即比较 $T^*J'T$ 与 $W^*J'W$ 的 $(q,i)$ 条目。利用有理数域到阿代尔的单射，得到两组有理列标架的 Gram 相同。Witt 延拓给一个目标有理酉元，把 $W$ 的全部正级列送到 $T$ 的正级列。在阿代尔群中用 $\delta$ 表示此有理点，便有 $B_\delta W$ 与 $T$ 在所要求的部分一致。 [Lean 源码 · 比较正级列的 Gram 并应用有理 Witt 延拓](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=113#L107) · [有理 Witt 延拓](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l58-spacewitt)

[Lean 源码](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=113#L92)

## 常数项和 Fourier 投影

### L127 Space.mul_mem_ratMatrices

若 $g,h$ 都是各自空间的有理点，则 $A_g,B_h$ 的条目有理。与有理矩阵 $W$ 相乘后，$B_hWA_g$ 的每个条目仍为有理条目的有限和。 [Lean 源码 · 把矩阵相乘直接下推到数域](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=129#L127)

### L133 Space.ratParabolic

对目标权重 $d$，取有理群中矩阵次数至少为零的部分。即若 $d(b)<d(a)$，矩阵的 $(b,a)$ 项必须为零。这是块抛物子群在有理群中的原像。 [Lean 源码 · 用权重块抛物子群与有理点相交](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=134#L131)

### L140 Grading.constTerm

令 $L_d$ 为 $d(b)-\lambda(a)>0$ 的坐标所张成的矩阵空间。先对 datum $f$ 施加 $W$ 处的 Heisenberg 算子 $\varrho(W)$，再限制到 $L_d$ 的标架坐标并取模有理矩阵的均值。所得记作 $C_d(f;W)$。源码通过坐标投影从整个矩阵空间取得同一平均。 [Lean 源码 · 对正次数矩阵坐标求商平均](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=141#L138)

### L145 Grading.constTermAtT

对 Weil 平移 $\omega(g,h)f$，取目标权重 $d=\lambda'$ 并在 $T$ 处评价常数项，得到 $C_{\lambda'}(\omega(g,h)f;T)$。 [Lean 源码 · 将标准权重和标准矩阵代入常数项](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=145#L143)

### L149 Grading.unfoldStep

对给定的 $x$ 与源函数 $P$，定义目标函数

$$
P'_x(h)=\int_{[B_Y]}P(rx)\,C_{\lambda'}(\omega(rx,h)f;T)\,dr .
$$

积分使用源 Bessel 子群的有理商测度。 [Lean 源码 · 定义展开一步后的目标函数](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=150#L147)

### L155 有理矩阵商的可数性

有理矩阵的条目来自可数的数域，且矩阵只有有限多项，故矩阵集合可数。其对非负次数有理矩阵子群的商作为可数集合的满射像仍可数。 [Lean 源码 · 将矩阵的可数性传给加法商](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source#L155)

### L160 Grading.exists_splitting_constTerm

假设 $d(b^\vee)=-d(b)$。Hom 的 Gram 矩阵只配对 $(b,a)$ 和 $(b^\vee,a^\vee)$。后者的次数是前者的相反数，所以正次数坐标空间 $L_d$ 各向同性。取它的坐标包含矩阵 $k$，左逆由投影给出，故可用各向同性框架的分解定理，取得分解 $D$ 和剩余空间 $U$。记 Hom 的 Gram 矩阵为 $J_H$。$kk^*$ 选出正次数坐标，因此

$$
J_H^{-1}kk^*J_H=P_-,
$$

其中 $P_-$ 为负次数坐标的投影。因为乘以 $J_H$ 把某坐标移到配对的反转坐标，这一等式可逐项检查。最后按正次数坐标重写 L140 的平均，它等于分解 $D$ 的零项在原点的值，也就是 $\theta_U(D.\operatorname{zeroTerm}(\varrho(W)f))$。 [Lean 源码 · 用同一分解给出投影公式与常数项的零项表示](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=174#L160) · [分裂模型中零项的均值公式](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l556-spacesplittingzeroterm "从这组定义或引理的第一条中文小节开始")

### L176 Grading.constTerm_congr_rat

在正次数坐标 $r$ 评价 $\varrho(W)f$，等于对 $\varrho(r)\varrho(W)f$ 取 $\theta$。交换两个 Heisenberg 算子，得到因子 $\beta(r,W)^2$。由于 $W$ 有理，$\theta$ 在左侧的 $\varrho(W)$ 下不变。故 $C_d(f;W)$ 是 $\beta(r,W)^2 f(r)$ 沿正次数空间的平均，其中 $f(r)$ 通过 Hom 标架坐标评价。

若两个有理矩阵 $W,W'$ 的差次数非负，它与任意正次数 $r$ 的 Hom 配对为零，因为配对的两个坐标次数互为相反数。因而 $\beta(r,W)^2=\beta(r,W')^2$，对应常数项相同。 [Lean 源码 · 交换 Heisenberg 平移，去掉有理作用，再逐项比较相位](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=182#L176)

### L185 Grading.constTerm_eq_homBicharacter_mul

若 $Z=W-W'$ 的次数为正，$\varrho(Z)$ 沿所取各向同性框架作用，保持零项不变。又 $\varrho(Z)\varrho(W')=\beta(Z,W')\varrho(W)$，且 $\beta(Z,W')=\beta(W,W')$。在 L160 的零项表示中代入，得到

$$
C_d(f;W')=\beta(W,W')\,C_d(f;W).
$$

[Lean 源码 · 用正次数方向的零项不变性移出 Heisenberg 相位](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=189#L184)

### L191 Grading.hasSum_constTerm

用 L160 的分解 $D$，令 $l$ 是与 $k$ 配对的另一框架，满足 $k^*J_H l=I$。模非负次数有理矩阵的相等，等价于负次数投影 $P_-$ 相等。把有理矩阵 $W$ 写成坐标向量，取 $\xi=k^*J_H W$，则 $P_-(W-l\xi)=0$。反过来，$l\xi$ 与 $l\xi'$ 有同一投影时，左乘 $k^*J_H$ 得 $\xi=\xi'$。因此该商由 $l\xi$，$\xi\in E^{\dim L_d}$，无重复地参数化。

按 L176 替换代表，$C_d(f;l\xi)$ 就是分裂模型混合项 $f[\xi]$ 的 $\theta_U$ 值。混合项的 Fourier 反演给出总和为 $\theta(f)=f(0)$。同时存在与 $f$ 无关的常数 $M$，使 $\sum_\xi\|f[\xi]\|\le M\|f\|$。乘以 $\theta_U$ 的算子范数，便给出所需的绝对求和界。 [Lean 源码 · 由负次数投影识别商，再用混合项反演及范数求和](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=206#L191) · [混合项的绝对求和界](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le) · [对混合项的 Fourier 反演](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l604-spacesplittinghassum_theta_mixedterm)

### L208 Grading.tsum_constTerm_agreesWithT

设 $d(b)\le\max(0,\lambda'(b))$。令 $\mathcal I$ 为满足 $\lambda(a)>\max(0,\lambda'(b))$ 的位置 $(b,a)$。这些位置的 $d$ 次数为负，所以 $W$ 在它们的条目只依赖其商类。它们恰好是判断 $W$ 是否与 $T$ 一致所要检查的位置。

对反向矩阵 $Y:V'\to V$，只保留与 $\mathcal I$ 对应的 $Y_{ab}$。标准阿代尔矩阵 Fourier 正交性说明，对 $Y$ 取有理商均值后，$\psi_E(j\operatorname{tr}(Y(W-T)))$ 等于 $1$ 当 $W,T$ 在 $\mathcal I$ 上一致，否则等于 $0$。由 L191 的绝对求和，可对所有 $W$ 乘这些字符后再整体取均值。 [Lean 源码 · 选出用于检验一致性的 Fourier 频率](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=217#L208) · [有理矩阵与阿代尔矩阵的对偶](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l35-isdualfamily_ratmatrices)

令 $Z=Y^\sharp:V\to V'$。伴随反转坐标，使 $Z$ 的次数为正。Heisenberg 复合公式及 L185 给出

$$
C_d(\varrho(Z)f;W)=\beta(W,Z)^2 C_d(f;W)
=\psi_E(j\operatorname{tr}(YW)) C_d(f;W).
$$

对所有 $W$ 用 L191 求和，得到 $(\varrho(Y^\sharp)f)(0)$。再除以 $\psi_E(j\operatorname{tr}(YT))$ 并对 $Y$ 取均值，即为只在与 $T$ 一致的商类上求和的结果。右边由位置集合 $\mathcal I$ 决定，所以不同的允许权重给出同一均值。 [Lean 源码 · 识别 Fourier 加权和为 Heisenberg 平移后的原点评价](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=224#L217)

[Lean 源码](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=224#L208)

## 有理变换与幺幂相位

### L230 Grading.constTerm_mul

若 $\gamma$ 是源有理 Bessel 点、$\delta$ 在目标有理抛物子群内，或者 $\gamma$ 是源幺幂元且 $B_\delta-I$ 严格升 $d$ 次数，则

$$
C_d(\omega(\gamma g,\delta h)f;W)
=C_d(\omega(g,h)f;B_\delta^{-1}W A_\gamma).
$$

先证明 $\omega(\gamma,\delta)$ 保持零项的原点值。在有理情形，$\gamma$ 与 $\delta$ 及其逆均保持各自的次数过滤。因此它们诱导 Hom 正次数空间 $L_d$ 上的有理可逆线性变换。有理 Weil 作用与该矩阵换元相容，归一化 Haar 均值在 $L_d(\mathbb A)/L_d(E)$ 的这个自同构下保持。 [Lean 源码 · 对有理作用在正次数商上换元](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=244#L226)

在幺幂情形，$A_\gamma-I$ 和 $B_\delta-I$ 都严格升次数，取逆也有同样性质。因此 Hom 上的矩阵作用 $Z\mapsto B_\delta Z A_\gamma^{-1}$ 与恒等的差严格升次数。它在商空间 $L_d^\perp/L_d$ 上为恒等，在 $L_d$ 上的限制是单位上三角，行列式为 $1$。两边群元的行列式也为 $1$。抛物子群在分裂模型零项上的作用公式遂给出零项保持，因为剩余作用和所有行列式字符均平凡。

最后交换 $\varrho(W)$ 与 $\omega(\gamma,\delta)$。Weil 等变关系将平移矩阵改为 $B_\delta^{-1}WA_\gamma$，而此前得到的零项保持可以去掉外部的 $\omega(\gamma,\delta)$，即得上式。 [Lean 源码 · 用严格升次数得到零项平凡，并交换 Weil 和 Heisenberg 作用](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=252#L245) · [分裂模型中的矩阵共轭与行列式因子](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l51-kadelic_mulvec "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=252#L230)

### L254 Grading.IsGeneric.unipotent_mul_constTerm

设 $P$ 满足源的通用字符条件，且 $u$ 满足 L35 的两个次数条件。从 $T^\sharp T=S_Y$ 可知 $P(ux)=\beta(TA_u,T)P(x)$。对常数项用 L230，参数从 $W$ 改为 $WA_u$。因为 $WA_u-W$ 次数为正，L185 给出 $C_d(f;W)=\beta(WA_u,W)C_d(f;WA_u)$。把两式相乘，得到

$$
P(ux)C_d(\omega(ug,h)f;W)
=\frac{\beta(TA_u,T)}{\beta(WA_u,W)}
\,P(x)C_d(\omega(g,h)f;W).
$$

两种相位的比值在单位圆上，并且当 L35 的相等失败时，该比值不等于 $1$。 [Lean 源码 · 将通用字符与移位常数项的相位合并](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=261#L254)

### L265 Grading.constTermAtT_rat_mul

设 $\gamma,\delta$ 分别为源和目标的有理 Bessel 点。取 $d=\lambda'$，则 $\delta$ 在 L133 的有理抛物子群内。L230 把常数项的参数改为 $B_\delta^{-1}T A_\gamma$。它依然有理，并且它与 $T$ 的差次数非负。由 L176，常数项值保持。 [Lean 源码 · 用两侧有理 Bessel 元改换参数再比较商类](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=269#L265)

### L277 Grading.isGeneric_unfoldStep

假设源函数 $P$ 满足通用条件，且 $Y,Y'$ 使用同一常数 $c$。写 $P'_x$ 为 L149 的函数。把对 $r$ 的积分视为作用在 $\omega(1,h)f$ 上的线性泛函。对每个固定输入，被积函数关于源变量连续，并由 L265 和 $P$ 的有理不变性在源有理 Bessel 点下左不变。源商余紧，故对每个输入可积。对 Banach 空间上的有界算子族应用强积分引理，得到连续线性泛函。再与 $h\mapsto\omega(1,h)f$ 复合，得 $P'_x$ 连续。L265 在目标端也给出 $P'_x(\delta h)=P'_x(h)$，其中 $\delta$ 为目标有理 Bessel 点。 [有界算子族的强积分公式](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean 源码 · 在余紧源商上积分得到连续泛函并验证有理不变性](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=285#L271)

若 $\delta$ 是目标幺幂元，且 $B_\delta-I$ 至少升两级，则 $B_\delta^{-1}-I$ 也至少升两级。$T$ 降一级，所以 $B_\delta^{-1}T-T$ 次数为正。L230 与 L185 因而使每个被积项乘以 $\beta(T,B_\delta^{-1}T)$。因 $\delta$ 酉，且 $TT^\sharp=S_{Y'}$，此相位为

$$
\psi_E\!\left(\frac j2\operatorname{tr}(T^\sharp B_\delta T)\right)
=\psi_E\!\left(\frac j2\operatorname{tr}(S_{Y'}B_\delta)\right),
$$

这正是目标的通用字符。该因子可提出积分，故 $P'_x$ 满足目标的幺幂协变式。 [Lean 源码 · 将相位改写为目标移位矩阵的迹](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=290#L286)

[Lean 源码](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=290#L277)

## 绝对收敛、轨道消去与展开

### L300 有理 Bessel 群和抛物子群在矩阵商上的作用

有理点对 $(\gamma,\delta)$ 在矩阵商上的作用为 $[W]\mapsto[B_\delta W A_\gamma^{-1}]$。L127 给出有理性。两侧矩阵的次数非负，故将两个代表之差的非负次数条件保留下来。单位元给恒等，复合的左右矩阵分别按群乘法合并，因此定义群作用。 [Lean 源码 · 用次数乘法证明动作在有理商类上有定义](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=304#L300)

### L313 Grading.tsum_integral_eq_of_not_survives

设 $d$ 在反转下变号且 $d\le\max(0,\lambda')$。设 $P$ 通用，$y$ 连续且对目标有理群左不变。写

$$
k_w(h,r)=P(rx)\,C_d(\omega(rx,h)\Phi;w)\,y(h),
$$

其中 $w$ 为有理矩阵商类。由 L176，取哪个代表均得到同一核。L160 把常数项写成有界线性映射与强连续 Weil 作用的复合，因此每项连续。L230 和两个有理不变性给出

$$
k_{(\gamma,\delta)\cdot w}(\delta h,\gamma r)=k_w(h,r).
$$

同时，判断作用后是否与 $T$ 一致，只须在 L300 的矩阵代表上检查，因为 L208 的坐标集合不受非负次数差项改变。 [Lean 源码 · 证明核函数的连续性与对两个有理群的等变性](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=330#L313)

然后取得对 $r$ 一致的绝对求和界。用源有理 Bessel 点平移，把 $r$ 移到固定紧代表集；对任意目标有理抛物子群元素 $\delta$ 可同时把 $h$ 换成 $\delta h$。等变性只是用单射重排指定商类。紧集上 $\|P(rx)\omega(rx,1)\Phi\|$ 有统一界。把剩余的 $\omega(1,\delta h)$ 作为有界算子，再用 L191 的常数项绝对求和，得到常数 $M$，使任意子集 $S$ 满足

$$
\sum_{w\in S}|k_w(h,r)|\le M\,\|y(h)\omega(1,\delta h)\|_{\mathrm{op}}.
$$

固定 $h$ 并取 $\delta=1$，这个界在有限源 Bessel 商上可积，允许交换求和与积分。 [Lean 源码 · 通过紧代表、有界算子和常数项估计控制绝对和](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=336#L331)

设 $A\subseteq B$，差集 $B\setminus A$ 在源有理 Bessel 群下稳定，且每个差集商类均未通过 L35 的检验。把差集按该群的轨道分解。一个轨道的积分展开成代表 $w$ 的稳定子在源 Bessel 群中的商积分。未通过检验给出某个源幺幂元 $u$ 及一个不等于 $1$ 的单位相位。由 L254，该相位是 $r$ 被 $u$ 左乘时 $k_w(h,r)$ 的乘数。非平凡相位的商积分消去引理使稳定子商上的积分为零。因此每个差集轨道贡献为零，得到

$$
\sum_{w\in A}\int_{[B_Y]} k_w(h,r)\,dr
=\int_{[B_Y]}\sum_{w\in B} k_w(h,r)\,dr.
$$

[Lean 源码 · 按轨道展开，逐个利用不相等的幺幂相位消去](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=349#L337) · [稳定子商的轨道展开公式](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l132-integral_tsum_orbit) · [非平凡相位的商积分消去](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l169-integral_quotmeasure_eq_zero_of_twist)

[Lean 源码](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=349#L313)

### L359 Grading.integral_besselGroup_unfold

再设 $y$ 快速衰减。目标整体有理群记为 $\Gamma'$，有理 Bessel 子群记为 $\Gamma'_B$。对每个 $h$，高度估计可选 $\delta_h\in\Gamma'$，使 $\|\omega(1,\delta_h h)\|$ 至多按高度的固定次幂增长。快速衰减给出 $|y(h)|$ 乘此高度幂的一致上界。对 $d=0$，整个 $\Gamma'$ 都是 L133 的抛物子群，所以 L313 的界可以代入 $\delta_h$。于是绝对和在 $h,r$ 上一致有界。源 Bessel 商和目标有理商都具有有限测度，故原双重积分中的求和、换序和后续轨道展开满足绝对可积要求。 [Lean 源码 · 用有理平移的算子高度界和快速衰减控制目标积分](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=375#L359) · [Weil 核的有理平移高度界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height)

先用 $d=0$。令 $A_0$ 是与 $T$ 一致的商类集合，$D=\Gamma'\cdot A_0$。L92 保证每个通过相位检验的商类可被某个目标有理酉元送到 $A_0$，所以 $D$ 外的项都不能通过。$D$ 外在源有理 Bessel 作用下稳定，因为 L72 给出 $A_0$ 的源不变性，且两侧作用交换。用 L313 消去 $D$ 外的项。L191 把全体商类的和恢复为原 Theta 核，因此可在目标商 $\Gamma'\backslash G'$ 上改用 $D$ 中的求和。

对任一 $w\in A_0$，L72 说明 $\delta\cdot w\in A_0$ 恰当 $\delta\in\Gamma'_B$。所以 $A_0$ 是 $D$ 的一个块，保持这个块的群正是 $\Gamma'_B$。目标有理群作用下的块展开将 $\Gamma'\backslash G'$ 上对 $D$ 的和积分，改写为 $\Gamma'_B\backslash G'$ 上对 $A_0$ 的和积分，也给出这个新被积函数的可积性。 [Lean 源码 · 识别目标稳定块并应用块展开](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=380#L368) · [有理块的商积分展开](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l106-integral_tsum_block)

再用 $d=\lambda'$。L208 将对 $A_0$ 的常数项和，与这个新权重下对一致集合 $A_{\lambda'}$ 的和识别为同一个 Fourier 均值。对于 $A_{\lambda'}$ 中的商类，若它通过相位检验，L81 使 $W-T$ 的次数非负，故它就是 $[T]$。差集 $A_{\lambda'}\setminus\{[T]\}$ 在源有理 Bessel 群下稳定，因一致集合稳定且 $[T]$ 由标准映射的次数公式固定。再次用 L313，求和只剩 $T$ 处一项。源积分正是 $P'_x(h)y(h)$。由此得到

$$
\int_{[B_Y]}P(rx)
\left(\int_{\Gamma'\backslash G'}\!
\theta(\omega(rx,h)\Phi)\,y(h)\,dh\right)dr
=\int_{\Gamma'_B\backslash G'} P'_x(h)y(h)\,dh.
$$

[Lean 源码 · 在两个权重下比较 Fourier 均值并消去除 $T$ 外的项](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=390#L376)

[Lean 源码](/?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean&view=source&end=390#L359)
