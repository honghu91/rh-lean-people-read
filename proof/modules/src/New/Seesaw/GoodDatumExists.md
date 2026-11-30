# 从配对的常数项构造可容许提升数据

将 $m=2(\varrho+1)$ 次提升按相邻两次分组。每组先对 $Y_{2i},Y_{2i+1},Y_{2i+2}$ 的有限数据取常数项，再得到 $X_{2i},X_{2i+1},X_{2i+2}$ 上的配对数据。记 $K_*=g^{f n_m^2}$ 为截断界，$q=\prod_{w\in Q}q_w$ 为扭转层，$\mathcal P_N$ 为 $\pi$ 的选定位点集，并写 $X=\log x$、$B=\log b$。这里的合适数据是一个有限系数族，它控制整个正定提升链的支撑、整性、大小和层作用下的不变性。 [配对求值及截断界](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l206-datapairevaly "从这组定义或引理的第一条中文小节开始") · [合适数据的定义](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l275-dataisgooddatum)

通用求值从分裂位点的秩一矩阵构造邻格，再把其平移和传到配对的有限常数项。 [数学证明 · 邻格构造及其平移和](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l81-exists_isadmissibleeval_std) · [数学证明 · 把标准邻格传到真实配对](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l167-isadmissibleeval_fineval)

## 配对求值的整性条件

### L21 Data.isAdmissibleEval_pairEvalY

置 $\beta=\bar\pi_G$，令 $\gamma$ 为生成其有限局部理想的 idèle，$\delta=\gamma/\bar\gamma$。写 $a=\alpha/\bar\gamma$ 及 $A=a/\bar a$，其中 $\alpha$ 来自 Weil 数据。于是

$$
\delta\bar\delta=1,\qquad (\bar\alpha/\alpha)A=\delta.
$$

$\gamma$ 和 $\bar\gamma$ 在 $N$ 上方均为 $1$，因为其支撑在两颗辅助素数 $g_i$ 上；$\beta$ 在这些位点也为单位。因此 $\delta=1$ 于 $N$ 上方。$N=\pi\bar\pi$ 的分裂层条件由 $\pi$ 的赋值给出。对 $i<\varrho$ 取所有坐标的权修正 $\kappa=1$。对 $i=\varrho$，只给末端右块的新增坐标乘 $\delta$。在该坐标，$\bar\beta\delta$ 的赋值与 $\beta$ 相同，因为 $\gamma$ 与 $\beta$ 逐位点赋值相同。因此修正所需的 $\bar\beta\kappa$ 与左右相应的 $\beta\kappa$ 或 $\bar\beta\kappa$ 均整。 [生成 idèle、格尺度与分裂层](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l54-datachosenidele "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 选择 $\delta,\kappa$ 并验证层处的单位性](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=32#L21)

将取常数项的通用求值引理用于这两类配对。它要求零次部分的嵌入保留左右坐标的权赋值，以及校验邻格向量经嵌入后属于各自的格。中间配对把两个原来的次数零块分别送回原侧，权赋值相同。末端配对另把新增的右坐标送到左侧的旧中间向量，右权在此由 $\bar\beta\delta$ 给出，赋值正好等于左权 $\beta$。这验证了权条件。 [引用引理 · 配对求值的权与格前提](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l167-isadmissibleeval_fineval) · [中间和末端的零次块嵌入](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l237-middlepair "从这组定义或引理的第一条中文小节开始")

对邻格向量，记两个特殊坐标为 $x_e,x_{e''}$，并令 $c$ 为其相应的参数、$\epsilon$ 为满足 $\bar\epsilon\epsilon=-1$ 的有限整单位。前提给出 $\delta c=c$、$\bar\pi x$ 整、两个特殊坐标之外的坐标皆整，以及

$$
r_L=c-\pi^{-1}x_e\in\widehat{\mathcal O}_E,\qquad
r_R=\bar\epsilon c-\pi^{-1}x_{e''}\in\widehat{\mathcal O}_E .
$$

设 $u_L=A^{\varrho-i+1}$、$u_R=A^{\varrho-i}$ 是左右奇长弦的格尺度，而中间格的尺度也是 $u_L$。求值引理中的左侧额外因子为 $\eta^{-1}$，其中 $\eta A=\bar\epsilon\delta$。对中间配对，双曲平面中的向量 $z+z''$ 将附加坐标分到两侧。左侧在除去 $\eta$ 后的中间分量是 $u_L c$，右侧的中间分量是 $\eta u_L c=u_R\bar\epsilon c$。分别写成

$$
u_L(\pi^{-1}x_e+r_L),\qquad
u_R(\pi^{-1}x_{e''}+r_R).
$$

奇长弦的格基正允许这种中间分量，同时要求末坐标乘 $\bar\pi$ 后整，其他次数零坐标整。由格基引理，两侧都属于指定格。 [邻格向量的条件](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l60-isneighbourvector) · [引用引理 · 从奇长弦的格基读出整性](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l32-inv_xfin_mulvec_mem_of_spanslattice) · [Lean 源码 · 中间配对的两侧整性](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=34#L29)

末端配对的右侧无弦且取标准格。右块的新增坐标经 $z/\pi$ 送到左侧，乘权修正 $\delta$，再乘左侧因子 $\eta^{-1}$。由 $\eta^{-1}\delta=-\epsilon A$，所得左中间分量是 $-A\epsilon\pi^{-1}x_{e''}$。这可写为

$$
A\bigl(\pi^{-1}x_e+r_L+\epsilon r_R\bigr),
$$

因为 $\epsilon\bar\epsilon=-1$。$r_L+\epsilon r_R$ 整，故仍由奇长弦的格基引理得到左侧整性。余下右坐标都是原向量中已经整的坐标。各项前提都成立，所以通用引理给出 $\operatorname{pairEvalY}(i)$ 的可容许性。 [范数为 $-1$ 的整单位](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l180-weilnormnegone "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用 $r_L+\epsilon r_R$ 验证末端的邻格条件](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=38#L34)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=38#L21)

## 在张量链上控制分母与大小

### L43 Data.exists_isAdmissibleComb_reducedVacuum

设每个移动点 $y_j$ 在 $q$ 外整可逆。每条 $Y$ 边的有限数据由剩余环中块包含矩阵的指示函数和真空构成。指示函数系数为 $0$ 或 $1$，绝对值和为 $1$。其模数理想是 $(\beta)$ 与扭转位点的乘积，且 $q$ 属于扭转位点的理想乘积，所以 $\beta q$ 属于此模数理想。对指示函数作有限 Fourier 展开，得到以 $\pi_G$ 缩放后在 $q$ 外整的平移，分母参数为 $\mathrm N(\beta)^{|Y_k||Y_{k+1}|}$。因为 $\mathrm N(\beta)=g^f$ 且 $\dim Y_j\le n_m$，该分母整除 $K_*$。 [边数据使用块包含指标函数](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l30-datalevely "从这组定义或引理的第一条中文小节开始") · [数学证明 · 模数 Fourier 展开控制分母](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean#l19-isadmissiblecomb_name) · [Lean 源码 · 将 Fourier 展开用于移动前的边数据](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=56#L49)

接着施加移动点诱导的 Weil 作用。Hom 空间上的移动在 $q$ 外整，因而把 $x+\widehat{\mathcal O}_E^n$ 继续送到权平移集合中。平移真空的有限平均系数为 $\Delta_f(g)/|\Delta_f(g)|^2=1/\overline{\Delta_f(g)}$。在与 $q$ 互素的素数上，乘子及逆矩阵的乘子均为局部单位，所以这一步分母参数可以取 $1$。扭转作用附带的行列式特征标也为局部单位。若 $Q=\varnothing$，移动矩阵处处整，乘子为 $1$；行列式特征标在每个复共轭下模为 $1$。所以在此情形下大小界仍为 $1$。 [数学证明 · 真空移动的可容许平均](/proof/notes?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean#l12-isadmissiblecomb_weil_vacelem) · [数学证明 · 局部整处的乘子和行列式特征标](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAway.lean) · [Lean 源码 · 验证移动和特征标不增加层外分母](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=66#L55)

对相邻两条边用双线性配对，分母参数相乘，整性控制在左右权之间分别用共轭相换，出现的相位是有限阶元，因而大小保持为 $1$。然后用已证明的配对求值可容许性。该求值的分母也是 $g^f$ 的幂，指数是配对零次块行数与中间块列数的乘积，至多 $2n_m^2$，故整除 $K_*^2$。所以从两条边到求值结果，每个配对可用分母参数 $K_*^4$。在求值的输出中，把普通真空换为整缩放真空只需调整每组的固定标量，因为缩放是 $\kappa_0$ 的非零次幂因子。将各组固定标量相乘得到 $C$，只依赖原数据。 [数学证明 · 组合的双线性与张量规则](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l56-isadmissiblecombmap_bilinear) · [Lean 源码 · 配对、相位、求值分母和缩放](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=82#L67)

最后将 $\varrho+1$ 组张量相乘。分母参数为 $K_*^{4(\varrho+1)}=K_*^{2m}$，平移组成同一组可容许的元组 $t$，而每个生成元是 $C\,\mathrm{reducedVacuum}(t)$。当 $Q=\varnothing$ 时大小上界是 $1^{\varrho+1}=1$。 [数学证明 · 张量链的分母与大小乘法](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l71-isadmissiblecombpure) · [Lean 源码 · 将配对的结果张量化](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=70#L67)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=82#L43)

### L84 Data.projOnFinPart_pairTranslates

对 $q$ 可容许的 $t$，$q$ 与 $N$ 互素，且 $\pi_G$ 在 $N$ 上方是单位，所以每个 $t_j$ 在 $\mathcal P_N$ 与其共轭位点上整。配对数据 $\operatorname{pairTranslates}$ 是把两个真空按最后一列的 $-y/N$ 和最后一行的 $-\bar y/N$ 分别平移后求和，$y$ 遍历 $\mathcal P_N$ 的剩余类向量。施加两侧真空投影时，一个求和项能保留的条件是新平移仍在这些位点整。原平移已经整，而 $N$ 在层处为一次均匀化元，所以等价于 $y$ 的每个剩余类为零。故只留下 $y=0$ 项，正是原来两个 $\mathrm{translateDatum}$ 的纯张量。 [数学证明 · $N$ 上方整性与真空投影](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l294-dataprojon_translatedatum) · [Lean 源码 · 在分裂平方自由层上，投影只保留零剩余类](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=97#L84)

### L101 Data.isAdmissibleComb_reducedVacuum

对已在 $q$ 外可容许的 $t$，展开每组的 $\operatorname{pairTranslates}$。它有 $N^{|\mathcal P_N|\,n_{2i+1}}\le N^{f n_m}$ 项，因为 $\mathcal P_N$ 有 $f$ 个位点。将单独的平移与原来的平移合并，只产生有限阶相位。新增平移在 $N$ 外无支撑，所以新的所有平移在 $qN$ 外仍满足原来的权整性条件。各项经清分母仍整，分母参数可取 $1$；每个复共轭下相位的模为 $1$，故每组大小参数可取 $N^{f n_m}$。张量化后得到新的纯张量有限组合，支撑在对 $qN$ 可容许的平移元组上，大小上界为 $N^{f n_m(\varrho+1)}$。 [末坐标的剩余类平移定义](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l345-translatesum) · [Lean 源码 · 控制每组项数和支撑，再取张量积](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=113#L99)

### L121 Data.exists_isGoodDatum_of_invariant

设 $w$ 是 $\mathrm{reducedVacuum}(t)$ 的一个组合，分母参数 $1$、大小上界 $K_*^{2m}K_*^{2\varrho+2}=K_*^{3m}$，且在列层各项的配对作用下固定。用上一条逐项展开，得到纯张量平移的系数族 $\Psi$。支撑在对 $qN$ 可容许的元组上，系数仍在 $q$ 外整。若 $Q=\varnothing$，大小上界至多

$$
K_*^{3m}N^{f n_m(\varrho+1)}.
$$

它的对数至多 $66m f n_m^2 B+15 f n_m m^2 B$，其中用到 $\log g\le22B$、$\log N\le30mB$。再用 $B\le e^{X/100}$、$f\le e^{12X}$、$n_m\le e^{6X}$、$m\le2e^{X/2}$，以及 $X$ 的尺度下界，得到对数小于 $x^{60}$，满足合适数据的大小条件。 [数学证明 · 秩、无穷位与辅助素数的尺度](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean) · [数学证明 · 层素数的对数上界](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l161-datalog_n_mem_icc) · [Lean 源码 · 展开 $w$ 并验证系数条件](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=130#L117)

因为把未配对的纯张量按相邻两项配对是线性的，且分组后的作用正是两个连续核的张量作用，$w$ 的不变性传给 $\Psi$ 的共同不变性。对层 $N$ 的相容条件，在每组先施加两个投影，再施加 $\tau_N$。由零剩余类结论，这个复合固定原来每个 $\mathrm{reducedVacuum}(t)$，从而固定 $w$。最后对 $w$ 的表达式使用提升链对张量数据的线性性，得到由 $\Psi$ 表示的正定链与对 $w$ 直接作配对提升的结果相同，也得到定义中所需的层 $N$ 恒等式。 [共同不变性的定义](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l300-isjointlyinvariant) · [Lean 源码 · 将不变性和投影恒等式传给最终提升链](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=136#L130)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FGoodDatumExists.lean&view=source&end=136#L121)
