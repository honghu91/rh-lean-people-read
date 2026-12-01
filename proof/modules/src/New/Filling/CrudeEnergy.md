# 字符抵消、退化框架与二阶矩的误差

令 $F=(e_0,\ldots,e_{o-1},z)$，$Z(\gamma)=F^*J\gamma F$。记 $\mathfrak g(\gamma)$ 为框架判别量，$\nu$ 为幺幂共体积，$\tau=b^{kf/4}$。一个项集稳定，指它在有理幺幂子群的两侧作用下不变。下面先找出确切抵消的项，再用层与链接整理剩余项的平方和。 [字符相容、正常形和层](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l56-hascommonflagvector "从这组定义或引理的第一条中文小节开始")

振幅的平方和可拆成链接块，并用 Schur 积分控制各块的振幅。 [数学证明 · 截断误差、顶层质量与 Schur 不等式](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean)

对不同链接的配对，整提升把交链接的余维转化为层素数的衰减因子。 [数学证明 · 链接格的判别式与配对估计](/proof/notes?file=src%2FNew%2FFilling%2FLinkPairing.lean)

余下的加权计数和单个链接块的振幅可以分别追到格指数、实位体积权和开胞腔积分。 [数学证明 · 链接块的计数与振幅](/proof/notes?file=src%2FNew%2FFilling%2FBlockBound.lean)

字符不相容时，稳定子商积分的消失可继续追到商空间的平均公式。 [数学证明 · 商积分的非平凡相位抵消](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l169-integral_quotmeasure_eq_zero_of_twist)

## 字符不相容的项消失

### L24 Filling.amplitudeSum_eq_zero_of_not_charsAgree

固定类与剩余矩阵 $(c,s,c')$。令 $U=\mathcal U_c(g)$、$U'=\mathcal U_{c'}(g)$。在 $U$ 对左陪集 $\gamma U'$ 的作用中，每个轨道选一个代表陪集。对左陪集 $x$，记其 $U$ 稳定子为 $H_x$，取它在无穷位的计数截断 $\chi_x$。给项 $\gamma$ 与点 $y$ 新权

$$
\mathbf1_{\{\gamma U'\ \text{为所选代表陪集}\}}
\ \beta_{c'}(\gamma_\infty^{-1})\,\chi_{\gamma U'}(y).
$$

沿 $(u,u')$ 作用后的项 $u\gamma(u')^{-1}$ 求和。对每个固定 $u$，右截断的参数为 $(u')_\infty\gamma_\infty^{-1}u_\infty^{-1}$，所以对 $u'$ 的和为一。剩下符合代表条件的 $u$ 组成一个稳定子陪集，对这些 $u$ 求和也等于一，因为左截断 $\chi_x$ 已归一化。故新权满足换权引理，振幅和保持。 [数学证明 · 稳定子计数截断的存在](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l343-fillingexists_cutoff_classunip) · [数学证明 · 保持轨道和的换权](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l119-hassum_amplitudesum_change_of_weight) · [Lean 源码 · 选代表、稳定子并检验归一化](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=36#L24)

对保留的 $\gamma$，其 Bessel 核在 $H_{\gamma U'}$ 的左作用下不变。确实，$u$ 在该稳定子中时，$u\gamma=\gamma u'$ 且 $u'\in U'$，两边的类层字符均为一。新权中的 $\chi_{\gamma U'}$ 将 $y$ 积分变成稳定子商空间的积分。若 $\gamma$ 不满足字符相容，另有有理幺幂元 $v,v'$ 满足 $v\gamma=\gamma v'$，但两者有限字符值不同。此时 $y$ 左乘 $v$，Bessel 核乘一个模为一且不等于一的标量。商积分的扭转消失引理说明该积分为零。对每项都如此，所以整个振幅和为零。 [引用引理 · 离散子群商积分的扭转消失](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l169-integral_quotmeasure_eq_zero_of_twist) · [Lean 源码 · 对每个稳定子商应用消失引理](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=41#L37)

[Lean 源码](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=41#L24)

## 相容字符强制共有向量沿旗上升

### L46 Filling.hasCommonFlagVector_of_le

假设 $\gamma$ 字符相容，且共有向量 $Fx=\gamma Fy$ 在指标 $a$ 的系数分别为 $c,c'$，高于 $a$ 的系数均为零。欲把这一共有关系推进到 $a+1$，将系数后移一位，记 $Dx=(0,x_0,\ldots,x_{o-1})$、$Dy=(0,y_0,\ldots,y_{o-1})$。取一条有理线性形式 $l$，消灭 $F$ 和 $\gamma F$ 各自的前 $a+1$ 列。 [Lean 源码 · 用移位系数及共同消灭子准备提升](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=53#L43)

分别以 $Fx,l$ 和 $Fy,l\gamma$ 构造 Eichler 幺幂元。两组数据由 $\gamma$ 互相搬移，且 $\gamma$ 保持 Hermitian 形式，所以得到的元满足 $u\gamma=\gamma u'$。对任意有理 $t$，将 Eichler 参数取为 $-g\varpi t$。简单根和公式及字符相容给出 $\psi_f(t\,lF Dx)=\psi_f(t\,l\gamma F Dy)$。由于 $E$ 在有限阿代尔中稠密，字符连续且配对非退化，得到 $lF Dx=l\gamma F Dy$。 [数学证明 · Eichler 幺幂元的简单根和](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l165-exists_mem_besselu_eq_eichlermap) · [Lean 源码 · 用字符相容和密度推出线性等式](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=61#L50)

由于等式对所有消灭前列的 $l$ 成立，消灭子引理允许修改移位系数的前 $a+1$ 项，使两边向量相等。第 $a+1$ 项仍是 $c,c'$，更高系数仍为零。逐次提升即可得到每个后续指标的共有向量。到最高指标 $o$ 时，两边自配对分别是 $-Nc\bar c$ 和 $-Nc'\bar c'$，酉性给出 $c\bar c=c'\bar c'$。 [引用引理 · 由线性形式的等式恢复共有向量](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l37-exists_mulvec_eq_of_annihilator) · [Lean 源码 · 推进到最高指标并比较自配对](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=53#L46)

[Lean 源码](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=61#L46)

### L67 Filling.CharsAgree.exists_hasLevel

当 $\mathfrak g(\gamma)=0$ 且字符相容时，取使 $\gamma$ 具有正常形的最小 $j$。总可取 $j=o+1$，因为后续框架指标为空。先证明若共有关系 $Fx=\gamma Fy$ 中 $y$ 在指标 $\ge j$ 都为零，则 $x=y=0$。否则取两边系数最高的非零指标 $a$。上一条给出两侧第 $a$ 项的范数相等，故它们都非零且 $a<j$。用右系数归一化后，两侧首系数是范数一的 $c$ 和 $1$。提升引理给出这一对首系数的所有更高共有向量，所以 $\gamma$ 已有正常形 $a$，与最小性矛盾。 [Lean 源码 · 从最高非零系数和最小正常形排除零尾共有向量](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=72#L67)

设 $P_j(Z)$ 为由单位行补齐的前导块。若 $P_j(Z)y=0$，则 $y$ 在指标 $\ge j$ 为零，且 $Zy$ 的前 $j$ 项为零。若 $j\le o$，对 $\gamma^{-1}$ 使用正常形，能任意指定向量 $x$ 在指标 $\ge j$ 的系数并取得 $Fx=\gamma Fy'$。对这个关系与框架配对，$Z^*x$ 只有末坐标可能非零。因为 $y_o=0$，有 $x^*Zy=0$。可任意指定高位系数迫使 $Zy$ 的其余项也为零。若 $j=o+1$，$Zy=0$ 已由前 $j$ 项为零得到。于是对 $\gamma Fy$ 用中间部分的范数恒等式，因其框架配对全零，它本身在框架跨度内。第一步遂给出 $y=0$。故 $P_j(Z)$ 可逆，$D_j(Z)\ne0$。 [数学证明 · 正常形可指定共有向量的尾坐标](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l38-fillingexists_frameimage_eq_of_isnormalform) · [数学证明 · 框架配对控制中间坐标](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l215-fillingnorm_sq_middle_part_eq) · [Lean 源码 · 证明补齐前导块无核](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=82#L76)

若 $j=o+1$，取 $y=\operatorname{adj}(Z)e_o$，有 $Zy=D_{o+1}e_o$、$y_o=D_o$。因为 $\mathfrak g=0$，中间部分的范数恒等式再次说明 $\gamma Fy$ 在框架跨度内。这时第一步的零尾条件为空，故 $y=0$，从而 $D_{o+1}=0$，矛盾。故 $j\le o$。正常形、非零子式和判别量为零正好满足层 $j$ 的条件。 [Lean 源码 · 用伴随矩阵末列排除最高层](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=76#L73)

[Lean 源码](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=82#L67)

## 二阶矩中的不同链接与退化项

### L108 Filling.energy_le_of_level_pairs

设稳定项集 $T$ 的每个项都有同一层 $j$，且保留链接集 $R$ 的截断链接能量至多 $w\nu^2$。所有参与的剩余矩阵都具有固定向量范数积至少 $X$，其中 $X\ge1$。用 $C$ 表示误差容量，满足 $D_1\le C$，零级正常形出现时 $\tau^{20}D_1\le C$，最高层有遗漏链接时 $\tau^{12}D/X^k\le C$。以下证明总截断能量至多 $w+C/(b^{30}4^{n-j})$。 [Lean 源码 · 层、范数积及误差容量的前提](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=111#L94)

将每个类和剩余矩阵的振幅绝对收敛地按链接重编。把范数的平方界为各链接范数两两相乘的和。对角线上保留链接的部分已经由 $w\nu^2$ 控制。其余配对，用每个链接振幅的上界，展开成同一 $(c,s,c')$ 内相容且在框架固定双陪集中的近项代表对 $(\gamma,\gamma')$。每对代表的剩余矩阵与链接都由它们自身决定，因此可将这些非负项扩大到全部同类代表对求和。 [引用引理 · 链接振幅由近项代表的大小量控制](/proof/notes?file=src%2FNew%2FFilling%2FBlockBound.lean#l368-fillingenorm_amplitudesum_le_classsize) · [Lean 源码 · 展开同链接主项与剩余配对](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=129#L112)

令 $V$ 为两项的共同链接投影，$d$ 为对应子格判别式，$i=k-\dim_E V$。记 $I_\gamma$ 为框架值指数、$J_\gamma$ 为饱和指数，$P_\gamma=dI_\gamma J_\gamma$，$G_\gamma$ 为类大小量所用的尺度 $\mathrm{classGauge}$。链接配对引理给出交链接的余维 $h$，使 $i\le h+(j-o)_+$，且

$$
P_\gamma P_{\gamma'}(X')^2
\le (2/g)^{2hf}G_\gamma G_{\gamma'},\qquad
X'=\begin{cases}X,&j=o+1,\ h=0,\\1,&\text{其他情形}.\end{cases}
$$

各指数至少一，且 $X'\ge1$、$g\ge2$，因此 $G_\gamma G_{\gamma'}\ge d^2$。若 $h=0$，两项链接相同。 [引用引理 · 配对不变量与共同链接余维](/proof/notes?file=src%2FNew%2FFilling%2FLinkPairing.lean#l284-fillingpairinvariant_mul_le) · [Lean 源码 · 取得配对界和指数下界](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=134#L130)

令 $D_j=D$ 当 $j=o+1$，否则 $D_j=\tau^{13-32j}D_1$。将两个振幅上界相乘，并除以归一化的 $\nu^2$，得到

$$
\frac{\tau^4D_j}{M_0 g^{2\min(j,o)kf}(G_\gamma G_{\gamma'})^{(k+1)/2}} .
$$

把分母中 $(G_\gamma G_{\gamma'})^{k/2}$ 用配对界替换，剩余平方根用 $d$ 替换。将所得式与两个方向权重的几何平均比较，后者的分母为 $M_i g^{2\min(j,o)kf} d(P_\gamma P_{\gamma'})^{k/2}$，其中 $M_i/M_0=(2\tau^2)^i$。于是需控制的公共倍数至多

$$
\frac{\tau^4D_j(2\tau^2)^{(j-o)_+}\,\mathrm{codimFactor}^{h}}{(X')^{k}},
\qquad \mathrm{codimFactor}=2\tau^2(b/g)^{kf}.
$$

此处用 $i\le h+(j-o)_+$ 与 $2/g\le b/g$。 [Lean 源码 · 展开权重并将判别式因子移入分母](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=155#L134)

最高层且 $h=0$ 时，因这对项未计入保留对角线，其相同链接必被遗漏，故倍数 $\le2\tau^6D/X^k\le C/\tau^3$。最高层且 $h>0$ 时，用 $\mathrm{codimFactor}\le1$ 与 $\tau^{18}\mathrm{codimFactor}D\le D_1$，得倍数至多 $2\tau^{-12}D_1\le C/\tau^3$。低层 $j\ge1$ 时，$\tau^{17-32j}D_1\le C/\tau^3$。在 $j=0$，容量假设 $\tau^{20}D_1\le C$ 给出同样的界。 [Lean 源码 · 分最高层、不同链接及低层检查误差容量](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=145#L136)

两个方向权重的几何平均至多它们的和。两方向各自的总和都至多 $2\tau^2$，故遗漏或不同链接的能量至多 $4C/\tau$。又 $\tau\ge b^{n-j+31}$，$b\ge4$，所以 $4C/\tau\le C/(b^{30}4^{n-j})$。加回保留链接的主项 $w$ 完成证明。 [引用引理 · 代表对的权重总和](/proof/notes?file=src%2FNew%2FFilling%2FBlockBound.lean#l232-fillingsum_pairweight_le) · [Lean 源码 · 求和并比较尾部尺度的幂](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=160#L156)

[Lean 源码](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=160#L108)

### L166 Filling.energy_le_of_level_lt

若全部字符相容项的层都低于 $l\le n$，对 $l$ 归纳。$l=0$ 时没有字符相容项，所以振幅和为零。由 $l$ 到 $l+1$，把项集分成层 $l$ 与其余。前一部分可取保留链接集为空，因 $l$ 尚未达到最高层，用上一结论取得能量上界 $C/(b^{30}4^{n-l})$。后一部分由归纳假设有相同上界。用 $\|A+B\|^2\le2\|A\|^2+2\|B\|^2$ 合并，得到 $C/(b^{30}4^{n-(l+1)})$。层条件在两侧幺幂作用下保持，所以两个项集都可应用相应估计。 [Lean 源码 · 利用层的稳定性归纳](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=172#L163)

### L180 Filling.energy_le_of_linkEnergy_le

将截断项按 $\mathfrak g(\gamma)\ne0$ 与 $\mathfrak g(\gamma)=0$ 分开。第一组全在最高层，用保留链接的界得能量至多 $w+b^{-30}C$。在第二组，相容字符的项必有低层，所以其能量至多 $b^{-30}C$。完整 Bessel 核与截断核之差的能量也至多 $b^{-30}D_1\le b^{-30}C$。 [引用引理 · 完整与截断振幅之差的能量](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean#l43-fillingenergy_sub_cut_le) · [Lean 源码 · 分离最高层、退化与截断误差](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=191#L180)

设 $\epsilon=b^{-4}$。先合并截断的两个组成，再加上截断误差。两次使用 $\|A+B\|^2\le(1+\epsilon)\|A\|^2+(1+\epsilon^{-1})\|B\|^2$，保留链接的主项得到系数 $(1+\epsilon)^2$。其余各项的系数之和至多 $4+6b^4$，乘 $b^{-30}C$ 后至多 $b^{-12}C$。所以全能量至多 $(1+b^{-4})^2 w+b^{-12}C$。 [Lean 源码 · 两次合并平方范数并吸收误差](/?file=src%2FNew%2FFilling%2FCrudeEnergy.lean&view=source&end=189#L184)
