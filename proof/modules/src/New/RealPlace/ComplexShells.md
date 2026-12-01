# 复数位的壳层求和与频率衰减

记 $n=\varrho+1$、$k=|\kappa|$、$V_a=\operatorname{vol}U(a)$、$\Theta=\operatorname{bandConst}$。在复数位，$\operatorname{md}(z)=|z|^2$，Plancherel 常数为 $\pi^2$。

### L18 IsCutBessel

将一个完整的 Bessel 函数 $F_0$ 及其截断 $F$ 的条件，与复数位的数值条件合在一起。前者包括支撑、平方积分和截断误差，后者规定 $\rho,b,s$ 的关系及其下界。 [Bessel 截断对的条件](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l85-iscutpair) · [复数位数值条件](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l18-realplacesizes) · [Lean 源码 · 合并两组假设](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=18#L16)

### L26 IsCutBessel.formConst

设 $\lambda$ 为复数位全层测度与原 Haar 测度的比例，$I$ 为 Bessel 函数的坐标指标集。用常数 $(V_k/V_r)/(\lambda|I|)^2$ 乘局部形式。 [Lean 源码 · 配对形式的归一化常数](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=26#L24)

### L28 IsCutBessel.isCut_complexLevel

截断函数 $F$ 的 Bessel 变换律与复数位的 $g_0=1$ 相符。若 $F(x)\ne0$，截断对条件给 Bessel 大小至多 $b^{6n+2}=\rho$。于是存在 $u\in\mathcal U$ 使 $ux$ 的算子范数至多 $\rho$，也就是 $ux$ 在复数位的盒内。 [Bessel 大小给出范数受控的代表](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l38-exists_norm_le_of_besselsize_le) · [Lean 源码 · 由 Bessel 大小取得盒内代表](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=30#L28)

### L32 IsCutBessel.volumeExponent_eq

复数位的正交归一坐标个数为 $k-1$，附加双曲对数 $m=0$。故体积指数为 $(k-1)-(3n+1)=s$，这里使用 $k=s+3n+2$。 [Lean 源码 · 代入复数位的坐标个数](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=33#L32)

### L38 IsCutBessel.exists_gauge_isHead

令 $P_l=\prod_{a<l}p_a$、$Q_l=\prod_{a<l}q_a$。从尺度 $\rho$ 开始，依次取当前 $L$ 与 $|P_l|^{-1},|Q_l|^{-1}$ 的最大值，其中 $1\le l\le j$。最终两组部分乘积的逆都属于 $B_1$，空乘积的逆也属于 $B_1$，故两组单位序列都满足长度为 $j$ 的头部条件。 [Lean 源码 · 逐项增大尺度以容纳两个头](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=48#L38)

若所有 $|P_l|,|Q_l|\le R$ 且 $R\ge\rho$，则每次加入的倒数 $z$ 满足 $z\ge R^{-1}$。记 $\ell_K(z)=z^K\min(1,z)^6$。有

$$
\max(L,z)^K\le L^K R^{K+6}\ell_K(z).
$$

当 $z\le1$ 时，左边为 $L^K$ 且 $R^{K+6}z^{K+6}\ge1$。当 $z\ge1$ 时，右边同时控制 $L^K$ 与 $z^K$。初始 $\rho^K\le R^{K+6}$，再乘两组共 $2j$ 个因子，即得 $L^K\le R^{(K+6)(2j+1)}h_K(p)h_K(q)$，其中 $h_K$ 是各连续积的阻尼权乘积。 [头部权的定义](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l72-headweight) · [Lean 源码 · 最大值估计与乘积归纳](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=48#L41)

### L56 IsCutBessel.formConst_mul_lintegral_le

设 $j\le\varrho$，$I$ 非空，$p,q$ 都满足尺度 $L\ge\rho$ 的头部条件。设 $W$ 为同频率 Bessel 函数，且在第 $j$ 层近点之外为零，商空间上的平方范数满足 $\|W\|_2^2\le\epsilon^2|I|$，其中 $\epsilon\ge0$。取 $t\ge1$，设 $f\ge0$ 不超过配对上界形式。记 $\mathcal D_j$ 为该尺度下的自范数乘积。若 $t>1$，再假设 $f^2\le (\pi^k\rho^{24k}/t^s)^2\mathcal D_j$。取 [自范数乘积的定义](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l80-gaugeselfnormproduct)

$$
T_i=tL^{11ni},\qquad
X_i=\{x:\max_{a,b}|(x-I)_{ab}|\le T_{i+1}^{99n}\}.
$$

这些集合单调递增并覆盖全群。首个壳层是 $X_0$，其后是 $X_i\setminus X_{i-1}$。第 $i$ 个壳层使用位置尺度 $T_{i+1}^{99n}$，以应用位置积分界。 [位置积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l326-gaugelintegral_positions_le) · [Lean 源码 · 用增大的位置截集覆盖全群](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=77#L52)

在第 $i\ge1$ 壳层，假设自配对核非零，两份 Weyl 平移也满足近点条件。若所有 $a\ge j$ 的层的可取值集合体积都大于 $\pi/T_i^2$，则每个集合都含一个在半径 $T_i^{-1}$ 的开圆盘外的值。这样选到的 $c_a$ 非零，且 $|c_a^{-1}|\le T_i$。截断条件还将两份基点送入原来的盒，故其矩阵差在尺度 $T_i$ 下有大小 $2$。由 $L^{10n}\le T_i$，可取值控制矩阵差的引理给出 $x-I$ 在该尺度下有大小 $99n$，即 $x\in X_{i-1}$，矛盾。因此至少一个后续层的可取值集合体积至多 $\pi/T_i^2$。将此界用于上界形式的平方估计。当 $\pi/T_i^2\ge1$ 时，该估计只用普通层质量条件。 [可取值控制矩阵差](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l215-gaugehasmatsize_sub_one_of_floorvalues) · [配对上界形式的平方估计](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l368-gaugeformmajorant_sq_le) · [Lean 源码 · 在外壳层推出小体积](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=101#L87)

在零号壳层，若 $t>1$ 则直接使用假设的平方界，若 $t=1$ 则用普通层质量。二次曲面的大小 $7$ 纤维界给 $\Lambda_0^{1287n}$，其中 $\Lambda_0=\rho^2$；大小 $11$ 的复圆盘体积至多 $\Lambda_0^{12}$，共有 $k-1$ 个正交坐标。于是第 $j$ 层的质量界可取 $V=\rho^{2574n+24(k-1)}$。外壳层的平方估计取 $\sigma=\pi/T_i^2$，由 $s\le k$ 得 $\sigma^{s/2}V\le\pi^k\rho^{24k+9999n}/T_i^s$。零号壳层也满足同一个界。因此每层都有 [二次曲面的纤维界](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l135-gaugehasfibrebound_floorquadric) · [从纤维界得到层质量](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l49-gaugefloormassle_one)

$$
f^2\le e_i^2\mathcal D_j,\qquad
e_i=\frac{\pi^k\rho^{24k+9999n}}{T_i^s}.
$$

两份配对范数由内积的 Cauchy–Schwarz、Haar 商测度比较以及 $\|F\|_2^2\le|I|$、$\|W\|_2^2\le\epsilon^2|I|$ 控制。它们乘积的平方根至多 $\epsilon(\lambda|I|)^2$，恰好抵消形式常数的分母。 [复数位的 Haar 商测度](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l50-realplacesizeshaarratio_spec) · [Lean 源码 · 配对范数与各壳层的平方上界](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=92#L83)

对每个壳层使用位置积分界。由 $\Lambda'=T_{i+1}^{198n}$，该尺度的因子为 $T_{i+1}^{E}$，其中 $E=9{,}900{,}000n^3$。它与 $e_i$ 的分母合并成

$$
\frac{T_{i+1}^{E}}{T_i^s}=t^{E-s}L^{11nE}\bigl(L^{-11n(s-E)}\bigr)^i.
$$

由 $s>10^9n^3$，公比 $L^{-11n(s-E)}$ 至多为 $1/2$，故几何和至多 $2$。各层模数因子等于一，Plancherel 因子与 $\pi^kV_k/V_r$ 的积为 $\pi^{2(k-1)\varrho+k}V_k/V_r\le\Theta$。使用 $2\le L$、$\rho\le L$，余下的幂因子至多 $L^{11nE+3\cdot10^6n^3+9999n+3}\le L^{10^9n^4}$，再保留 $\rho^{24k}$。因此乘形式常数后的 $\kappa_j\int f\,d\mathbb M$ 至多 $\Theta L^{10^9n^4}\rho^{24k}t^{E-s}\epsilon$。 [带宽常数](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l24-shapebandconst) · [Lean 源码 · 对壳层几何求和](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=82#L74)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=101#L56)

### L106 IsCutBessel.lintegral_formMajorant_ne_top

取一个使 $p,q$ 都为头的有限尺度，令 $W=F$、$f=\mathcal I_j^+$、$t=\epsilon=1$。截断函数的平方积分与近点条件满足上条。右边有限，而形式常数与头部密度都严格正且有限，故 $\int\mathcal I_j^+\,d\mathbb M$ 有限。 [Lean 源码 · 取 $t=\epsilon=1$ 并除以正因子](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=110#L103)

### L115 IsCutBessel.norm_floorForm_le

设 $y$ 为非零复数，权逐点满足 $|\omega|\le1$。假设对每个使 $p$ 满足头部条件的 gauge，在所有位置 $x$，$f=\mathcal F_j(x;\omega)$ 均满足 $f^2\le(\pi/|y|)^{2(k-1)}\mathcal D_j(x)$。先将两组部分乘积的模与 $R=\rho^{9n}$ 比较。若 $p$ 或 $q$ 有部分乘积超过 $R$，则自配对核非零和两个 Weyl 近点条件不能同时成立，因为这些条件结合盒内代表和前导子式界，会给出这些乘积在尺度 $\rho$ 上的大小 $9n$。因此可在上界形式的平方估计中取 $\sigma=0$。因 $s>0$，该上界形式为零，故 $f=0$，所求界成立。 [头部连续积的主子式界](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l150-sizeminors_mem_ofsize) · [Lean 源码 · 连续积过大时形式消失](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=131#L112)

否则取 $K=n^6$ 的头部尺度 $L$ 和 $t=\max(1,\rho^{24}|y|)$。当 $t>1$，由 $k-1\ge s$ 与 $|y|>\rho^{-24}$，

$$
(\pi/|y|)^{k-1}\le (\pi\rho^{24})^k/t^s .
$$

因此可应用壳层估计，取 $W=F$、$\epsilon=1$。令 $m=k-n^7$，由数值假设有 $10^9n^4\le n^6$ 和 $E-s\le-(m+6)$，后者等价于 $E+3n+8\le n^7$。因 $t\ge1$，且 $\rho^{24}/t\le|y|^{-1}$、$t^{-1}\le\min(1,|y|^{-1})$，有

$$
\rho^{24k}t^{E-s}\le
\rho^{24n^7}(\rho^{24}/t)^m t^{-6}
\le \rho^{24n^7}\ell_m(|y|^{-1}).
$$

头部尺度界将 $L^{n^6}$ 换成 $\rho^{9n(n^6+6)(2j+1)}h_{n^6}(p)h_{n^6}(q)$。将两个 $\rho$ 的幂按 $\rho=b^{6n+2}$ 展开，再用 $j\le n-1$，可知 $b$ 的总指数 $(6n+2)[24n^7+9n(n^6+6)(2j+1)]$ 至多 $2000n^9$。最后以 $\kappa_j\int f\,d\mathbb M$ 控制形式的模，得到所求的带宽界。 [形式与取模积分的比较](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l178-levelenorm_floorform_le) · [Lean 源码 · 转成阻尼频率与头部权](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=144#L132)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=144#L115)
