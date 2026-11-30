# 复数位的壳层求和与频率衰减

记 $n=\varrho+1$、$k=|\kappa|$、$V_a=\operatorname{vol}U(a)$、$\Theta=\operatorname{bandConst}$。在复数位，$\operatorname{md}(z)=|z|^2$，Plancherel 常数为 $\pi^2$。

### L18 IsCutBessel

将一个完整的 Bessel 函数 $F_0$ 及其截断 $F$ 的条件，与复数位的数值条件合在一起。前者包括支撑、平方积分和截断误差，后者规定 $\rho,b,s$ 的关系及其下界。 [Bessel 截断对的条件](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l85-iscutpair) · [复数位数值条件](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l18-realplacesizes) · [Lean 源码 · 合并两组假设](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=18#L16)

### L26 IsCutBessel.formConst

设 $\lambda$ 为复数位全层测度与原 Haar 测度的比例，$I$ 为 Bessel 函数的坐标指标集。用常数 $(V_k/V_r)/(\lambda|I|)^2$ 乘局部形式。 [Lean 源码 · 配对形式的归一化常数](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=26#L24)

### L28 IsCutBessel.isCut_complexLevel

截断函数 $F$ 的 Bessel 变换律与复数位的 $g_0=1$ 相符。若 $F(x)\ne0$，截断对的条件给其 Bessel 大小至多 $b^{6n+2}=\rho$。Bessel 大小的代表元引理给 $u\in\mathcal U$，使 $ux$ 的算子范数至多 $\rho$，即 $ux$ 落在复数位的盒中。 [Lean 源码 · 由 Bessel 大小取得盒内代表](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=30#L28)

### L32 IsCutBessel.volumeExponent_eq

复数位的正交归一坐标个数为 $k-1$，附加双曲对数 $m=0$。故体积指数为 $(k-1)-(3n+1)=s$，这里使用 $k=s+3n+2$。 [Lean 源码 · 代入复数位的坐标个数](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=33#L32)

### L38 IsCutBessel.exists_gauge_isHead

令 $P_l=\prod_{a<l}p_a$、$Q_l=\prod_{a<l}q_a$。从 $\rho$ 开始，逐步把 $L$ 换成与 $|P_l|^{-1},|Q_l|^{-1}$ 的最大值。最后这两组连续积每一项的逆都落在 $B_1$，故两组单位元都是长度 $j$ 的头。 [Lean 源码 · 逐项增大尺度以容纳两个头](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=48#L38)

若所有 $|P_l|,|Q_l|\le R$ 且 $R\ge\rho$，则每次加入的倒数 $z$ 满足 $z\ge R^{-1}$。记 $\ell_K(z)=z^K\min(1,z)^6$。有

$$
\max(L,z)^K\le L^K R^{K+6}\ell_K(z).
$$

当 $z\le1$ 时，左边为 $L^K$ 且 $R^{K+6}z^{K+6}\ge1$。当 $z\ge1$ 时，右边同时控制 $L^K$ 与 $z^K$。初始 $\rho^K\le R^{K+6}$，再乘两组共 $2j$ 个因子，即得 $L^K\le R^{(K+6)(2j+1)}h_K(p)h_K(q)$，其中 $h_K$ 是各连续积的阻尼权乘积。 [头部权的定义](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l72-headweight) · [Lean 源码 · 最大值估计与乘积归纳](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=48#L41)

### L56 IsCutBessel.formConst_mul_lintegral_le

设 $p,q$ 都是尺度 $L$ 的头，$W$ 是同频率 Bessel 函数，在第 $j$ 层近点之外为零，且商空间上的 $\|W\|_2^2\le\epsilon^2|I|$。设 $t\ge1$，待估计的 $f$ 由配对上界形式控制，且 $t>1$ 时另有题设的 $f^2$ 估计。取

$$
T_i=tL^{11ni},\qquad
X_i=\{x:\max_{a,b}|(x-I)_{ab}|\le T_{i+1}^{99n}\}.
$$

这些集合单调增并覆盖全群。分成互不相交的壳层，第 $i$ 壳层的目标位置尺度取 $T_{i+1}^{99n}$，便可应用位置积分界。 [位置积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l326-gaugelintegral_positions_le) · [Lean 源码 · 用增大的位置截集覆盖全群](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=77#L52)

在第 $i\ge1$ 壳层，若自配对核非零且两份 Weyl 平移满足近点条件，至少一个后续层的可取值集合体积至多 $\pi/T_i^2$。否则每个这样的集合都包含某个单位 $c_a$，有 $|c_a^{-1}|\le T_i$，因为半径 $T_i^{-1}$ 的圆盘体积就是 $\pi/T_i^2$。截断条件把两份基点送进盒，其矩阵差在尺度 $T_i$ 下有大小 $2$。因为 $L^{10n}\le T_i$，可用可取值控制近单位元的引理，推出 $x-I$ 有大小 $99n$，从而 $x\in X_{i-1}$，与壳层条件矛盾。将小体积界代入上界形式的平方估计，当 $\pi/T_i^2\ge1$ 时只需该估计的普通层质量部分。 [可取值控制矩阵差](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l215-gaugehasmatsize_sub_one_of_floorvalues) · [配对上界形式的平方估计](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l368-gaugeformmajorant_sq_le) · [Lean 源码 · 在外壳层推出小体积](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=101#L87)

在第零壳层，$t>1$ 时直接使用题设的平方界，$t=1$ 时使用普通层质量。由二次曲面的纤维界和 $\Lambda=\rho^2$，第 $j$ 层的质量因子至多 $\rho^{2574n+24(k-1)}$。连同 $s\le k$，因此每个壳层都可取

$$
f^2\le e_i^2\mathcal D_j,\qquad
e_i=\frac{\pi^k\rho^{24k+9999n}}{T_i^s}.
$$

两份配对范数由内积的 Cauchy–Schwarz、Haar 商测度比较以及 $\|F\|_2^2\le|I|$、$\|W\|_2^2\le\epsilon^2|I|$ 控制。它们乘积的平方根至多 $\epsilon(\lambda|I|)^2$，恰好抵消形式常数的分母。 [复数位的 Haar 商测度](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l50-realplacesizeshaarratio_spec) · [Lean 源码 · 配对范数与各壳层的平方上界](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=92#L83)

对每个壳层使用位置积分界。由 $\Lambda'=T_{i+1}^{198n}$，该尺度的因子为 $T_{i+1}^{E}$，其中 $E=9{,}900{,}000n^3$。它与 $e_i$ 的分母合并成

$$
\frac{T_{i+1}^{E}}{T_i^s}=t^{E-s}L^{11nE}\bigl(L^{-11n(s-E)}\bigr)^i.
$$

因 $s>10^9n^3$，这是一列公比至多 $1/2$ 的几何项。提取共同因子，几何和至多 $2$。Plancherel 常数和 $\pi^kV_k/V_r$ 合并至多 $\Theta$，剩余的 $L,\rho$ 因子用 $\rho\le L$ 放入 $L^{10^9n^4}$，保留 $\rho^{24k}$。故归一化的 $\kappa_j\int f$ 至多 $\Theta L^{10^9n^4}\rho^{24k}t^{E-s}\epsilon$。 [带宽常数](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l24-shapebandconst) · [Lean 源码 · 对壳层几何求和](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=82#L74)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=101#L56)

### L106 IsCutBessel.lintegral_formMajorant_ne_top

取一个使 $p,q$ 都为头的有限尺度，令 $W=F$、$f=\mathcal I_j^+$、$t=\epsilon=1$。截断函数的平方积分与近点条件满足上条。右边有限，而形式常数与头部密度都严格正且有限，故 $\int\mathcal I_j^+\,d\mathbb M$ 有限。 [Lean 源码 · 取 $t=\epsilon=1$ 并除以正因子](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=110#L103)

### L115 IsCutBessel.norm_floorForm_le

设 $|\omega|\le1$，且对所有含头 $p$ 的尺度，$f=\mathcal F_j(x;\omega)$ 的平方至多 $(\pi/|y|)^{2(k-1)}\mathcal D_j(x)$。先比较连续积的绝对值与 $R=\rho^{9n}$。若 $p$ 或 $q$ 的某个连续积超过 $R$，则自配对核非零与两份 Weyl 近点条件不能同时成立，因为头部连续积由受基点盒约束的主子式给出。对上界形式的平方估计用 $\sigma=0$，且 $s>0$，得到 $f=0$，所求界随即成立。 [头部连续积的主子式界](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l150-sizeminors_mem_ofsize) · [Lean 源码 · 连续积过大时形式消失](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=131#L112)

否则取 $K=n^6$ 的头部尺度 $L$ 和 $t=\max(1,\rho^{24}|y|)$。当 $t>1$，由 $k-1\ge s$ 与 $|y|>\rho^{-24}$，

$$
(\pi/|y|)^{k-1}\le (\pi\rho^{24})^k/t^s .
$$

故可用壳层估计，$W=F$、$\epsilon=1$。取 $m=k-n^7$，由数值假设有 $10^9n^4\le n^6$、$E-s\le-(m+6)$。于是

$$
\rho^{24k}t^{E-s}\le
\rho^{24n^7}(\rho^{24}/t)^m t^{-6}
\le \rho^{24n^7}\ell_m(|y|^{-1}).
$$

头部尺度界将 $L^{n^6}$ 换成 $\rho^{9n(n^6+6)(2j+1)}h_{n^6}(p)h_{n^6}(q)$。把两个 $\rho$ 因子按 $\rho=b^{6n+2}$ 展开，其乘积至多 $b^{2000n^9}$。最后由形式的模至多 $\kappa_j\int f$，得到所求的带宽界。 [形式与取模积分的比较](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l178-levelenorm_floorform_le) · [Lean 源码 · 转成阻尼频率与头部权](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=144#L132)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=144#L115)
