# 截断 Bessel 函数的频带界与底层能量

设 $F$ 为截断的 Bessel 函数，$W$ 为其完整版本，$n=\varrho+1$。记 $\mathcal I_i$ 为逐层配对形式，$\lambda$ 为群测度比例。这里用这些形式构成一个筛法系统，顶层由相关张量给出。 [逐层配对形式](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l64-levelfloorform) · [筛法系统的条件](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l81-sievesystem)

### L17 sieveVector

对单位序列 $p$，取 $\gamma_p=w_{p,\varrho}\operatorname{cellChart}_\varrho(p_\varrho)$，前一个因子由前 $\varrho$ 个参数给出，后一个是最后双曲层的复数位坐标元。令 $c=p_\varrho$，以归一化权

$$
\frac{\sqrt{c_G}}{|I|}
\bigl(\sqrt{\max(|c|^2-1,0)}\bigr)^{k-1}
\prod_{a<\varrho}|p_a|^{d_a}
$$

乘相关张量 $J_F(\gamma_p)$，得到筛向量 $\Xi(p)$。其中 $d_a=k+1+2(\varrho-a-1)$。 [相关张量的归一化](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l67-normcorrelation) · [Lean 源码 · 代入最后双曲层的坐标元](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=17#L14)

### L26 IsCutBessel.continuous_sieveVector

在固定的 $p$ 附近选择一个略大的共同尺度。前 $\varrho$ 个逆连续积的绝对值都连续，而且个数有限，所以对邻近的单位序列还能使用同一个头部尺度。最后坐标元在非零参数的定义域上连续，它的矩阵由除以正的 $\min(1,|p_\varrho|)$、取平方根等连续运算得到。归一化标量也连续。 [头部尺度的选取](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexShells.lean#l38-iscutbesselexists_gauge_ishead) · [Lean 源码 · 在邻域内固定头部尺度](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=35#L26)

对相关张量的每个坐标，被积函数连续。若 $F(y)$ 和 $F(\gamma_p^{-1}y)$ 都非零，由头部大小界，$y$ 落在公共的矩阵大小截集内。这个截集紧，而且上述邻域内一律适用，因此各坐标的积分连续。有限坐标合成张量，再乘连续的标量，得 $\Xi$ 连续。 [相关积分的共同紧支撑](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l209-gaugehasmatsize_of_ne_zero) · [Lean 源码 · 对每个坐标用连续参数积分](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=35#L29)

### L43 hasBandLimits_of_isCutBessel

设 $I$ 非空，$\deg>0$，$W$ 的 Schur 界取常数 $|I|/\deg$，且 $\deg\Theta\le b^{4r^2}$，其中 $\Theta$ 是带宽常数。对 $i\le\varrho$，令 $J_i(p,q)=\operatorname{formConst}\,\mathcal I_i(p,q;1)$。顶层令 $J_n(p,q)=\langle\Xi(p),\Xi(q)\rangle$，因而任取有限组参数所得 Gram 矩阵都半正定。顶层连续性由 $\Xi$ 的连续性给出。非对角频率为相应两个末坐标的倒数之差 $p_i^{-1}-q_i^{-1}$。该频率非零时，先用两个头不等的局部平方界，再套复数位壳层估计。 [末坐标不等时的平方界](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l421-gaugeformmodulus_sq_le_of_heads) · [复数位的带宽估计](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexShells.lean#l115-iscutbesselnorm_floorform_le) · [Lean 源码 · 定义 $J_i$ 并验证顶层性质](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=58#L37)

**层递推。** 对 $i<\varrho$，向两个头添同一个 $c$ 后的 $J_{i+1}$ 乘 $\psi(\xi c)$，由逐层积分公式可积，且积分等于 $\operatorname{formConst}\mathcal I_i(p,q;\psi(\xi Z_{ii}))$。当 $\xi=0$，这就是 $J_i$。当 $\xi$ 为单位，用字符的局部平方界和壳层估计即给频率界。可积性所需的上界形式有限性已由壳层求和给出。 [逐层积分公式](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l310-gaugeintegral_floorform_succ) · [字符的局部平方界](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l389-gaugeformmodulus_sq_le_of_char) · [上界形式的有限性](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexShells.lean#l106-iscutbessellintegral_formmajorant_ne_top) · [Lean 源码 · 低层的递推和频率界](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=67#L50)

顶层 $i=\varrho$ 仍用层递推，取 $v(c)=\operatorname{cellChart}_\varrho(c)$，密度为顶层胞腔密度，稳定子测度取紧酉群的 Haar 概率测度。$|c|\le1$ 时密度和两个归一化向量都给零贡献。$|c|>1$ 时，$\zeta*\theta_\varrho*\mathbb M_\varrho=\mathbb M$。用 $F$ 在紧酉群下的酉等变性消去核的同时平均，再由 Haar 换元 $(x,g)\mapsto(g,gx)$，识别为两个相关张量的内积。两份群测度各贡献 $\lambda$，乘形式常数后抵消 $\lambda^2$。剩下的头部密度乘顶层胞腔密度及 $V_k/V_r$，正是两份筛向量归一化因子的乘积。于是顶层也满足同一个带相位的层递推。 [一般的层递推](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l270-levelintegral_succ_floor_eq) · [相关张量内积公式](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l218-gaugeinner_besselcorrelation) · [Lean 源码 · 顶层的测度换元和归一化](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=84#L68)

**顶层与代表元无关。** 若 $\sigma\in H_\varrho$ 的最后标架对角项为共同的 $c$，$|c|\le1$ 时归一化使两边都为零。$|c|>1$ 时由 Cartan 分解，$\sigma=k_1v(c)k_2$，其中 $k_1,k_2$ 为紧酉元，且与前 $\varrho$ 个 Weyl 因子交换。将相关张量内积写成双重积分，对两变量同时作 $k_1$ 的 Haar 左移，并用 $F$ 的紧酉等变性。两个内积中的同一酉作用相消，得到与代表元 $v(c)$ 相同的结果。 [顶层 Cartan 分解](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean#l117-cartan_decomposition) · [Lean 源码 · 用酉等变性消去左右紧因子](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=65#L59)

**底层能量。** 记 $\delta(x)=\int\langle F(g),W(gx)\rangle\,d\theta_{\rm all}(g)$，记 $A(x)$ 为把其中 $W$ 换成 $F$ 的值。由 $|A|^2\le|\delta|^2+2|A||A-\delta|$ 和核模积分的三角不等式，底层的模至多由 $|\delta|^2+2\mathcal I_0^+(x;F,F-W)$ 积分控制。第二项用壳层界，取 $t=1$、$\epsilon=b^{-5r^2}$，因为截断误差的商空间平方积分至多为 $\epsilon^2|I|$。在底层取尺度 $L=\rho=b^{6n+2}$。代入 $\deg\Theta\le b^{4r^2}$，归一化误差至多为 $2b^{-r^2+(6n+2)(10^9n^4+24k)}/\deg$。因 $k>10^9n^3$、$n\ge1$，有 $(6n+2)(10^9n^4+24k)\le200n^2k\le k^2/2$。再用 $r\ge k$ 与 $b\ge2$，误差至多 $b^{-10}/\deg$。 [实位尺度条件](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l18-realplacesizes) · [核模积分控制平均核](/proof/notes?file=src%2FNew%2FRealPlace%2FFloorKernels.lean#l50-levelispairingkernelenorm_upperpairing_le) · [壳层积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexShells.lean#l56-iscutbesselformconst_mul_lintegral_le) · [Lean 源码 · 分离截断误差及估计幂](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=98#L85) · [Lean 源码 · 核的差与最终误差](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=125#L118)

对主项，任取 Haar 测度有限的集合 $S$，用 $\beta(x)=\mathbf 1_S(x)\overline{\delta(x)}$ 作测试函数。$\delta$ 有界，所以 $\beta$ 可积且平方可积。交换核的两个积分，将 $\int\beta(x)\delta(x)\,dx$ 写成 $F(g)$ 与 $\int\beta(x)W(gx)\,dx$ 的配对积分。取模后转到 $\mathcal U\backslash G_1$，乘比例 $\lambda$。Cauchy–Schwarz 与 $W$ 的 Schur 界给

$$
\left|\int\beta(x)\delta(x)\,dx\right|^2
\le \lambda^2 |I|\,\frac{|I|}{\deg}\int|\beta(x)|^2\,dx .
$$

左边是 $(\int_S|\delta|^2\,dx)^2$，右边也含有 $\int_S|\delta|^2\,dx$。约去这一因子，零时不等式直接成立。再令有限测度集合穷尽群，得 $\int|\delta|^2\,dx\le(\lambda|I|)^2/\deg$。转回 $\mathbb M=\lambda\,dx$ 并乘形式常数，得主项至多 $\lambda(V_k/V_r)/\deg\le1/\deg$。加误差后即为筛法系统要求的 $(1+b^{-10})/\deg$。 [复数位的 Haar 比例与体积比](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l50-realplacesizeshaarratio_spec) · [Lean 源码 · 有限测度上的测试与 Schur 不等式](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=117#L99)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FBandLimits.lean&view=source&end=125#L43)
