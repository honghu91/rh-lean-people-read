# Flensted–Jensen 积分的解析性与分解无关性

记 $m_w$ 为权主子式乘积，$\mu=\lambda+\rho$，$\Lambda=\mu-2\rho_c$，$K$ 为符号酉群的紧子群。矩阵称为严格增生，是指其 Hermitian 实部正定。 [权主子式与系数积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen)

### L15 twoRho_lt_twoRho

对每个 $j$，计数项 $\mathbf 1_{l_j<t}-\mathbf 1_{t<l_j}$ 随 $t$ 单调增加。若 $l_a<l_b$，将 $t$ 从 $l_a$ 改为 $l_b$ 时，至少 $j=a$ 这一项严格增加。对 $j$ 求和得 $2\rho_a<2\rho_b$。 [Lean 源码 · 比较各指标的计数贡献](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=16#L15)

### L18 analyticAt_matrix_inv

若 $\det s\ne0$，$s$ 在可逆矩阵的开集中。矩阵逆可写成伴随矩阵除以行列式，所以在此点附近解析。Lean 使用单位上的逆映射解析性，再识别矩阵的非奇异逆。 [Lean 源码 · 在可逆点应用逆映射的解析性](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=19#L18)

### L21 fderiv_eq_of_borel_equivariant

设 $f$ 在 $s$ 的复导数为 $D$，且沿给定的右三角参数有 $f(c(b))=\operatorname{diagChar}_w(b)f(s)$。题设使 $s+tv=c(I+t E_{ij})$，其中 $i,j$ 同号，且 $E_{ij}$ 在允许的三角方向。对小的 $t$，该矩阵仍可逆。若 $i\ne j$，所有对角项为 $1$，故曲线上的导数为零。若 $i=j$，唯一变化的因子为 $(1+t)^{w_i}$，导数为 $w_i$。与 $D(v)$ 比较，得到 $\mathbf 1_{i=j}w_i f(s)$。 [Lean 源码 · 在矩阵单位方向计算对角字符的一阶项](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=29#L21)

### L33 isAnalyticFamily_flenstedJensen

设 $a(x)$ 在酉元 $g$ 附近解析，且 $a(g)$ 等于 $g$ 的符号块对角部分。在 $g$ 处，$a(g)$ 可逆，$a(g)^{-1}g$ 严格增生。$k\in K$ 的酉共轭保持此性质，其主子矩阵亦严格增生，故分母中用到的主子式非零。把紧参数的矩阵 $k$ 与 $k^*$ 暂作独立矩阵变量，权主子式、矩阵逆及除法给各点附近的解析表达式。再将两个紧参数限制回 $k,k^*$，得到随 $x$ 解析、以紧群为连续参数的函数族。 [Lean 源码 · 用独立矩阵参数验证被积函数族解析](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=38#L33)

### L42 HCParam.analyticAt_dsCoeff

令 $a(x)$ 为符号块对角投影。它连续复线性，因而解析，且在 $g$ 处满足上一条的取值条件。对紧参数积分保持解析性，再除以固定的 $K$ 型平方范数，得 $\psi_\lambda$ 在每个酉矩阵处解析。 [紧参数全纯积分定理](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l22-isanalyticfamilyanalyticat_integral) · [Lean 源码 · 取标准分解并积分解析族](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=43#L40)

### L49 HCParam.HasGap.paramAddRho_lt_iff

$l_i<l_j$ 时，$2\rho_i<2\rho_j$，所以 $l_i+2\rho_i<l_j+2\rho_j$。间隙条件给相应分子为偶数，除以二得到 $\mu_i<\mu_j$。反向由参数的互异性及已经证明的保序性，排除相反的次序或相等。 [Lean 源码 · 比较参数与加根后参数的次序](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=50#L49)

### L52 HCParam.HasGap.isKDominant_neg_paramAddRho

若 $l_i<l_j$，上一条给 $\mu_i<\mu_j$，故 $-\mu_i>-\mu_j$。这正给 $-\mu$ 按顺序 $l$ 在全紧群上的优势性。 [Lean 源码 · 对保序关系取负](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=53#L52)

### L57 HCParam.HasGap.isKDominant_lowestKType

设 $i,j$ 同号且 $l_j<l_i$。令 $r_a$ 是小于 $l_a$ 的全部参数个数，$r_a^c$ 是其中同号的个数。因参数互异，全根和的差为 $2(r_i-r_j)$，紧根和的差为 $2(r_i^c-r_j^c)$。于是

$$
(2\Lambda_j-l_j)-(2\Lambda_i-l_i)
=-2(r_i-r_j)+4(r_i^c-r_j^c)
\le 2(r_i-r_j).
$$

所有 $l_a$ 同奇偶，区间 $[l_j,l_i)$ 中的参数数不超过 $(l_i-l_j)/2$，即 $2(r_i-r_j)\le l_i-l_j$。代回得到 $\Lambda_j\le\Lambda_i$，这就是顺序 $-l$ 的 $K$ 优势性。 [Lean 源码 · 将两个计数副本嵌入整数区间](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=62#L55)

### L67 flenstedJensen_eq_of_accretive

固定 $g$。设 $a,b$ 都是符号块对角矩阵，且 $a^{-1}g,b^{-1}g$ 严格增生。严格增生性使这两个乘积可逆，因此 $a,b,g$ 可逆。两个乘积的逆仍严格增生，故 $a,b$ 都在 $\mathcal C=\{A:\operatorname{Re}(g^{-1}A)\succ0\}$ 的块对角部分。用反权主子式的逆矩阵公式和 $k^*=k^{-1}$ 将积分改写为 [严格增生性与取逆](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l221-matrixisaccretivedet_ne_zero_and_inv_mul)

$$
\frac1{c_\Lambda}\int_K\Phi(A,k)\,dk,\qquad
\Phi(A,k)=\frac{m_\Lambda(Ak)m_\Lambda(k^{-1})}
{m_\mu(k^{-1}g^{-1}Ak)}.
$$

集合 $\mathcal C$ 凸，因为严格正的 Hermitian 实部在正凸组合下保持。只需证明这个积分在每个块对角方向的导数为零。紧参数的解析族可以先微分为连续函数值，再施加积分泛函，故允许在积分号下计算。 [Lean 源码 · 改写积分、构造凸域并将微分移入积分](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=87#L64)

固定方向 $X$，记 $Y=(Ak)^{-1}Xk$。它仍是符号块对角的，且 $X=\sum_{ij}Y_{ij}AkE_{ij}k^{-1}$。同号且 $l_j\le l_i$ 的单位方向取曲线 $A+tAkE_{ij}k^{-1}$。分子和分母中相应矩阵都右乘 $I+tE_{ij}$。因 $\Lambda,\mu$ 对 $-l$ 优势，三角群变换律给出相对权 $\Lambda-\mu=-2\rho_c$。只有对角方向产生一阶项，总和为 $-\Phi(A,k)\sum_i2\rho_{c,i}Y_{ii}$。 [权主子式的三角群变换律](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l26-iskdominantweightminors_mul_borel) · [Lean 源码 · 将方向按矩阵单位展开并代入三角变换律](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=116#L107)

对同号且 $l_i<l_j$ 的另一半矩阵单位，定义 $P_{ij}(k)=\Phi(A,k)Y_{ij}(k)$。Haar 右不变性使 $\int_K P_{ij}(kb)\,dk$ 在 $b\in K$ 时为常数。积分在单位矩阵附近解析，其复导数在紧群的 Lie 方向为零，而这些方向的复线性张成含 $E_{ij}$，故该方向的导数也为零。取 $b=I+tE_{ij}$，用相反三角群的变换律得到 $\Phi(A,kb)=\Phi(Ak b k^{-1},k)$。同时 [权主子式的相反三角群变换律](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FMinorEquivariance.lean#l34-iskdominantweightminors_oppborel_mul)

$$
Y_{ij}(kb)=(b^{-1}Yb)_{ij}
=Y_{ij}+t(Y_{ii}-Y_{jj})-t^2Y_{ji}.
$$

因此 $Y_{ij}D_A\Phi[AkE_{ij}k^{-1}]$ 的积分，等于 $-\Phi(A,k)(Y_{ii}-Y_{jj})$ 的积分。对这一半的单位求和后，$\sum_{l_i<l_j,\ \varepsilon_i=\varepsilon_j}(Y_{ii}-Y_{jj})=-\sum_i2\rho_{c,i}Y_{ii}$，恰好抵消前面的对角项。故积分导数为零，在凸域内为常数，代入 $a,b$ 得两种分解的值相等。 [Lean 源码 · Haar 右移的零导数与相反三角方向](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=106#L88) · [Lean 源码 · 合并两个三角方向的贡献](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=116#L107)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=116#L67)

### L121 dsCoeff_eq_flenstedJensen

对酉矩阵 $g$，标准分解用其符号块对角部分 $a_0$，且 $a_0^{-1}g$ 严格增生。任意题设的 $a$ 也符合分解无关性引理，因此 $\mathcal J_\lambda(a_0,a_0^{-1}g)=\mathcal J_\lambda(a,a^{-1}g)$。左边按定义是 $\psi_\lambda(g)$。 [Lean 源码 · 将标准分块分解与另一分解比较](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean&view=source&end=123#L118)
