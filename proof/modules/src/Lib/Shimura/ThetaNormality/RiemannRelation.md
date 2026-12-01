# 黎曼 theta 关系与约化

### L32 ThetaTorus.类型类实例 L32

用环境扭点模的标量作用。若 $y$ 属于 $D.T$，则它对扭点商映射核中的每个 $z$ 都满足 mem_T 的湮灭条件。给定 $a\in\mathcal O_E$，将 $a$ 从 $ay$ 经共轭伴随移到另一输入，所得 $\bar a z$ 仍在商映射核内，因此 $ay$ 也满足条件。这一子群遂继承模结构。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=34#L32)

### L38 ThetaTorus.IsRiemannTuple

写 $p_l=(a_l,b_l)$。要求同时有 $\sum_l\bar a_l a_l=D.r$ 和 $\sum_l\bar a_l b_l=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=39#L38)

### L43 ThetaTorus.doubledCoeffs

在两个指标集的无交并上定义系数对。第一份的第 $l$ 项为 $(0,k_l.2)$，第二份的第 $l$ 项为 $p_l$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source#L43)

### L47 ThetaTorus.thetaProduct

写 $p_k=(a_k,b_k)$，用环整数在环面覆盖空间上的作用定义 $P_\mu(w,z)=\prod_k\theta_{\mu_k}(a_k z+b_k w)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=48#L47)

### L58 ThetaTorus.thetaShift_thetaProduct

写 $p_k=(a_k,b_k)$，令 $r=D.r$。把每个平移等式在 $a_kz+b_kw$ 处求值并相乘。把 $a_k$ 经伴随移过形式 $B$，则含 $z$ 的指数之和是 $rB(u,z)$，含 $w$ 的指数之和为零，因为 $\sum\bar a_k a_k=r$、$\sum\bar a_k b_k=0$。二次项同样得到 $rB(u,u)/2$，故左边恰是 $rB$ 下对整个乘积的平移。用同一范数和及 canonicalMultiplier，乘子之积为 $\chi(u)^r$。

相位的指数用伴随性合并为 $y$ 与 $\sum_k\bar a_k\widetilde{\mu}_k$ 的黎曼配对。此向量与 $\widetilde t$ 相差一个周期，因为两者扭点类相同。$y$ 在周期格的对偶格中，故两个配对值只相差整数，指数相位不变，得到 $\mathrm{phase}(y,\widetilde t)$。与各个新指标的 theta 因子相乘即得结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=71#L58)

### L78 ThetaTorus.riemann_relation

令 $L_r$、$L_T$ 分别为 $D.rTorsion$、$D.T$ 上方的格。$L_r$ 是拉格朗日格的子格，故离散。$r\ne0$，而 $l\in L_r$ 等价于 $rl$ 落入周期格，所以 $rB$ 下 $L_r$ 的对偶格为 $B$ 下周期格的对偶格，即 $L_T$。两边乘积都是整函数。对 $l\in L_r$，其各系数倍仍在拉格朗日格内，故各 theta 因子满足相应的变换律。由 thetaShift_thetaProduct，两乘积对 $L_r$ 的乘子同为 $\chi^r\,\mathrm{phase}(-,\widetilde t)$，这是 $rB$ 的 Appell–Humbert 数据。

用 $\widetilde s$（$s\in D.T$）作为 $L_T$ 中的提升。任一对偶格向量与同扭点类的提升相差周期，而周期包含于 $L_r$，故这些提升覆盖 $L_T/L_r$。应用 theta 群的 Schur 正交求和，将格指数换成相应扭点组的指数。所得求和在 $0$ 处计算第一乘积平移 $-\widetilde s$ 后的值，在 $z$ 处计算第二乘积平移 $\widetilde s$ 后的值。 [theta 群的 Schur 正交求和](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean#l209-isappellhumbertsum_shift_mul_shift)

对每个 $s$ 用 thetaShift_thetaCoord 和 thetaShift_thetaProduct 将平移改成指标分别减去、加上各自的 $a_k s$。两个相位因加权指标和同为 $t$ 而互为逆。canonicalMultiplier 在相反的向量上相同，riemannPhase_rescaledBeta_eq 给出 $\chi(\widetilde s)^{2r}=1$（右边的自配对相位为 $1$），故两个剩余乘子也约去，正好得到所述恒等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=102#L78)

### L106 ThetaTorus.exists_peak

取 $\theta_o(0)$ 的赋值 $H$ 为所有常数赋值的最大值，并取 $u$ 最大化
\[
 B_*=\min\{v(\theta_{s-u}(0)),v(\theta_{-u}(0))\}.
\]
所有 theta 坐标具有同一正范数 $\rho$。令 $r=D.r$，用良约化的范数乘法性，乘积 $\theta_s\theta_{ro-s}\theta_0^{r-2}$ 的归一化大小函数 $P$ 的上确界为 $\rho^r$。要证 $H\le B_*$，只须逐点证 $H P(z)\le B_*\rho^r$，再取上确界并消去正数 $\rho^r$。

对两个长度为 $r$ 的系数列都取 $(1,0)$，在 Riemann 关系中将第一组指标取为 $ro-s,s,0,\ldots,0$，第二组全取 $o$，两组之和均为 $ro$。右侧的第 $t$ 项含有 $\theta_{s-t}(0)$ 与 $\theta_{-t}(0)$，它们赋值的积等于较小值乘较大值，故至多为 $B_*H$。其余 $r-2$ 个常数因子各至多为 $H$。点 $z$ 处的 $r$ 个因子由归一化大小的上确界控制，每个赋值至多 $E_z\rho$，其中 $E_z=v(\exp(B(z,z)/2))$。整系数乘法和有限和维持这一上界。左侧由 $v(|T|)=1$，其赋值为 $H^r E_z^rP(z)$。若 $H=0$，结论直接成立。若 $H>0$，约去 $H^{r-1}E_z^r>0$，得所求逐点界。

因此 $-u,s-u$ 的常数都取到最大值。由 theta 坐标的符号对称性，指标取反在 $0$ 处对应乘同一个标量。这个标量非零，因为原来的 theta 函数非零。对任意 $t$ 及 $u$ 用该对称性，消去共同的正赋值，$v(\theta_{-t}(0))\le v(\theta_{-u}(0))$ 就给出 $v(\theta_t(0))\le v(\theta_u(0))$，故三个常数均取到最大值。 [theta 坐标的符号对称性](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean#l258-periodmapexists_thetacoord_sign_smul) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=126#L106)

### L131 ThetaTorus.isCutOutAt_reduction

固定各 $N_l$ 的开图和坐标 $c$，令 $I$ 为约化向量中第 $c$ 项非零者归一化后的求值核之交。因此 $X_c-1\in I$。记 $d=r^j$。范数球公式给出整系数 $d$ 次齐次式在 theta 坐标上的像，恰为由 $\theta_c^d$ 确定的范数球。由坐标判据，齐次式的范数严格小于 $\|\theta_c^d\|$ 当且仅当所给整数坐标的所有相应求值落在极大理想。要只测试第 $c$ 坐标非零的约化向量，先乘以 $\theta_c^{r^{j+1}-r^j}$，在次数 $r^{j+1}$ 应用该判据。范数的乘法性保持严格不等式，而乘上的正次幂使第 $c$ 坐标为零处的约化自动消失。由齐次性，归一化只改变一个非零因子。再由满射 $\phi$ 的核等于极大理想，知整系数齐次式的像在 $I$ 中当且仅当其范数严格小于 $\|\theta_c^d\|$。 [齐次式的像等于范数球](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FThetaTorus.lean#l292-periodmapformspan_eq_normball) · [由坐标求值判定严格范数界](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l234-hasgoodreductionthetanorm_lt_iff_coords)

$\phi$ 允许逐系数提升同一次数的单项式，故齐次式的约化满射。约化维数公式把齐次式在商环中的像的维数识别为次数 $r^j$ 的 theta 空间维数。其平方等于对偶格相对周期格的指数。用 mem_dualLattice_nsmul，该对偶格对应经 $r^j$ 倍映入 $D.T$ 的扭点类。对该指数应用 relIndex_latticeOver，再开平方得到 thetaRanks。 [约化后维数](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l210-hasgoodreductionfinrank_reduction_eq) · [theta 空间维数的平方等于格指数](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l148-isappellhumbertfinrank_sq_eq_relindex)

若 $j\le D.i$，D.degree_spec 保证这些对偶格类全有水平扭点代表，可在 thetaNorm_lt_iff_coords 中只用水平点测试。$t$ 处的开图坐标是约化水平向量 $p_l$ 除以所选开图中的非零坐标。由齐次性，在这些归一化向量上消失与在原向量上消失等价。将任意 $k$ 上的齐次式提升，前述范数判据就给出其属于 $I$ 恰当它在所有这些水平点上消失，补齐 IsCutOut 的最后条件。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=162#L131)

### L166 paddingTuple

在 $\mathrm{Bool}\sqcup(\mathrm{Bool}\sqcup K)$ 上赋系数对。第一份布尔指标都给 $(1,0)$，第二份的真、假分别给 $(c,1)$、$(1,-\bar c)$，$K$ 中的 $l$ 给 $(a_l,0)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaNormality%2FRiemannRelation.lean&view=source&end=167#L166)
