# Frobenius 配对的去除与 Schur jet 整除

### L24 exists_null_coupling_frames

给定各位点上的行族 $Y$ 及整数环元素 $\theta$，选整矩阵 $M_{\sigma,h}$，使变换后行的 Frobenius 配对沿任一满足 $\theta=0$ 的特征 $p$ 环同态消失。第一端高度为一时，若第一端位点属于例外集，或第二端高度也为一且位点属于例外集，则该配对豁免。对 $\sigma\mapsto\sigma'=\operatorname{pr}_e(\sigma)$ 的配对，可在 $\sigma$ 端模 $\theta^{1/p^e}$ 施加线性条件，或在 $\sigma'$ 端模 $\theta$ 施加。前者先对配对中第二端的系数取根，使同余条件对第一端线性，再在商中取 Frobenius 幂。当第一端高度为一时，在其 $t_\sigma/p^e$ 与对端 $r_{\sigma'}+t_{\sigma'}$ 中取较小代价。第一端高度不为一而第二端高度为一时，在第一端每行加一个条件，代价为 $r_\sigma/p^e$。两端高度均不为一时在两端选总代价 $\min(B_\sigma/p^e,B_{\sigma'})$。相加正得 $\mathrm{couplingCount}$。 [配对代价的定义](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l69-couplingcount) · [Lean 源码 · 按高度和两端代价选择约束](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=37#L20)

对每个所选同余条件，写成行向量的点积被相应模数整除。对同一位点、高度的全部条件，用行列式整除引理取整行变换 $M_{\sigma,h}$。各模数之积整除行列式，故行列式的模至少为各模数的模之积。按列数取幂，得到总行列式积至少为 $|\theta|^{\sum_{e,\sigma}\mathrm{couplingCount}}$，因为 $|\theta^{1/p^e}|=|\theta|^{1/p^e}$。沿任意送到特征 $p$ 且使 $\theta=0$ 的环同态，按两行的高度取选中一端的同余式。Frobenius 与求和交换，未约束端的行组合可用线性性提出，因此每个非豁免配对为零。 [整同余条件的行列式整除估计](/proof/notes?file=src%2FNew%2FCore%2FModuleIndex.lean#l68-indexdvdof_det_dvd) · [Lean 源码 · 行列式模的乘积和逐个配对的消失](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=53#L38)

[Lean 源码](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=53#L24)

### L65 norm_schurJet_le

设形状适配两边秩，$N$ 为目标秩，$B$ 为图形盒数，$m$ 为输出 Weyl 填表各盒的整数附加指数 $g$ 之和，$C=\sum_{e,\sigma}\mathrm{couplingCount}$。把沿测试多项式取 jet 视为加法泛函。由整 Weyl 基的坐标性质，Schur 坐标的模由泛函逐系数施于 Schur 展开后所得的系数模控制。选赋值环上的一次行变量求值使最大系数模由求值后的模控制。这一步将多项式按最大系数模归一，利用剩余域无限取约化多项式的非零值。 [由普通多项式系数控制 Weyl 坐标](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l98-polyrepcoord_mem_of_coeff_mem) · [在赋值环上取达到最大系数模的求值](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l67-exists_val_coeff_le_val_eval) · [Lean 源码 · 由多项式系数转到赋值环求值](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=77#L58)

用消去配对的行标架对这些行作整变换，再按每盒的附加指数 $g$ 将相应行因子乘 $p^g$。未豁免的配对子和由行变换消去，豁免者至少一端有正指数，也在特征 $p$ 的商中消失。因此得到零配对的线性代入。由零锥上的整性假设，$\Theta$ 在 $\varpi$ 尺度代入后的 $B$ 次系数全整。另一方面，将变换写入填表子式的行列式，提出的因子模至少为 [消去配对的行标架](/proof/notes?file=src%2FNew%2FCurve%2FJetDivisibility.lean#l24-exists_null_coupling_frames) · [零锥上的整性假设](/proof/notes?file=src%2FNew%2FCurve%2FFormalParameter.lean#l101-isintegralonnullcone)

$$
|\theta|^C\,|\varpi|^B\,p^{-m}.
$$

三个因子分别来自行列式下界、$B$ 次齐次性与逐盒指数相加。[Lean 源码 · 插入附加因子并验证零配对和行列式界](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=94#L77)

由线性代入的 jet 链式法则，变换后的 jet 展成总次数 $B$ 的单项式微分之和。每个多重指数 $\alpha$ 的贡献是整系数乘 $\alpha!$，模至多 $|\alpha!|_p$。用阶乘估值下界 $\sum_i v_p(\alpha_i!)\ge B/(p-1)-|\Phi|N^3(\lfloor\log_p B\rfloor+1)$，其中 $B=0$ 时按 Lean 的自然数对数约定将对数项取零，变换变量数至多 $|\Phi|N^3$。对有限和用超度量三角不等式，并除以上述正的因子下界。代入 $|\varpi|=p^{-\rho}$ 和 $|\theta|=p^\omega$，得到 [线性代入的 jet 链式法则](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FJetChainRule.lean#l40-jet_subst_linearseries)

$$
|\operatorname{SchurJet}_{i'i}|
\le p^{m-\left((1/(p-1)-\rho)B+\omega C
-|\Phi|N^3(\lfloor\log_p B\rfloor+1)\right)} .
$$

[Lean 源码 · 展开子式、估计阶乘并消去共同因子](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=111#L89)

[Lean 源码](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=111#L65)
