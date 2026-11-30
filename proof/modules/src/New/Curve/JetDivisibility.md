# Frobenius 配对的去除与 Schur jet 整除

### L24 exists_null_coupling_frames

给定各位点的行族 $Y$，目标是选整矩阵 $M_{\sigma,h}$，在模 $p,\theta$ 的任一商中消去变换后行之间的 Frobenius 配对。高度一及选定例外位点有定理所列的豁免。对每个配对 $\sigma\mapsto\sigma'=\operatorname{pr}_e(\sigma)$，可以在 $\sigma$ 端以模 $\theta^{1/p^e}$ 的线性条件施加约束，或在 $\sigma'$ 端以模 $\theta$ 施加约束。前者可用赋值环中取 $p^e$ 次根来写成线性式，再在商中取 Frobenius 幂。对高度一配对，选代价较小的一端，分别是 $t_\sigma/p^e$ 和 $r_{\sigma'}+t_{\sigma'}$。其他列与高度一的配对在对应行上加代价 $r_\sigma/p^e$；两端均为其他列时选盒数代价 $\min(B_\sigma/p^e,B_{\sigma'})$。这些数正组成 $\mathrm{couplingCount}$。[配对代价的定义](/proof/notes?file=src%2FNew%2FCurve%2FLiveSum.lean#l69-couplingcount) · [Lean 源码 · 按高度和两端代价选择约束](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=37#L20)

将所选约束写成行向量的线性同余条件。用行列式指数引理选取满足全部约束的整行变换 $M_{\sigma,h}$，其行列式的绝对值至少为各约束模数的绝对值之积。按列数取幂，得到总的行列式积至少为 $|\theta|^{\sum_{e,\sigma}\mathrm{couplingCount}}$，因为 $|\theta^{1/p^e}|=|\theta|^{1/p^e}$。最后在任一特征 $p$ 且 $\theta=0$ 的商中检查行对。按两行高度选出此前在相应一端施加的同余式。利用 Frobenius 与求和交换，以及未约束端的线性性，得到该配对为零。唯一跳过的是定理声明的高度一豁免。[Lean 源码 · 行列式模的乘积和逐个配对的消失](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=53#L38)

[Lean 源码](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=53#L24)

### L65 norm_schurJet_le

记 $N$ 为目标秩，$B$ 为图形盒数，$m$ 为所取输出 Weyl 填表中各盒所指定的整数 $g$ 之和。记 $C=\sum_{e,\sigma}\mathrm{couplingCount}$。先把 jet 沿测试多项式作用看成加法泛函。利用整 Weyl 基的坐标性质，在赋值环上选一次行变量求值，使待估的 Schur 坐标的模至多对应求值后的 jet 模。剩余域无限，因此可选择这样的求值，使最大模系数在约化后仍给出非零的多项式值。[Lean 源码 · 由多项式系数转到赋值环求值](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=77#L58)

用 L24 对这些行作整变换。再按每个盒的附加指数 $g$ 将对应的行因子乘 $p^g$。原本未豁免的配对由行变换消去；每个豁免配对的至少一端含正指数，所以该端乘 $p$ 的正幂后在特征 $p$ 的商中也为零。因此这个线性代入满足零配对条件，$\Theta$ 在 $\varpi$ 尺度上的 $B$ 次系数全部整。另一方面，将变换写入填表子式的行列式，提出的因子模至少为

$$
|\theta|^C\,|\varpi|^B\,p^{-m}.
$$

三个因子分别来自行列式下界、$B$ 次齐次性与逐盒指数相加。[Lean 源码 · 插入附加因子并验证零配对和行列式界](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=94#L77)

变换后的 jet 展开为次数 $B$ 的各单项式微分。若多重指数为 $\alpha$，系数整使其绝对值至多 $|\alpha!|_p$。用阶乘估值下界 $\sum_i v_p(\alpha_i!)\ge B/(p-1)-|\Phi|N^3(\lfloor\log_p B\rfloor+1)$，其中变换变量数至多 $|\Phi|N^3$。对有限和用超度量三角不等式，然后除以上述提出的因子。代入 $|\varpi|=p^{-\rho}$ 和 $|\theta|=p^\omega$，得到

$$
|\operatorname{SchurJet}_{i'i}|
\le p^{m-\left((1/(p-1)-\rho)B+\omega C
-|\Phi|N^3(\lfloor\log_p B\rfloor+1)\right)} .
$$

[Lean 源码 · 展开子式、估计阶乘并消去共同因子](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=111#L89)

[Lean 源码](/?file=src%2FNew%2FCurve%2FJetDivisibility.lean&view=source&end=111#L65)
