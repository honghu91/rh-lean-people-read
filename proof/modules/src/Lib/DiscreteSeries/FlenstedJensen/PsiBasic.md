# 离散系列系数的极分解、取逆与共轭

记 $\mu=\lambda+\rho$、$\Lambda=\mu-2\rho_c$，$m_w$ 为权主子式乘积，$c_\Lambda=\int_K|m_\Lambda|^2$。 [系数积分的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen)

### L16 weightMinors_unitary_inv

符号酉元满足 $g^{-1}=Jg^*J$，这里 $J=\operatorname{diag}(\varepsilon)$ 且 $J^{-1}=J$。每个主子块中的两份符号矩阵行列式相消，所以 $g^{-1}$ 的主子式是 $g$ 的对应主子式的共轭。全行列式同样如此，由有限乘积即给 $m_w(g^{-1})=\overline{m_w(g)}$。 [Lean 源码 · 用逆矩阵的共轭转置公式比较主子式](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=17#L16)

### L19 酉群的 σ 紧实例

矩阵空间中的一般线性群可用「矩阵范数有界且行列式模离零有正下界」的紧集穷尽。酉条件在该群中闭，故其交也提供酉群的可数紧覆盖。Lean 直接取已提供的实例。 [Lean 源码 · 复用酉群 σ 紧的实例](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source#L19)

### L22 dsCoeff_one

在单位元处，分块部分和其余因子都是 $I$，分母的权主子式为 $1$。分子变成 $|m_\Lambda(k)|^2$，其积分恰是正的归一化常数 $c_\Lambda$。所以 $\psi_\lambda(I)=1$。 [归一化常数的正性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l62-ktypenormsq_pos) · [Lean 源码 · 将单位元代入积分](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=22#L21)

### L28 dsCoeff_polar

若 $p,q\in K$、$z$ 正定且属符号酉群，在 $g=pzq^{-1}$ 的分解中选块对角因子 $pq^{-1}$。其余因子 $qzq^{-1}$ 仍正定，故可用积分的分解无关性。再在紧群积分换元 $k=qu$，得到

$$
\psi_\lambda(pzq^{-1})=
\frac1{c_\Lambda}\int_K
\frac{m_\Lambda(pu)\,\overline{m_\Lambda(qu)}}{m_{-\mu}(u^*zu)}\,du .
$$

[分解无关性的证明](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l67-flenstedjensen_eq_of_accretive) · [Lean 源码 · 选取紧块并作 Haar 换元](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=35#L26)

### L38 dsCoeff_inv

取极分解 $g=kz$，$k\in K$ 且 $z$ 正定。则 $g^{-1}=z^{-1}k^{-1}$，且 $z^{-1}$ 正定。分别用极分解积分公式，$g^{-1}$ 的分子是 $g$ 的分子的共轭。因 $u^*z^{-1}u=(u^*zu)^{-1}$，逆矩阵主子式公式也使分母取共轭。归一化常数相同且为实数，于是 $\psi_\lambda(g^{-1})=\overline{\psi_\lambda(g)}$。 [极分解积分公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l28-dscoeff_polar) · [逆矩阵的权主子式共轭关系](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean#l16-weightminors_unitary_inv) · [Lean 源码 · 在两个极分解中逐项取共轭](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=42#L37)

### L45 dsCoeff_neg

将参数 $l$ 取负时，各正根和反号。由奇偶条件，$\mu$ 和 $\Lambda$ 也逐项反号。反权的主子式乘积满足 $m_{-w}(x)=m_w(x^{-1})$。在极分解公式出现的酉元上，后者又等于 $\overline{m_w(x)}$。因此分子和分母都取共轭，而平方范数归一化相同，给 $\psi_{-\lambda}(g)=\overline{\psi_\lambda(g)}$。 [反权主子式公式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l30-weightminors_neg) · [Lean 源码 · 极分解后换成反权](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=50#L44)

### L54 dsCoeff_of_mem_maxCompactU

若 $k\in K$，块对角部分就是 $k$，因此分母是 $m_{-\mu}(I)=1$。最低 $K$ 型权 $\Lambda$ 优势，$u\mapsto m_\Lambda(ku)$ 具相应的全纯右三角变换律。紧群积分的权投影引理给 $\int_K m_\Lambda(ku)\overline{m_\Lambda(u)}\,du=c_\Lambda m_\Lambda(k)$。除以 $c_\Lambda$ 即得 $\psi_\lambda(k)=m_\Lambda(k)$。 [权投影积分引理](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l191-isholofweightintegral_mul_conj_weightminors) · [Lean 源码 · 在紧群上用全纯权的积分公式](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiBasic.lean&view=source&end=57#L52)
