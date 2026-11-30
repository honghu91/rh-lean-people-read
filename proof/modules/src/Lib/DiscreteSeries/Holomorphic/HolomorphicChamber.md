# 全纯室中的离散系列系数

### L16 dsCoeff_eq_holMinors

设指标个数为 $N>0$，顺序 $o$ 把正号指标排在负号之前，且 $w$ 在各符号块内沿 $o$ 弱递减。再设正负块之间满足 $w_a+\gamma\le w_b$，其中 $a$ 为正号、$b$ 为负号，且 $\gamma>500N^3+A+N+1$。定义

$$
l=2w+2\rho_{-o},
$$

其中 $2\rho_{-o}$ 是按 $o$ 的逆序参数选出的全根和。若 $o_a<o_b$ 且两指标同号，$l_a>l_b$，因为块内权弱递减，根和沿 $o$ 严格递减。若异号，则 $l_b-l_a\ge2(\gamma-N)>2(500N^3+A)$，因为各根和坐标的绝对值至多 $N$。根和各坐标和 $N-1$ 同奇偶，故 $l$ 满足大间隙的互异、奇偶及异号间隙三项条件。 [Lean 源码 · 对同号和异号指标分别比较参数](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicChamber.lean&view=source&end=26#L16)

按 $l$ 选出的紧正根与按 $-o$ 选出的紧正根一致，非紧正根方向相反。因此 $2\rho_{-o}=2\rho_c-2\rho_n$。由 $2\Lambda=l+2\rho_n-2\rho_c$ 得 $\Lambda=w$，所以离散系列的系数生成元 $x$ 是权 $w$ 的 $K$ 最高向量。 [最低权的根和公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l123-two_mul_lowestktype) · [Lean 源码 · 求出最低权并取得系数生成元](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicChamber.lean&view=source&end=29#L27)

进一步证明所有 $o_a<o_b$ 的 $E_{ab}$ 都消去 $x$。若有反例，从作用非零者中取 $o_b-o_a$ 最大的一对。它是异号对，因为同号的上三角单位已经消去 $x$。令 $y=E_{ab}x$，其权为 $w+e_a-e_b$。对任一紧提升算子 $E_{cd}$，$E_{cd}y=[E_{cd},E_{ab}]x$。交换子可能产生的单位项是 $E_{cb}$ 或 $E_{ad}$，两者在有效的指标相等条件下均有更大的顺序差，故都消去 $x$。于是 $y$ 是非零 $K$ 最高向量。 [作用列表的权公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean#l36-hcparamiskhigheste_word_eq_wordweight_smul) · [Lean 源码 · 取最大顺序差并用交换子证明最高性](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicChamber.lean&view=source&end=36#L31)

对 $y$ 使用酉 Casimir 的最高权不等式，取权增量 $\nu=e_a-e_b$，得到 $N^3+2+l_a-l_b\ge0$。这与全纯间隙 $l_b-l_a\ge2(\gamma-N)$ 矛盾。故上三角提升算子全消去 $x$，而各对角算子按 $w$ 作用。系数映射的全纯延拓定理给 $\psi_\lambda$ 的全纯权为 $w$。最后用 $\psi_\lambda(1)=1$ 和 $\psi_\lambda(g^{-1})=\overline{\psi_\lambda(g)}$，全纯系数的唯一性公式给出 $\psi_\lambda(g)=\operatorname{holMinors}(\varepsilon,w,g)$。 [最高权的 Casimir 不等式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l174-hcparamiskhighestcasimir_bound) · [系数映射的全纯延拓](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l99-hcparamiskhighestisholofweight_coeffmap) · [全纯系数的主子式公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l67-isholofweighteq_holminorspi_mul) · [Lean 源码 · 排除反例并代入全纯主子式恒等式](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicChamber.lean&view=source&end=39#L34)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicChamber.lean&view=source&end=39#L16)
