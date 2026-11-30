# 末层指数与 theta 提升链的内积

带权三角形给出从 $Y_0$ 到 $Y_m$ 的复合提升。把末端写成带层和角色的代数形式时，内积多出一个层指数和权空间维数。层指数的分解会消去三角形 Gram 公式中的权重商。[带权链的 Gram 分解](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l54-istriangleinner_weightedchain_eq)

### L19 Data.stdLevelIndex_lastResLevel_eq

记 $q=N(Q)$ 为扭转模数的范数，$w_j$ 为联合剩余环上秩 $r+jt$ 的一般线性群阶。对每个扭转位点 $v$，记 $q_v$ 为剩余域大小。具有一块 $r$ 和 $j$ 块 $t$ 的抛物子群阶为

$$
P_j(v)=|\mathrm{GL}_r(k_v)|\,|\mathrm{GL}_t(k_v)|^j q_v^{k_j},
$$

其中 $k_j$ 是自由的非对角条目数，与 $v$ 无关。记 $G_a=\prod_{v\in Q}|\mathrm{GL}_a(k_v)|$。末层在固定层位点的约化为单位，在 $Q$ 位点的约化为该抛物子群。联合约化满射，因此末层指数为

$$
[K_0:J_m]=\frac{w_m}{G_r G_t^m q^{k_m}}.
$$

[抛物子群阶](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l163-card_parabolic_blocknumber) · [末端约化层](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l98-datalastreslevel) · [Lean 源码 · 展开约化指数](/?file=src%2FNew%2FExchange%2FChainNorms.lean&view=source&end=36#L25)

第一个辅助提升的层指数为 $c_{\mathrm{aux}}w_1/(G_rG_tq^{k_1})$，其中 $c_{\mathrm{aux}}$ 是固定层位点的稳定子群阶的倒数。设 $\delta$ 为这一辅助提升的 Gram 归一化因子。其定义还要乘 $G_r^2q^{tr}/w_0$。由于 $w_0=w_0(1)G_r$，得到

$$
\delta=\frac{c_{\mathrm{aux}}}{w_0(1)}\,
\frac{w_1}{G_t}q^{tr-k_1}.
$$

在平凡扭转处 $q=G_t=1$，所以 $c_{\mathrm{aux}}/w_0(1)=\delta(1)/w_1(1)$。将这个式子用于末层指数中的 $G_t^{-m}$，再用 $G_r=w_0/w_0(1)$，得

$$
[K_0:J_m]=
Cq^{m(k_1-tr)-k_m}\delta^m\frac{w_m}{w_0w_1^m},
\qquad C=w_0(1)\left(\frac{w_1(1)}{\delta(1)}\right)^m.
$$

[辅助 Gram 因子的定义](/proof/notes?file=src%2FNew%2FExchange%2FCharacterLiftNorm.lean#l79-auxpairgramfactor) · [Lean 源码 · 代入指数和归一化](/?file=src%2FNew%2FExchange%2FChainNorms.lean&view=source&end=37#L16)

### L42 Data.inner_iotaAtLevel

令 $u=C_{0,m}$ 为主网格的带权链，$\iota_\vartheta$ 为限制到最后层角色的代数形式提升。每步型空间的提升乘以相应主同余层的指数。该指数由剩余环一般线性群阶给出，正是 $u$ 的权重。将最后的正定型空间换成代数形式空间，再用层形式内积与 Petersson 内积的比较，得到

$$
\langle\iota_\vartheta x,\iota_\vartheta y\rangle
=[K_0:J_m]\,d\,\langle ux,uy\rangle,
\qquad d=\dim(\text{末端权表示}).
$$

因子 $d$ 是末端 Weyl 基编号的基数。 [层形式内积与 Petersson 内积的比较](/proof/notes?file=src%2FNew%2FExchange%2FAlgebraicPartDefs.lean#l76-levelplaceslevelforminner_eq_petersson) · [代数形式提升的定义](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l141-dataiotaatlevel) · [主同余层的指数](/proof/notes?file=src%2FNew%2FSeesaw%2FGradingsOfY.lean#l183-levelplacescard_gl_levelmodulus) · [Lean 源码 · 换算内积](/?file=src%2FNew%2FExchange%2FChainNorms.lean&view=source&end=47#L39)

### L53 Data.iotaAtLevel_injective

若 $\iota_\vartheta y=0$，L42 对 $x=y$ 给出 $[K_0:J_m]d\|uy\|^2=0$。层指数与非零权表示维数都为正，故 $uy=0$。该链在主网格的公共基空间上单射，因而 $y=0$。线性映射的核为零，得到单射性。 [末层提升的内积公式](/proof/notes?file=src%2FNew%2FExchange%2FChainNorms.lean#l42-datainner_iotaatlevel) · [带权链的单射性](/proof/notes?file=src%2FNew%2FExchange%2FTriangleNorms.lean#l47-istriangleeq_zero_of_weightedchain) · [Lean 源码 · 取自内积后应用链的单射性](/?file=src%2FNew%2FExchange%2FChainNorms.lean&view=source&end=55#L49)
