# 振子表示对的局部对应

给定行、列振子表示 $(\pi,\pi')$ 及联合调和多项式 $\Phi$。以 $\Phi$ 也表示对应的 Fock 向量。写 $e_l$ 为行参数 $l$ 的离散系列核，$e_{l'}$ 为列核。关键向量为 $u=\pi(e_l)\Phi$。 [数学证明 · 振子表示对](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l134-oscillatorpair)

### L27 OscillatorPair.swap

交换两表示时，交换行列参数和符号向量，Fock 双对偶数据中的全局符号取反。原来关于列的振子公式成为交换后的行公式，反过来也成立，因为再交换一次恢复原数据。两表示的可交换性也对称。因此得到 $(\pi',\pi)$ 的振子表示对。 [Lean 源码 · 交换两表示并使用二次交换恒等式](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=27#L24)

### L33 OscillatorPair.re_inner_integratedRep_pos

联合调和性给出行侧最低 $K$ 型的最高权与行参数的大间隔，而且 $\Phi\ne0$ 并被行调和条件要求的偏导消去。振子表示在正定酉矩阵处对此向量的自配对严格为正。离散系列核投影的正性引理给出 $\operatorname{Re}\langle\Phi,\pi(e_l)\Phi\rangle>0$，从而 $u\ne0$。 [数学证明 · 从正定方向自配对推出核投影的正性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l118-re_integratedrep_dskernel_pos) · [Lean 源码 · 代入联合调和性与振子内积](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=35#L31)

### L37 OscillatorPair.isDerivedAction_integratedRep

令 $J(P)=\pi(e_l)v_P$。行、列群的表示算子彼此交换，故列作用可移过行表示积分，得到 $\pi'(g)J(P)=\pi(e_l)\pi'(g)v_P$。行核积分是有界线性算子，因而可以移过曲线求导。列作用在多项式嵌入上的原有导数公式遂给出在 $J$ 下的列 Lie 代数作用，仍是交换后的振子行算子。 [有界算子可移过表示积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l57-map_integratedrep) · [Lean 源码 · 交换表示再搬运导数](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=41#L37)

### L50 OscillatorPair.integratedRep_fix

假设两秩均为正。记行、列秩为 $n,m$，振子数据中的标量为 $\gamma,\gamma'$。设 $f$ 在列群上带指定算子范数幂次可积，且 $f*e_{l'}=e_{l'}$。要证明 $\pi'(f)u=u$。由 L37，$u$ 保持列侧的最低 $K$ 型最高权。对交换后的两群同理，$u'=\pi'(e_{l'})\Phi$ 保持行侧最低 $K$ 型最高权，且由正性二者都非零。

**比较两个 Casimir。** 设 $A_{ac},B_{ac}$ 为振子的升降算子，$N=\sum_{a,c}A_{ac}B_{ac}$。对行 Casimir $\Omega_R=\sum_{a,b}E_{ab}E_{ba}$ 展开，异号行的公共符号平方为 $1$。把 $B_{bc}$ 移过 $A_{bd}$ 时产生对角修正，合计 $nN$。加上行标量项，得 $\Omega_R=Q+(n+2\gamma)N+n\gamma^2$，其中 $Q$ 是四次的正规排序项。列作用先把 $-B_{ac}A_{ad}$ 排成 $-A_{ad}B_{ac}$，标量相应成为 $\gamma'-n$。于是列 Casimir 为 $Q+(m-2(\gamma'-n))N+m(\gamma'-n)^2$，四次项重排指标后相同。故

$$
\Omega_C-\Omega_R
=(m+n-2\gamma-2\gamma')N+m(\gamma'-n)^2-n\gamma^2.
$$

行对角权重给出 $N\Phi=(\sum_a\Lambda_a-n\gamma)\Phi$。设差算子在 $\Phi$ 上的实标量为 $D$。投影后，行核把行 Casimir 换成其参数值 $c(l)$。结合 L37，$u$ 的列 Casimir 特征值为 $c(l)+D$。交换后同理，$u'$ 的行 Casimir 特征值为 $c(l')-D$。 [升降算子的对易关系](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l15-canonical_commutation) · [投影后的指定 Casimir 值](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l95-integratedrep_dskernel_casimir) · [Lean 源码 · 展开行列 Casimir 并消去四次项](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=67#L53)

**用两侧刚性决定特征值。** 若 $c(l)+D\ge c(l')$，最低紧型及 Casimir 的刚性定理直接适用于 $u$。若 $c(l)+D\le c(l')$，则 $c(l')-D\ge c(l)$，对非零 $u'$ 用同一刚性引理得到 $c(l')-D=c(l)$，所以 $u$ 也满足所需的下界。最后以 $f*e_{l'}=e_{l'}$ 应用核固定引理，即得 $\pi'(f)u=u$。 [数学证明 · 非零最高向量的 Casimir 刚性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l195-eq_casimirvalue_of_ge) · [数学证明 · 用卷积条件固定向量](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l185-integratedrep_fix_of_iskhighest) · [Lean 源码 · 交换两侧验证固定引理的下界](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=61#L47)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=67#L50)

### L72 OscillatorPair.exists_bump_integratedRep_eq

给定多项式 $P$。继续记 $J(P)=\pi(e_l)v_P$、$u=J(\Phi)$。用测试函数定义平滑算子

$$
G(\alpha)=\int \alpha(g^{-1})\pi'(g)u\,dg
$$

从列群的光滑紧支撑函数出发，考虑多项式子空间 $M=J^{-1}(\operatorname{im}G)$。要证 $M$ 是全空间。

对列群的实 Lie 代数方向，沿 $\exp(tY)$ 平移上式。把导数移到测试函数的右导数上，仍有光滑紧支撑测试函数。结合 L37，再按复线性扩张，$M$ 对列复 Lie 代数作用稳定。又有某光滑紧支撑 $\alpha$ 满足 $\alpha(\cdot^{-1})*e_{l'}=e_{l'}$。由 L50，$G(\alpha)=u$，故 $\Phi\in M$。 [平滑映射的导数移到测试函数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FBumpConvolution.lean#l43-hasderivat_smear) · [选择固定离散系列核的紧支撑测试函数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l71-hcparamhaslargegapexists_bump_conv_dskernel) · [Lean 源码 · 证明列稳定性并放入联合调和多项式](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=86#L72)

核投影对根锥外的行紧最高多项式的整条群轨道都为零。沿实 Lie 代数方向求导，再复线性扩张，故相应 Lie 代数作用所得也在 $\ker J$。对行紧降算子与 $E_{aa}-\Lambda_a$，行核的分部积分把算子转到参数 $-l$ 的核生成向量上，并加一个负号。这个生成向量被对应的紧升算子消去，对角权重为 $-\Lambda_a$。因此这两种像也都在 $\ker J$，从而都在 $M$。现在 $M$ 满足 Howe 次数归纳的全部假设，所以 $P\in M$，即存在 $\alpha$ 使 $J(P)=G(\alpha)$。 [根锥外的核投影消失](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l101-integratedrep_eq_zero_of_notmem_rootcone) · [核投影的分部积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l80-exists_integration_by_parts) · [数学证明 · Howe 的次数归纳](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FHoweArgument.lean#l13-isjointharmonichowe_argument) · [Lean 源码 · 核对行侧消失条件并推出生成公式](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=89#L81)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FLocalThetaCorrespondence.lean&view=source&end=89#L72)
