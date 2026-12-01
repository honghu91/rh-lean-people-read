# 最高权向量与紧型滤过的有限维性

记 $F_s$ 为从 $x$ 生成的滤过，$E_w$ 为指标对列表 $w$ 指定的矩阵单位作用之积。每个 $F_s$ 被同号矩阵单位保持，且任意单位作用将 $F_s$ 送到 $F_{s+1}$。 [滤过的构造及稳定性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l44-glmodulefiltration)

### L19 wordWeight

若起始权为 $\nu$，定义 $\operatorname{wt}_\nu(w)=\nu+\sum_{(a,b)\ {\rm in}\ w}(e_a-e_b)$。列表中重复出现的指标对逐次贡献，空列表的权仍为 $\nu$。 [Lean 源码 · 沿列表累加单位权差](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=20#L17)

### L26 HCParam.exists_highest_vector

设 $W\ne0$ 有限维且被同号 $E_{ab}$ 保持。对角算子在 $W$ 上两两对易，因而有非零公共特征向量。可能的公共特征值组 $\mu$ 是各对角算子的有限谱的直积的子集。选择使 $\operatorname{Re}\sum_a l_a\mu_a$ 最大的一组，并取对应向量 $v$。 [对易算子的公共特征向量](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l97-exists_eigenvector_of_commute) · [Lean 源码 · 在有限谱中取最大值](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=30#L26)

对同号且 $l_a>l_b$ 的 $(a,b)$，交换 $E_{ii}$ 与 $E_{ab}$ 可知，若 $E_{ab}v\ne0$，它是 $W$ 中权为 $\mu+e_a-e_b$ 的特征向量。对应实值增大 $l_a-l_b>0$，与选择矛盾。故所有紧提升算子消去 $v$。 [Lean 源码 · 向量提升导致更大的特征权](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=32#L31)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=32#L26)

### L36 HCParam.IsKHighest.E_word_eq_wordWeight_smul

对角与单位作用满足 $[E_{ii},E_{ab}]=(\delta_{ia}-\delta_{ib})E_{ab}$。对列表归纳，空列表由 $x$ 的权条件给出，添加一个单位作用就在第 $i$ 个权坐标上增加 $\delta_{ia}-\delta_{ib}$。每次改变量绝对值至多为 $1$，因此

$$
E_{ii}E_w x=\operatorname{wt}_\nu(w)_i E_w x,\qquad
|\operatorname{wt}_\nu(w)_i-\nu_i|\le |w|.
$$

[Lean 源码 · 对列表长度归纳](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=39#L36)

### L46 HCParam.IsKHighest.filtration_le_of_word_mem

设 $x$ 为 $K$ 最高向量，$l$ 坐标互异。称子空间 $T$ 对紧下降算子稳定，是指同号且 $l_a<l_b$ 的 $E_{ab}$ 保持 $T$。对任意符号对集合 $R$，取子空间

$$
T_R=\{v:\forall a,b,\ (\varepsilon_a,\varepsilon_b)\in R\implies E_{ab}v\in T\}.
$$

若 $T$ 对下降稳定，则 $T_R$ 也稳定。交换一个紧下降算子和 $E_{ab}$ 时，交换子产出的单位作用仍在原来的符号对内，故作用到 $v\in T_R$ 后落在 $T$。 [Lean 源码 · 验证取逆像后保持紧下降稳定性](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=50#L43)

对零层，取所有含 $x$ 的下降稳定空间的交 $W$。对其中每个 $T$，取同号符号对给出的 $T_R$，它也含 $x$。因为紧对角算子给 $x$ 的倍数，提升算子给零，下降算子保持 $T$。由 $W\subseteq T_R$ 可知每个紧单位作用将 $W$ 送进每个 $T$，故 $W$ 是紧稳定的，$F_0\subseteq W$。 [Lean 源码 · 用全部下降稳定空间的交处理零层](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=54#L51)

归纳时设 $T$ 含 $E_wx$ 对所有 $|w|\le s+1$ 成立。按所有符号对取 $T_R$，其包含 $|w|\le s$ 的作用向量，因为在列表首加一对只增加一层。归纳给 $F_s\subseteq T_R$ 和 $F_s\subseteq T$，故 $F_{s+1}=F_s+\sum E_{ab}F_s\subseteq T$。 [Lean 源码 · 对全部单位作用同时取逆像](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=56#L55)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=56#L46)

### L58 HCParam.IsKHighest.finite_filtration

设酉伴随及 Casimir 下界条件成立。为证明 $F_0$ 有限维，考虑 $F_0$ 中满足 $|w|\le l\cdot(\nu-\operatorname{wt}_\nu(w))$ 的作用向量 $E_wx$。空列表给 $x$。前置一个紧下降算子保持向量在 $F_0$，并使右侧增加整数 $l_b-l_a\ge1$。故这些向量的张成对紧下降稳定。上一条的零层情形说明它张成整个 $F_0$。 [下降稳定空间的判据](#l46-hcparamiskhighestfiltration_le_of_word_mem) · [Lean 源码 · 生成族对下降算子稳定且含 $x$](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=70#L67)

若 $v=E_wx\ne0$ 在这个生成族中，记 $\eta=\operatorname{wt}_\nu(w)$。在 $F_0$ 上 $\Omega_K$ 恒等于 $c_K(\nu)$ 倍恒等算子。紧 Casimir 的范数和中至少有对角算子贡献 $\sum_i\eta_i^2\|v\|^2$，所以 $\|\eta\|^2\le c_K(\nu)$。由 $\|l+\eta\|^2\ge0$ 得

$$
2|w|\le 2l\cdot(\nu-\eta)
\le l\cdot(2\nu+l)+c_K(\nu).
$$

因此可能的非零生成向量来自固定长度上界内的列表。指标对集有限，这些列表只有有限多个，零向量也可加入生成集。 [零层上的 Casimir 值](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l89-glmodulecasimirk_eq_smul_of_mem_filtration) · [Lean 源码 · 由权平方和限制列表长度](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=68#L58)

最后，一个有限维 $F_s$ 经每个 $E_{ab}$ 的像仍有限维。后继层是这些像和 $F_s$ 的有限和，故逐层继承有限维性。 [Lean 源码 · 按后继层的有限和归纳](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source#L70)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean&view=source&end=70#L58)
