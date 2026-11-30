# Howe 的次数归纳

### L13 IsJointHarmonic.howe_argument

令 $\Phi$ 为匹配参数 $l,l'$ 的联合调和多项式，$\Lambda$ 为 $l$ 的最低 $K$ 型。设多项式空间的线性子空间 $G$ 对列的复 Lie 代数作用稳定，且包含 $\Phi$。另外，$G$ 包含行算子 $E_{aa}-\Lambda_a$ 的像和所有紧降算子的像。对行侧紧最高多项式 $Q$，若其权重 $\nu$ 满足 $\nu-\Lambda\notin\operatorname{rootCone}(l)$，还要求所有行 Lie 代数方向作用于 $Q$ 所得的向量属于 $G$。证明 $G$ 等于整个多项式空间。 [Lean 源码 · 全部生成条件](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FHoweArgument.lean&view=source&end=18#L10)

**选择最低遗漏次数的最高向量。** 对总次数上界 $d$ 作强归纳。$d<0$ 时只有零多项式。假设低于 $d$ 的多项式都在 $G$。若有遗漏，次数至多 $d$ 的空间中，$G$ 的 Fischer 正交补非零。它对列的紧算子稳定，因为这些算子保持次数，且其 Fischer 伴随是转置指标的算子。所以可在正交补中选一个非零的列紧最高向量 $P$。同理，行的每个 $E_{aa}-\Lambda_a$ 和紧升算子都把 $P$ 送进这个正交补，因为其伴随把 $G$ 保持在 $G$ 中。根据假设，这些像还在 $G$，所以都是零。于是 $P$ 在行侧的紧最高权恰为 $\Lambda$。 [引用引理 · 有限维紧不变子空间存在最高向量](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean#l26-hcparamexists_highest_vector) · [数学证明 · Fischer 伴随将正交性转给算子像](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean#l100-fischermapsto_perpindegree) · [Lean 源码 · 在有限次数正交补中选取并确定行权重](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FHoweArgument.lean&view=source&end=26#L18)

**消去列和行的 Laplace 算子。** 列侧的 Laplace 项降低次数二，且列作用保持 $G$。因此 Fischer 消失引理使它们全为零。对行侧，按 Laplace 算子的移位最高权引理，只需消去那些本身是紧最高向量的 $Q_{ab}=\mathcal L_{ab}P$，其中两行 $a,b$ 异号，权重为 $\Lambda+e_a-e_b$。

- 若 $e_a-e_b$ 不在根锥中，假设给出 $E_{ba}Q_{ab}\in G$。再用 Fischer 消失引理，由次数归纳和 $P$ 的正交性得到 $Q_{ab}=0$。
- 若 $e_a-e_b$ 在根锥中，把反序向量 $-l$ 代入定义，得 $l_a\ge l_b$，由参数互异，实际为 $l_a>l_b$。写 $\xi_a,\xi_b$ 为中心参数。异号行的间隔使 $\xi_a> |C|-|R|$ 或 $-\xi_b>|C|-|R|$。对前者使用行 $a$ 的正极化条件，对后者使用行 $b$ 的负极化条件。前者令行 $a$ 的负符号变量偏导全为零，后者令行 $b$ 的正符号变量偏导全为零。$Q_{ab}$ 对每列均配对这两种导数，故也为零。

[Laplace 像的移位最高权归约](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean#l90-fischerfocklaplacian_eq_zero_of_iskhighest) · [紧最高向量的变量极化](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l24-polarisation_eq_of_iscompactprimitive) · [用反序向量测试根锥](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l233-hcparamrootcone) · [数学证明 · Fischer 消失与移位最高权](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean#l76-fischerfocklaplacian_eq_zero) · [数学证明 · 中心参数给出极化所需权重符号](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l88-ismatchsign_mul_lowestktype_sub_nonneg) · [Lean 源码 · 由根锥内外两种情形消去每个行 Laplace 项](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FHoweArgument.lean&view=source&end=35#L27)

这样 $P$ 满足初步联合调和的全部条件。匹配参数的唯一性给出 $P=c\Phi$，所以 $P\in G$。因为 $P$ 同时在次数至多 $d$ 的正交补中，只能为零，矛盾。强归纳完成，每个多项式都因总次数有限而属于 $G$。 [数学证明 · 初步联合调和向量唯一到比例](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l107-ismatchunique) · [Lean 源码 · 用唯一性得到正交补矛盾](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FHoweArgument.lean&view=source&end=35#L30)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FHoweArgument.lean&view=source&end=35#L13)
