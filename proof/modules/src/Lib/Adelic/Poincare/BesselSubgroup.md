# Bessel 子群、单根和与同余层

沿用有序标架 $e_0,\ldots,e_{\varrho-1},z$、对偶向量 $e_a^*$ 和中间块。下文写 $H,S,U,U_0$ 表示同一个酉群中的 Bessel 子群。等级 $\ell(i)$ 随标架指标递增，中间块等级为 $\varrho$，对偶块反向排序。

### L18 Shape.Form.besselH

取地板子群 $H_{\mathfrak s.n}$，即固定每个 $e_a,e_a^*$ 与 $z$ 的酉群元素。  [地板子群的列条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l66-shapeformgt) [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source#L18)

### L22 Shape.Form.besselS

取 $Q_{\mathfrak s.n}$。在标架的列中，对角项为 $1$，所有等级不低于该列的非对角项为 $0$。  [一般标架单三角子群](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l78-shapeformunitrigroup) [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source#L22)

### L26 类型类实例 L26

分裂 Gram 矩阵由 Hermitian 中间块 $T$ 和双曲对的单位配对组成，故自身 Hermitian。把 $T^{-1}$ 代入同样的分裂构造，所得矩阵与原矩阵相乘为单位，因为双曲块自身相逆，中间块乘积为 $TT^{-1}=I$。因此 $\operatorname{splitGram}(T)$ 可逆。  [分裂构造保持互逆关系](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l79-splitgram_mul) [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=27#L26)

### L32 frameImage_mul_of_mem_agreeWithOneOn

假设 $g$ 在 $\mathrm{floorOf}(j)<\mathfrak s.n$ 的列上等于单位矩阵。标架各列都符合这一条件。取该列 $j$ 时，$(xg)_{ij}=\sum_kx_{ik}\delta_{kj}=x_{ij}$。逐列相等，就得到 $\operatorname{frameImage}(xg)=\operatorname{frameImage}(x)$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=33#L32)

### L37 frameMatrix_mul_besselH

由 $h\in H$ 可以将 L32 应用于 $x=s,g=h$。再从保持不变的标架列中只取标架行，即 $\operatorname{frameMatrix}(sh)=\operatorname{frameMatrix}(s)$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=38#L37)

### L40 besselU0_sup_besselH_le_besselS

$U_0$ 是 $U$ 的子群，$U$ 中的元素满足标架单三角条件，故 $U_0\le S$。固定标架各列的 $H$ 也满足同一条件。$S$ 是子群，所以包含二者生成的子群 $U_0\vee H$。  [幺幂子群与地板子群的包含判据](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l118-mem_unitrigroup_of_mem_besselu) ·  [地板子群的包含](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l143-mem_unitrigroup_of_mem_floorgroup) [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=41#L40)

### L43 besselS_le_normalizer_besselU

先证 $S$ 的矩阵按等级分块上三角。严格在对角块下方的项，若列属于标架的低等级部分，由 $Q_{\mathfrak s.n}$ 的列条件为零。若列在中间块或对偶块而仍严格低于该行的等级，则该行为某 $e_a^*$。对偶行判据说，这一行偏离单位矩阵的列只可能是 $e_b^*$ 且 $b<a$，这些列的等级都严格高于该行。因此在后一情形该项也为零。$U$ 是全体块上单三角矩阵在酉群中的部分。块上三角可逆矩阵及其逆共轭均保持块上单三角条件，因而 $S$ 正规化 $U$。  [对偶行判据](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l235-unitrigroup_dual_row) ·  [分块三角矩阵的共轭引理](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean#l132-conj_mem_unitriangular) [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=46#L43)

### L50 simpleRootSum

设标架的第 $i$ 个向量为 $f_i$。在标架方阵中取相邻项 $s_{f_i,f_{i+1}}$ 并求和，得到 $\sigma(s)$。标架只有一项时，这是空和。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source#L50)

### L52 simpleRootSum_mul

取 $h,u\in S$。展开 $(hu)_{f_i,f_{i+1}}$。若中间指标 $k$ 的等级不超过 $i$，$h_{f_i,k}$ 由标架列条件等于 $\delta_{f_i,k}$。若其等级至少为 $i+1$，$u_{k,f_{i+1}}=\delta_{k,f_{i+1}}$。等级是整数，故和式只保留 $k=f_i$ 和 $k=f_{i+1}$ 的两项，其值分别是 $u_{f_i,f_{i+1}}$ 和 $h_{f_i,f_{i+1}}$。对 $i$ 求和得 $\sigma(hu)=\sigma(h)+\sigma(u)$。  [标架的等级恰为其位置](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l151-besselframe_castsucc "从这组定义或引理的第一条中文小节开始") [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=55#L52)

### L57 inv_mul_simpleRootSum_mem

同余层成员条件给出所有 $g^{-1}(u-I)$ 的矩阵元都在子环 $Q$。所取的相邻标架指标互异，故单位矩阵在这些位置的项为 $0$。因此 $g^{-1}u_{f_i,f_{i+1}}\in Q$。把 $g^{-1}$ 分配到和式各项，再用 $Q$ 对加法封闭即可。  [酉同余层的成员条件](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l104-unitarylevel) [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=60#L57)

### L62 simpleRootSum_eq_zero_of_mem_besselH

$h\in H$ 固定各标架列，故其相邻非对角项全为 $0$，所以 $\sigma(h)=0$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=63#L62)

### L65 besselH_apply_eq_or

给定 $u\in U$、$h\in H$。若 $h_{ij}=\delta_{ij}$，第二个分支成立。否则，固定双曲对给出的行列条件迫使 $i,j$ 都在中间块。此时在乘积 $(uh)_{ij}=\sum_k u_{ik}h_{kj}$ 中，双曲块指标 $k$ 的 $h_{kj}$ 全为零。对其余 $k$，$u$ 的中间对角块是单位块，故和式为 $h_{ij}$，第一个分支成立。  [地板子群的行列条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l86-mem_floorgroup "从这组定义或引理的第一条中文小节开始") ·  [幺幂子群中的中间单位块](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l169-apply_inr_of_mem_besselu) [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=66#L65)

### L68 mem_unitaryLevel_of_besselU_mul

设 $uh$ 属于同余层。依 L65，$h$ 的每项或者与 $uh$ 同位相等，或者与 $I$ 同位相等。故 $h$ 的矩阵元整，且 $g^{-1}(h-I)$ 的每项也在 $Q$。要验证 $h$ 的逆也整，注意 $h^{-1}\in H\le S$，L43 给出 $u'=h^{-1}u^{-1}h\in U$，而 $(uh)^{-1}=u'h^{-1}$ 属于同一同余层。对 $u',h^{-1}$ 用 L65，得到 $h^{-1}$ 各项整。两侧矩阵的整性给出 $h\in\operatorname{GL}_n(Q)$，连同前面的同余条件得出结论。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean&view=source&end=73#L68)
