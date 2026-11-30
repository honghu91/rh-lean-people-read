# 标架的层子群、幺幂子群与 Weyl 元

设空间有 $\varrho$ 对双曲基向量 $e_a,e_a^*$，下标从零计。余下部分为 $X_0$ 与最后的标架向量 $z$，记完整标架为 $f_1,\ldots,f_{\varrho+1}$。

## 基指标与 Weyl 元

### L17 floorOf

给同一双曲对 $e_a,e_a^*$ 标上层数 $a$，给 $z$ 标上 $\varrho$，给 $X_0$ 的基向量标上 $\varrho+1$。 [Lean 源码 · 按基指标分配层数](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=17#L15)

### L21 oppositeIndex

对偶指标交换每一对的 $e_a,e_a^*$，固定中间部分的指标。 [Lean 源码 · 对偶指标的定义](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=21#L19)

### L27 orbitPoint

第 $b$ 层轨道点定义为 $g^{-1}f_{b+1}$。在矩阵坐标里，它是 $g^{-1}$ 的相应标架列。 [Lean 源码 · 取逆矩阵的指定列](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=27#L26)

### L29 floorOf_level_cases

记 $t_i$ 为基指标的层数，$\ell_i$ 为三角排序中的级数。若 $i=e_a$，则 $t_i=\ell_i=a$。若 $i=e_a^*$，则 $t_i=a$、$\ell_i=2\varrho-a$，两者之和为 $2\varrho$。中间部分的级数统一为 $\varrho$，其层数为 $\varrho$ 或 $\varrho+1$。 [Lean 源码 · 按三种基指标比较层数和级数](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=31#L29)

### L35 oppositeIndex_spec

两次交换给回原指标。两个配对指标的层数同为 $a$，级数之和为 $a+(2\varrho-a)=2\varrho$。中间指标固定，其级数也是 $\varrho$。 [Lean 源码 · 对偶指标的三个恒等式](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=37#L35)

### L40 splitGram_eq_ite_oppositeIndex

若行或列在双曲部分，则标准分裂 Gram 矩阵只将该基向量与其对偶配对，配对值为 $1$。因此这一项恰是对偶指标相等的指示值。 [Lean 源码 · 双曲 Gram 块中的矩阵项](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=41#L39)

### L45 weylOn

对每个满足选择条件且 $p(a)$ 为单位的双曲层，以 $e_a\mapsto p(a)e_a^*$、$e_a^*\mapsto\overline{p(a)}^{-1}e_a$ 定义线性变换，其余基向量固定。交叉配对因 $\overline{p(a)}\overline{p(a)}^{-1}=1$ 而保持，自配对仍为零。不同层间的配对及中间块也保持。把 $p(a)$ 换成其共轭得到逆变换，故构成酉元。 [Lean 源码 · 逐列定义变换、逆和等距性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=50#L43)

### L54 weylElem

长度 $l$ 的 $w_p$ 在满足 $a<l$ 的双曲对上作上一条的交换，系数取单位 $p_a$。 [Lean 源码 · 选取前 $l$ 层](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=54#L52)

### L58 floorWeyl

单层 Weyl 元只在第 $l$ 对上作交换，系数为 $c$。当该对不存在或 $c$ 不是单位，选择条件为空，因此是单位元。 [Lean 源码 · 只选择第 $l$ 层](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=58#L56)

### L60 inverse_star_unit

因 $\bar u\,\overline{u^{-1}}=1=\overline{u^{-1}}\,\bar u$，$\bar u$ 的环逆就是 $\overline{u^{-1}}$。 [Lean 源码 · 共轭保持单位元的逆](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L60)

## 子群及其稳定子

### L66 Shape.Form.GT

$H_l$ 是逐点固定所有层数小于 $l$ 的基向量的酉群子群。成员的这些矩阵列与单位矩阵相同。 [Lean 源码 · 用指定的矩阵列定义稳定子](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=66#L64)

### L70 Shape.Form.unipotentBelow

把层数小于 $l$ 的基向量保留原级数，并把其余向量合并到级数 $\varrho$ 的中间块。在该分块次序下取上单位三角矩阵与酉群的交，得到 $\mathcal N_{<l}$。 [Lean 源码 · 压缩余空间的级数以定义幺幂子群](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=71#L68)

### L74 floorUnipotent

第 $l$ 层幺幂群为 $\mathcal N_l=H_l\cap\mathcal N_{<l+1}$，既固定更早的层，又满足新层的单位三角条件。 [Lean 源码 · 两个子群的交](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=74#L73)

### L78 Shape.Form.unitriGroup

在 $l\le\varrho+1$ 时，$Q_l$ 要求前 $l$ 个标架向量在其前缀上受上单位三角作用。具体地，若列指标 $j$ 的层数与级数都小于 $l$，则所有 $\ell_i\ge\ell_j$ 的项等于单位矩阵同项。$l>\varrho+1$ 时，把单位三角条件施于全部列。 [Lean 源码 · 选择带单位三角条件的矩阵项](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=79#L76)

### L86 mem_floorGroup

展开稳定子，$g\in H_l$ 等价于对每个层数小于 $l$ 的列指标 $j$、每个行指标 $i$，都有 $g_{ij}=I_{ij}$。 [Lean 源码 · 展开固定列的条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L86)

### L88 floorGroup_apply

若列 $j$ 的层数小于 $l$，直接用定义。若行 $i$ 的层数小于 $l$ 且 $i$ 在双曲部分，则其对偶向量 $e_{i^\vee}$ 也被 $g^{-1}$ 固定。保形式给 $h(e_{i^\vee},g e_j)=h(g^{-1}e_{i^\vee},e_j)=h(e_{i^\vee},e_j)$。该配对正提取第 $i$ 个坐标，故这一行也与单位矩阵相同。 [Lean 源码 · 用对偶列固定性推出行条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=91#L88)

### L93 mem_unipotentBelow

用 $\lambda_l(i)$ 表示压缩后的级数。成员条件逐项为 $\lambda_l(j)\le\lambda_l(i)\Rightarrow g_{ij}=I_{ij}$，即分块下三角为零且对角块为恒等。 [Lean 源码 · 展开分块单位三角条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=94#L93)

### L96 mem_unitriGroup

展开 $Q_l$ 定义。当 $\ell_j\le\ell_i$，且 $j$ 的层数和级数都小于 $l$ 或 $l>\varrho+1$ 时，条目 $g_{ij}$ 必须与 $I_{ij}$ 相同。这些条目条件也足以给成员关系。 [Lean 源码 · 展开标架前缀的矩阵条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=97#L96)

### L99 floorOf_besselFrame

若 $b<\varrho$，标架第 $b+1$ 项是 $e_b$，层数为 $b$。若 $b=\varrho$，该项为 $z$，层数也是 $b$。 [Lean 源码 · 分普通标架向量和最后向量](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L99)

### L107 orbitPoint_eq_iff

等式 $g^{-1}f_{b+1}=e$ 两侧乘 $g$，等价于 $ge=f_{b+1}$，因为 $g$ 与 $g^{-1}$ 互逆。 [Lean 源码 · 对轨道等式乘以逆映射](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=108#L107)

### L110 mem_unitriGroup_succ_iff

设 $s\in H_b$。$Q_{b+1}$ 的前缀条件中，较早标架列已经固定。新的标架列为 $f_{b+1}$，在级数小于 $b$ 的行上，其非对角项已由 $H_b$ 的行条件为零。$Q_{b+1}$ 给所有其余行的单位列条件，正等价于 $sf_{b+1}=f_{b+1}$，也等价于轨道点固定。 [Lean 源码 · 比较两组列条件中唯一新增的标架列](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=112#L110)

### L114 inv_mul_mem_of_orbitPoint_eq

题设的轨道等式为 $\sigma f_{b+1}=\tau f_{b+1}$，故 $\sigma^{-1}\tau f_{b+1}=f_{b+1}$。乘积在 $H_b$ 内，上一条遂给 $\sigma^{-1}\tau\in Q_{b+1}\cap H_b$。 [Lean 源码 · 将同一轨道点转成稳定子成员](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=116#L114)

### L118 mem_unitriGroup_of_mem_besselU

Bessel 幺幂群在完整级数下满足所有单位三角条目条件。$Q_l$ 要求的只是其中一部分，故每个 Bessel 幺幂元都属于 $Q_l$。 [Lean 源码 · 限制单位三角条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L118)

### L122 unipotentBelow_eq_besselU

若 $l\ge\varrho$，所有双曲对都保留原级数，所有中间指标的原级数本来就是 $\varrho$。压缩级数与原级数逐项相同，故两组单位三角条件完全一致。 [Lean 源码 · 比较两种级数](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=122#L120)

### L124 unipotentBelow_le_besselU

压缩级数把中间的一段合为 $\varrho$，仍保持原来的弱次序。凡原级数满足 $\ell_j\le\ell_i$，也有 $\lambda_l(j)\le\lambda_l(i)$。因此压缩后的单位三角条件蕴含原级数的条件。 [Lean 源码 · 按指标比较两套单位三角条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L124)

### L126 unipotentBelow_le_unitriGroup

$\mathcal N_{<j}$ 包含于 Bessel 幺幂群，后者又包含于每个 $Q_l$。合并两个包含即得结论。 [Lean 源码 · 通过完整的 Bessel 幺幂群比较](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L126)

### L128 unitriGroup_anti

随 $l$ 增大，需满足单位三角条件的列只会增加。因此较大的层指标给较小的子群。 [Lean 源码 · 比较前缀中的条目集合](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L128)

### L130 floorGroup_anti

若 $l\le l'$，固定所有层数小于 $l'$ 的列，必固定其中层数小于 $l$ 的列。因此 $H_{l'}\subseteq H_l$。 [Lean 源码 · 按列包含比较稳定子](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L130)

### L132 floorGroup_zero

没有层数小于零的基指标，故固定列的要求为空，$H_0$ 是全群。 [Lean 源码 · 消除空的列限制](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L132)

### L134 floorGroup_eq_bot

所有基指标层数至多 $\varrho+1$。若 $l\ge\varrho+2$，成员必须固定每一列，故只能是单位元。 [Lean 源码 · 单位矩阵的逐列判定](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=135#L134)

### L138 unitriGroup_top_eq_besselU

在 $l=\varrho+2$，$Q_l$ 定义中的完整单位三角分支成立，对每个列指标都施加相应条件，恰是 Bessel 幺幂群。 [Lean 源码 · 展开顶端的完整三角条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=138#L137)

### L140 unitriGroup_inf_floorGroup_last

在 $H_\varrho$ 内，前 $\varrho$ 个双曲对均固定。与 $Q_{\varrho+1}$ 相交，再要求最后的标架向量 $z$ 固定。于是正好固定层数小于 $\varrho+1$ 的所有列，得到 $H_{\varrho+1}$。 [Lean 源码 · 结合同一层的稳定子条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=141#L140)

### L143 mem_unitriGroup_of_mem_floorGroup

若列指标的层数和级数都小于 $l$，则其层数小于 $l$，$H_l$ 已固定整列。如果 $l>\varrho+1$，则 $H_l$ 固定所有列。所以两种分支都给 $Q_l$ 的条件。 [Lean 源码 · 由固定列得到要求的单位三角项](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L143)

### L145 eq_one_of_mem_floorGroup_inf

若 $j\le l$，在 $H_l$ 中较早的层全固定，剩余部分在 $\mathcal N_{<j}$ 的级数中又是同一个中间块，因此整块恒等。若 $l\ge\varrho$，$H_l$ 固定所有双曲对，余下空间同样处在一个级数块内。结合两条件，矩阵每个条目都与恒等相同。 [Lean 源码 · 固定的行列与单位中间块共同确定矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=146#L145)

### L148 floorUnipotent_superdiag_eq_zero

设 $s\in\mathcal N_l$，考察第 $a,a+1$ 个相邻标架坐标的超对角项。若 $a<l$，第 $a$ 行由 $H_l$ 的早层行条件固定。若 $a>l$，两个标架坐标在 $\mathcal N_{<l+1}$ 中都属于中间对角块，非对角项为零。因此只有 $a=l$ 时可能有贡献。 [Lean 源码 · 分较早行与中间块两种情形](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=149#L148)

### L151 conj_mem_unipotentBelow

$\sigma\in H_l$ 在较早层为恒等，在其余级数合成的中间块中作用，故在压缩分块下为块对角。以可逆块对角矩阵共轭上单位三角块阵，零块保持零，单位对角块保持单位。因此 $\sigma g\sigma^{-1}$ 仍属 $\mathcal N_{<l}$。 [Lean 源码 · 块对角共轭保持单位三角条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=152#L151)

### L154 conj_mem_floorUnipotent

若 $\sigma\in H_{l+1}$，则 $\sigma\in H_l$。用它共轭保持 $H_l$，也由上一条保持 $\mathcal N_{<l+1}$。故保持两者之交 $\mathcal N_l$。 [Lean 源码 · 分别检查交中的两个条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=156#L154)

### L158 superdiag_conj_eq

在 $a<l$ 时，$s\in H_{l+1}$ 固定标架超对角项涉及的第 $a$ 行及第 $a+1$ 列，故 $(sgs^{-1})_{a,a+1}=g_{a,a+1}$。在 $a\ge l$ 时，两个坐标都属于 $\mathcal N_{<l}$ 的中间块。共轭仍在该幺幂群，所以两边的非对角项都为零。 [Lean 源码 · 早层项保持，中间块项为零](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=162#L158)

## 轨道向量与矩阵坐标

### L168 splitGram_col

若 $i$ 在双曲部分，第 $i$ 列只在其对偶行取 $1$，其余为零。因此它是对偶指标处的单位列。 [Lean 源码 · 读出双曲 Gram 矩阵的一列](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=169#L168)

### L171 splitGram_mulVec_pair

在双曲部分，第 $i$ 行和第 $i$ 列都只在对偶位置非零且取 $1$。因此向量由左或右与 Gram 矩阵相乘，在 $i$ 处都读出原向量的对偶坐标。 [Lean 源码 · 分别代入矩阵乘列与行乘矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=173#L171)

### L175 inclMatrix_val_mulVec

包含矩阵把层数至少为 $l$ 的坐标嵌回全空间。若 $i$ 在这些指标中，求和恰有一项，得到 $u_i$。若不在其中，该行全为零。 [Lean 源码 · 包含矩阵的逐行求和](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=177#L175)

### L181 inclMatrix_mulVec_floor_block

设 $l\le\varrho$ 且 $s\in H_l$。若行层数不小于 $l$，对已经补零的向量乘 $s$ 时，只用层数不小于 $l$ 的列，正是 $s$ 的剩余主块。若是早层行，$H_l$ 的行条件使输出仍为零。故先嵌入再乘 $s$，等于在剩余块中相乘再嵌入。 [Lean 源码 · 分保留行与补零行比较](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=184#L181)

### L188 floorGroup_apply_besselFrame

在 $s\in Q_{b+1}$ 中，$sf_{b+1}$ 是 $f_{b+1}$ 加上较早标架向量的线性组合。对 $\sigma\in H_b$，这些较早向量被固定。因此 $\sigma s f_{b+1}$ 与 $\sigma f_{b+1}$ 只可能在较早层坐标有差异。又 $\sigma f_{b+1}$ 在较早层坐标为零，故它由 $\sigma s f_{b+1}$ 截取层数至少 $b$ 的坐标得到。 [Lean 源码 · 将早层的矩阵项从求和中去掉](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=191#L186)

### L193 floorWeyl_mem_floorGroup

单层 Weyl 元只改变第 $l$ 对，固定所有层数小于 $l$ 的列，故在 $H_l$ 中。 [Lean 源码 · 检查较早列保持](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L193)

### L195 commute_weylOn

所有被选的双曲层都小于 $l$，故 $\operatorname{weylOn}$ 只作用在这些早层。$s\in H_l$ 在早层为恒等，且早层的行也为单位行，所以保持余空间。两变换在彼此作用的分块上都是恒等，因而可交换。 [Lean 源码 · 在置换后的指标上比较乘积](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=198#L195)

### L200 weylElem_zero

长度零没有选中的双曲层，所有基向量固定，故 $w_0=1$。 [Lean 源码 · 空选择给单位元](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L200)

### L202 weylElem_succ

长度 $l+1$ 的作用在前 $l$ 层与长度 $l$ 的作用相同，在第 $l$ 层多出系数 $p_l$ 的单层交换，其余层都固定。三个区域逐列对照，即为单层 Weyl 元乘原来的 Weyl 元。 [Lean 源码 · 把新层因子拆出](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=203#L202)

### L205 weylElem_update

长度 $l$ 的定义只读取 $p_a$ 的 $a<l$ 部分。因此改变第 $l$ 个参数，矩阵各项均保持。 [Lean 源码 · 未选层的参数不参与矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=206#L205)

### L208 commute_weylElem

长度 $l$ 时各选中层都小于 $l$，直接应用 Weyl 元与 $H_l$ 的交换引理。 [Lean 源码 · 代入选择条件 $a<l$](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L208)

### L210 weylElem_star

把每个 $p_a$ 换成 $\bar p_a$ 后，再在同一个双曲对作一次交换，系数分别与原系数相消。其他坐标都固定，因此这正是原 Weyl 元的逆。 [Lean 源码 · 比较逆矩阵的双曲对分块](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L210)

### L212 weylElem_mul_left_comm

$s\in H_l$ 与 $w_p$ 交换，所以由结合律 $w_p(sg)=s(w_pg)$。逆元 $w_p^{-1}$ 也与 $s$ 交换，对它应用同样的结合律。 [Lean 源码 · 对 Weyl 元及其逆重排乘积](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=214#L212)

### L219 frameGram_eq_form_orbitPoint

标架对角项为 $h(f_{b+1},\sigma\tau^{-1}f_{b+1})$。因 $\sigma$ 保形式，将两变量同时乘 $\sigma^{-1}$，得到 $h(\sigma^{-1}f_{b+1},\tau^{-1}f_{b+1})$，即两个轨道点的配对。 [Lean 源码 · 用等距性把作用移到第一变量](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=221#L216)

### L223 frameGram_floorWeyl

单层 Weyl 元把第 $a$ 个 $e_a$ 送到 $c e_a^*$。因为 $h(e_a,e_a^*)=1$，相应的标架对角项是 $h(e_a,c e_a^*)=c$。 [Lean 源码 · 展开单层 Weyl 元并取配对](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=224#L223)

### L226 level_le_or_exists_dual

非对偶指标的级数是早层指标自身或 $\varrho$。所以若某指标级数大于 $\varrho$，它必为 $e_b^*$，其实际层数仍是 $b$。 [Lean 源码 · 根据级数识别对偶指标](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=227#L226)

### L229 unipotentBelow_mulVec_apply

设 $g\in\mathcal N_{<j}$，向量 $v$ 在较早的对偶坐标 $e_b^*$ 上为零。要比较 $(gv)_i$ 与 $v_i$，看 $g-I$ 的第 $i$ 行。若 $i$ 在剩余层，压缩后的级数为 $\varrho$。若其原级数大于 $\varrho$，压缩级数也至少为 $\varrho$。两种情况下，可能非零的列都必须有更大的压缩级数，因而是较早的对偶列。这些列乘上的 $v$ 坐标为零，所以该行输出保持。 [Lean 源码 · 用压缩级数消去逐项差值](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=231#L229)

### L235 unitriGroup_dual_row

设 $s\in Q_j$、$a<j$。$s^{-1}$ 也在 $Q_j$，故 $s^{-1}e_a=e_a+\sum_{b<a}c_be_b$。由保形式，

$$
(s e_k)_{e_a^*}
=h(e_a,s e_k)
=h(s^{-1}e_a,e_k).
$$

额外的 $e_b$ 项只与对应的 $e_b^*$ 配对，因而除了更早对偶列，第 $e_a^*$ 行都与单位矩阵相同。 [Lean 源码 · 把逆元的普通列条件转为对偶行条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=238#L233)

### L240 unitriGroup_mulVec_dual

由上一条，第 $e_a^*$ 行与单位行之差只支撑在更早的 $e_b^*$ 列。若向量在这些列处的坐标全为零，差的乘积为零，故 $(sv)_{e_a^*}=v_{e_a^*}$。 [Lean 源码 · 在矩阵向量乘法中去掉提前出现的对偶列](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=242#L240)
