# 双曲分层计算中的矩阵尺度

记 $\varrho$ 为双曲平面数，$n=\varrho+1$，$k=\dim X_0$。用 $e_a,e_a^*$ 表示第 $a$ 对双曲基向量。层数对这对向量同为 $a$，级数则按从原各向同性方向到对偶方向的顺序排列。 [双曲层数的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l17-floorof)

### L15 Size

尺度由底环的子集族 $B_i$ 给出。每层含 $0,1$，在取负和取共轭下稳定。相乘时层指标相加，至多 $\mathfrak s.r+1$ 项的同层和至多升一层。Gram 矩阵及其逆逐项在 $B_1$。 [Lean 源码 · 尺度的五类条件](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=22#L13)

### L29 weylRatio

给定两个 Weyl 参数组 $p,q$，取群元 $w_q^{-1}w_p$，长度用同一个 $j$。 [Lean 源码 · Weyl 元之比](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=29#L27)

### L31 coe_weylRatio

两个 Weyl 元都在前 $\min(j,\varrho)$ 个双曲对上交换基向量。因此一个再乘另一个的逆后，每条基方向回到自身。其对角值在 $e_a$ 上为 $p_a/q_a$，在 $e_a^*$ 上为 $\overline{q_a/p_a}$。其他方向的值为 $1$。 [Lean 源码 · 逐对计算对角项](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=34#L31)

### L36 weylRatio_inv

由乘积求逆，$(w_q^{-1}w_p)^{-1}=w_p^{-1}w_q$，即交换两个参数组。 [Lean 源码 · 取逆](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source#L36)

### L41 card_succ_le_floorOf

设 $a<\varrho$。层数至少为 $a+1$ 的指标保留中间块的 $k+1$ 个基方向，以及尚未移去的 $\varrho-(a+1)$ 个双曲对，每对两个方向。因此总数为 $k+1+2(\varrho-a-1)$。 [Lean 源码 · 从中间块和剩余双曲对计数](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=42#L38)

### L47 Size.vecsOfSize

一个向量有大小 $i$，指所有坐标都属于 $B_i$。 [Lean 源码 · 向量的逐项尺度](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=47#L46)

### L50 Size.HasMatSize

矩阵有大小 $i$，指每个矩阵项都属于 $B_i$。 [Lean 源码 · 矩阵的逐项尺度](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=50#L49)

### L54 Size.IsHead

对单位序列 $p$，记 $D_l=\prod_{a<l}p_a$。称其满足长度 $j$ 的首段条件，指每个 $0\le l\le j$ 都有 $D_l^{-1}\in B_1$。 [Lean 源码 · 首段乘积的逆所满足的条件](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=54#L52)

### L59 Size.IsHead.star_head

共轭与有限乘积及单位求逆相容。对每个 $D_l^{-1}$ 取共轭仍在 $B_1$，所以共轭序列也满足首段条件。 [Lean 源码 · 将共轭移入乘积](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source#L59)

### L61 Size.mem_ofSize_mono

若 $i\le j$，将任意 $x\in B_i$ 与 $B_{j-i}$ 中的 $1$ 相乘，就得到 $x\in B_j$。 [Lean 源码 · 用乘以 $1$ 放宽尺度](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=62#L61)

### L64 Size.sub_mem_ofSize

若 $x,y\in B_i$，则 $-y\in B_i$。对两项和 $x+(-y)$ 用求和条件，得到 $x-y\in B_{i+1}$。 [Lean 源码 · 取负并用两项和](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=65#L64)

### L67 Size.HasMatSize.mono

对矩阵的每一项应用 $B_i\subseteq B_j$，便把矩阵的大小从 $i$ 放宽到 $j$。 [Lean 源码 · 逐项使用包含](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=68#L67)

### L70 Size.HasMatSize.one

单位矩阵的每项为 $0$ 或 $1$，所以它在每个大小层中。 [Lean 源码 · 单位矩阵的逐项界](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source#L70)

### L72 Size.HasMatSize.sub

两个大小为 $i$ 的矩阵作差时，逐项用标量相减的尺度界，得大小 $i+1$。 [Lean 源码 · 矩阵相减升一层](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=73#L72)

### L75 Size.dotProduct_mem_ofSize

假设 $v$ 的全部坐标有大小 $j$，且 $v_a\ne0$ 处的 $w_a$ 有大小 $i$。每项乘积 $w_av_a$ 属于 $B_{i+j}$，零坐标处也成立。按基方向求和只升一层，故点积属于 $B_{i+j+1}$。 [Lean 源码 · 利用非零坐标处的界](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=77#L75)

### L79 Size.HasMatSize.mulVec

矩阵乘向量的每项是矩阵一行与该向量的点积。对每行应用上一结论，得大小 $i+j+1$。 [Lean 源码 · 逐行计算矩阵乘向量](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=80#L79)

### L82 Size.HasMatSize.mul

矩阵积的每列是左矩阵乘右矩阵的一列，故大小为 $i+j+1$。 [Lean 源码 · 逐列应用矩阵乘向量的界](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=83#L82)

### L85 Size.det_mem_ofSize

设阶数 $j\le\varrho$，矩阵有大小 $7$。对 $j$ 归纳。空矩阵行列式为 $1$，有大小 $0$。正阶时沿首行展开，每项是大小 $7$ 的矩阵项与大小 $8(j-1)$ 的子式的积，取负不增加大小。求和再升一层，得到行列式的大小 $8j$。 [Lean 源码 · 第一行展开及归纳](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=88#L85)

### L92 Size.adjoint_apply_mem_ofSize

设 $JX=Y^*J$。在求 $(Y^*J)$ 的第 $b$ 列时，只涉及 $J_{kb}\ne0$ 的行 $Y_{k,\cdot}$。这些行大小为 $i$，$J$ 的项大小为 $1$，故目标列大小至多 $i+2$。再乘大小为 $1$ 的 $J^{-1}$，增加至多 $2$，给 $X_{ab}$ 大小 $i+4$。 [Lean 源码 · 两个 Gram 矩阵的乘法开销](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=97#L90)

### L99 Size.HasMatSize.inv

酉元 $x$ 满足 $Jx^{-1}=x^*J$。若 $x$ 的每行有大小 $i$，伴随逐项界给 $x^{-1}$ 大小 $i+4$。 [Lean 源码 · 酉逆用伴随公式](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=101#L99)

### L103 Size.row_mem_ofSize_of_dual_frame

固定矩阵 $X$ 的一行。初始已有大小 $d$ 的列是层数至少为 $j$ 的列及所有非对偶列。对每个编号 $a<j$ 的对偶列，题设给出大小 $c$ 的向量 $w$，其中 $Xw$ 有大小 $d$，且 $w$ 在 $e_b^*$、$b\le a$ 上除 $e_a^*$ 坐标为 $1$ 外全为零。设已从大到小回代 $i$ 步，已有界的各项大小为 $D_i=d+(c+3)i$。下一列 $k=e_a^*$ 对应的 $w-e_k$ 只可能在已有界的列上非零。 [Lean 源码 · 按倒序选择下一对偶列](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=110#L103)

$w-e_k$ 的大小为 $c+1$。该行与它的点积大小为 $D_i+c+2$。用

$$
X_{mk}=(Xw)_m-\bigl(X(w-e_k)\bigr)_m
$$

并用 $(Xw)_m$ 大小为 $d$，减法给新界 $D_i+c+3$。已有的列也可用这个放宽界，故归纳成立。 [Lean 源码 · 回代并增加 $c+3$](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=110#L106)

### L115 Size.hasMatSize_one_sub_inv

设 $u\in\mathcal N_{<j}$，$r$ 是大小为 $1$ 的自共轭单位。写 $Z=r^{-1}(I-u)$、$Y=r^{-1}(I-u^{-1})$，酉条件给 $JY=Z^*J$。假设对每个编号 $a<j$ 的对偶列，有满足上一条坐标条件的 $w$，且 $w,Zw$ 均有大小 $c$。将层数至少为 $j$ 的指标的级数压到 $\varrho$。回代的起点列 $k$ 的压缩级数至多为 $\varrho$。若 $J_{tk}\ne0$，则行 $t$ 的压缩级数至少为 $\varrho$，因为 Gram 矩阵配对双曲对偶方向，或在压缩后的中间块内配对。幺幂三角条件使 $Z$ 的这些行在起点列上为零。用逐行回代得这些整行有大小 $c+(c+3)j$，由 Gram 伴随界得 $Y$ 的起点列有大小 $c+4+(c+3)j$。 [压缩分级的幺幂三角条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l93-mem_unipotentbelow) · [Lean 源码 · 三角零项、逐行回代和 Gram 伴随](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=125#L119)

改用 $w'=uw=w-rZw$。由于 $r$ 有大小 $1$，这个向量有大小 $c+2$。幺幂对偶行三角形状保留所需的首坐标，且 $Yw'=-Zw$ 有大小 $c$。对 $Y$ 再回代 $j$ 步，每步增加 $(c+2)+3$，得到大小 $c+4+(2c+8)j$。 [幺幂作用保留首个非零对偶坐标](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l240-unitrigroup_mulvec_dual) · [Lean 源码 · 用 $uw$ 回代逆元差](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=125#L112)

### L133 Size.minor_mul_dual_mem_ofSize

设 $a<j\le\varrho$，且 $s,\eta$ 同属第 $j$ 层的上三角群。取大小为 $1$ 的 $K_1=sg$ 和 $K_2=\eta w_p^{-1}g$。则 $K_1K_2^{-1}=s w_p\eta^{-1}$ 有大小 $1+(1+4)+1=7$。取前 $a+1$ 个原双曲列，行取前 $a$ 个对偶行及给定的行 $i$。$\eta^{-1}$ 在这些原列张成的子模上是行列式一的三角变换，因而可从所取行列式中去掉。 [Lean 源码 · 用两个大小为一的点构造子式](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=143#L131)

$w_p$ 把原列 $e_b$ 送到 $p_be_b^*$。在 $s$ 的前 $a$ 个对偶行上，由幺幂行结构所得子矩阵三角且对角为 $1$，最后一项给 $s_{i,e_a^*}$。因此所取子式等于 $D_{a+1}s_{i,e_a^*}$。用行列式尺度界得 $8(a+1)\le9n$。 [Lean 源码 · 三角行列式和对偶列](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=146#L140)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=146#L133)

### L150 Size.minors_mem_ofSize

$D_0=1$ 已有界。对 $D_l$ 且 $l>0$，取 $a=l-1$ 和 $i=e_a^*$。该对偶行的对角元为 $1$，上一条便给 $D_l$ 本身大小 $9n$。 [Lean 源码 · 用对偶对角项提取首段乘积](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=154#L148)

### L158 Size.head_entries_mem_ofSize

首段条件给 $D_a^{-1},D_{a+1}^{-1}$ 大小为 $1$。利用 $p_a=D_{a+1}D_a^{-1}$、$p_a^{-1}=D_aD_{a+1}^{-1}$，两个参数大小至多 $9n+1\le10n$。类似地，用 $D_{a+1}^{-1}$ 乘带权列的上界，得到 $s e_a^*$ 的每项也有大小 $10n$。 [Lean 源码 · 移去首段乘积并控制三类项](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=164#L156)

### L168 Size.hasMatSize_of_isHead

进一步设 $s\in\mathcal N_{<j}$ 且参数组满足首段条件。在逆元差的回代引理中取 $r=1$、$w=e_a^*$。由对偶列上界，$sw$ 有大小 $10n$，故 $w$ 与 $(I-s)w$ 都可取大小 $c=10n+1$。回代给 $I-s^{-1}$ 大小 $c+4+(2c+8)j$。与单位矩阵作差后再乘大小为 $1$ 的 $sg$，得到 $g=s^{-1}(sg)$ 的大小至多 $c+7+(2c+8)j\le60n^2$，这里用到 $j\le\varrho=n-1$。 [Lean 源码 · 回代去掉左侧幺幂元](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=174#L166)

$w_p^{-1}$ 的非平凡项是 $p_a$ 或 $p_a^{-1}$ 及其共轭，大小至多 $10n$。再乘 $g$，大小至多 $60n^2+10n+1\le99n^2$。 [Lean 源码 · 将 Weyl 元再乘到 $g$ 上](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=174#L168)
