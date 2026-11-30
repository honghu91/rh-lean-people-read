# 双网格的秩、符号与参数匹配

把网格标记 $z$ 视为 $0$ 或 $1$。$z=0$ 对应 $V$，$z=1$ 对应 $Z$。以下固定一个无穷位，写 $w_l=w_l(\tau)$、$\varsigma_p=\mathrm{rowParameter}(\tau,p)$、$h=2h_2$。

### L18 Data.GridIndex

先从行指标集 $R$ 增加 $z$ 个单点指标，得到基础块。再增加 $i$ 个大小为 $t+z$ 的块和 $j$ 个大小为 $t-z$ 的块。指标是这些有限块的依次不交并。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=19#L16)

### L23 Data.gridNumber

对 $z=0$ 使用 $R$ 的给定编号 $0,\ldots,r-1$。对 $z=1$ 保持原编号并把额外指标编号为 $r$，得到对应的有限序双射。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=24#L21)

### L28 Data.gridBlockEquiv

对 L18 中两次增块依次使用按块拆分的双射，给出基础编号、第一族块及块内编号、第二族块及块内编号三个部分。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=28#L26)

### L32 Data.entrySign_eq

符号是 $(-1)^{o+a+\min((a-o)^+,j)}$。当 $j=0$ 时，递归每增加一层偏移就反转该符号，恰合指数增加 $1$。其余情形由定义给出该幂。按指数奇偶性，奇数取 $-1$，偶数取 $1$。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=33#L30)

### L37 Data.gridSigns

基础块中编号为 $p$ 的行取 L32 的符号，其中 $a=(p+1-k)^+$。两个新增块族都取正号。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=38#L35)

### L43 Data.gridParam

基础块给 $2\varsigma_p$。第一族第 $l$ 块的第 $b$ 项取 $2w_l+t-1-2b$。第二族第 $l$ 块的第 $b$ 项取 $t-1-2(w_{o+l}+z)-2b$，这里 $l$ 从 $1$、$b$ 从 $0$ 开始。对 $Z$ 全部加 $1$。对 $V$ 全部减去 $(i+j)\bmod2$，使这些值具有相应秩的参数奇偶性。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=46#L40)

### L50 Data.signsY

$Y_j$ 取 $V$ 的零偏移节点 $(0,j)$。由 L32，基础行编号 $p$ 的符号为负恰在 $p-k-j$ 是非负偶数时。新增块为正号。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=50#L48)

### L54 Data.paramY

在 L43 取 $z=o=i=0$。所得参数的基础块是 $2\varsigma$，新增块为按 $-w_l$ 居中的等差数列，最后统一减去 $j\bmod2$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=54#L52)

### L60 Data.gridWeight

在大小为 $n$ 的指标集上，网格字符的权为 $\lfloor(n+\mathbf1_{c=\mathrm{false}})/2\rfloor-w_{l+1}$。因此两种布尔值分别取半秩的下整与上整。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=60#L58)

### L64 Data.gridHarmonic

使用两端节点的符号、网格字符权和参数，逐无穷位选取联合调和多项式，再取乘积。布尔值 $d$ 为真时，对两端参数均取负后再选。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=66#L62)

### L70 Data.card_gridIndex

沿 L28 分别计数，基础块有 $r+z$ 项，两族新增块有 $i(t+z)$ 和 $j(t-z)$ 项，相加即为节点秩。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=71#L68)

### L73 Data.card_neg_gridSigns_eq_sum

沿 L28 枚举指标时，两族新增块的负号数为零。基础块中每遇到一个符号为 $-1$ 的编号就计 $1$。因此负向维数等于对 $0\le p<r+z$ 求这些指示值的和。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=75#L73)

### L81 Data.card_neg_gridSigns

取 $o=0$。当 $a\le j$ 时，L32 的指数为 $2a$。当 $a>j$ 时，负号等价于 $a-j$ 为奇数。基础行中正的 $a$ 从 $1$ 到 $m-1+z$ 各出现一次，因为 $k+m=r+1$。于是所数的是 $1,\ldots,m-1+z-j$ 中的奇数，结果为 $\lfloor((m-j)^++z)/2\rfloor$，空区间时也为零。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=83#L79)

### L86 Data.gridSigns_zero

在原点 $Z_{0,0}$ 的原行沿用 $Y_0$ 的编号和符号。新增行编号 $r$，故 $a=r+1-k=m$。因 $m$ 为偶数，这一行取正号。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=87#L85)

### L91 Data.gridDiagEquiv

L70 表明 $Z_{j,j}$ 比 $V_{j,j}$ 多一维。由 L81，负向维数之差为 $1$ 当且仅当 $\min(j,m)$ 奇，因为 $m$ 偶。给 $V_{j,j}$ 增加一条符号为 $(-1)^{\min(j,m)}$ 的线，便和 $Z_{j,j}$ 有相等的正、负维数。分别在正组、负组取双射即可。$j=0$ 时使用定义中的恒等编号。[Lean 源码 · 构造](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=95#L89)

### L99 Data.gridDiagEquiv_spec

若 $j\le m$，新线的符号 $(-1)^{\min(j,m)}$ 就是 $(-1)^j$。L91 的选取逐坐标保号，$j=0$ 的情形由 L86 给出，故沿逆双射拉回的符号等于 $Z_{j,j}$ 的符号。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=101#L97)

### L105 Data.card_gridIndex_mod_two

$t=5r$ 为奇数，所以 $r$ 为奇数。$Z$ 的基础块秩 $r+1$ 与每个新增块大小 $t\pm1$ 均为偶数。$V$ 的秩 $r+(i+j)t$ 模 $2$ 等于 $1+i+j$ 模 $2$。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=106#L105)

### L108 Data.w_add_gap_le

固定无穷位时，$w_b-w_a=(b-a)h$。若 $a<b$，则倍数至少为 $1$。若 $a+1<b$，则至少为 $2$。代回得到所述间距。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=109#L108)

[Lean 源码](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=111#L108)

### L116 Data.gridSigns_eq_one

取 $o=0$ 且 $j\ge m$。由 $p<r+z$ 和 $k+m=r+1$，基础编号给出的 $a=(p+1-k)^+$ 至多为 $m$。因而 $a\le j$，L32 的指数为 $2a$，所有基础行均取正号。新增行已取正号。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=117#L116)

### L121 Data.hasGap_gridParam

设 $o=0$ 或 $i=0$。先看公共平移前的值。基础块的中段是步长 $2$ 的连续偶数，尾段的值为 $h-2w_{a+1}$，其中 $a=(p+1-k)^+$。各新增块也是步长 $2$ 的等差列，中心为 $2w_l$ 或 $-2w_{o+l}$，偏离中心至多 $t+2$。连续中心相差 $2h$，基础块的尾项在相邻负中心的中点。尺度界使 $h>t+2$，且各权中心远离基础中段。因此这些列互不重叠，所有参数互异。公共平移给出的奇偶性与 L105 的秩相符。

异号间隙只需核对负基础行。尾段若 $o\le a\le o+j$，L32 的指数为 $2a$，故该区域均为正行。负基础行的尾项与最近的新增负中心至少隔 $3h$，减去块的最大偏移仍至少隔 $2h$。基础尾项之间若不同，其距离至少为 $2h$。基础中段同号，与权中心和尾段的距离由 $w_l$ 的尺度下界给出，也满足异号距离要求。公共平移不改变距离，故双倍参数满足 $\mathrm{HasGap}(h)$。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=124#L119)

### L128 Data.gridParam_interlace

令 $U$ 为 $-Z_{m,m}$ 的参数多重集，$V$ 为 $V_{m,m}$ 的参数多重集。几类区间互不相交，因为相邻权相差 $h$，而每个新增块的半宽至多 $t+1<h-1$。从大到小合并两组参数，具体顺序如下。

- 正中心 $2w_l$ 处，$V$ 项为 $2w_l+t-1,2w_l+t-3,\ldots,2w_l-t+1$，$U$ 项各落在相邻两项之间。这个区间以 $V$ 开始并以 $V$ 结束。每个区间上方有一个 $U$ 基础尾项 $2w_l+h-1$，来自 $-Z$ 基础编号 $a=l$。
- 在中段，$V$ 项为 $k-2,k-4,\ldots,2-k$，$U$ 的中段是这些值各减 $1$。中段上方还有一个 $U$ 基础尾项 $2w_1-h-1$，来自 $a=0$。
- 负中心 $-2w_l$ 处，$U$ 项为 $-2w_l+t,-2w_l+t-2,\ldots,-2w_l-t$，$V$ 项各落在相邻两项之间。这个区间以 $U$ 开始并以 $U$ 结束。每个区间上方有一个 $V$ 基础尾项 $h-2w_l$。

正中心按 $l=m,\ldots,1$ 出现，负中心按 $l=1,\ldots,m$ 出现。将上述区间与尾项拼合，整列从 $U$ 开始，且 $U,V$ 严格交替。对任意阈值 $x$，只数大于 $x$ 的项便取了该合并序列的一个前段，其中 $U$ 计数减去 $V$ 计数只能是 $0$ 或 $1$。Lean 等价地用截断后的等差项数公式逐块计算。[Lean 源码 · 计数证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=140#L126)

### L142 Data.abs_gridParam_le

当 $i,j\le m$ 且偏移为零时，每个权中心和基础尾项所用的下标至多为 $2m$。由 L43，其绝对值至多 $2w_{2m}+t+2$，中段的绝对值至多 $k$。尺度界把这些量都压到 $10w_{2m}$ 以下。最后由 $w_{2m}\le2b$ 及上取整得到 $\lceil20b\rceil$ 的界。[整数权上界](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l40-dataw_le_two_mul_b) · [Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=144#L142)

### L146 Data.card_gridIndex_le

两下标都不超过 $m$。由 L70，秩至多 $r+1+2mt$，而 $n_m=k+m(t+1)=r+1+mt$，所以秩至多 $2n_m$。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=147#L146)

### L149 网格指标非空

由 L70，基数至少为 $r>0$，因此每个节点的指标类型都有元素。[Lean 源码 · 实例](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source#L149)

### L154 Data.paramsCorrespond_grid

考虑从旧节点到新节点的一条边。记两秩为 $n_0,n_1$，新块的大小 $q=n_1-n_0$。横向增加正中心的块，同时两端参数取负，令 $\epsilon=-1$。纵向增加负中心的块，两端参数保留，令 $\epsilon=1$。记边的权所用的 $w_{l+1}$ 为 $W$，令

$$
\delta(n)=n-2\left\lfloor\frac{n+\mathbf1_{c=\mathrm{false}}}{2}\right\rfloor .
$$

若旧、新网格参数记为 $P_0,P_1$，新一端的中心化参数为 $F_1=\epsilon P_1+2W+\delta(n_0)$，旧一端为 $F_0=-\epsilon P_0-2W-\delta(n_1)$。所有旧指标在新节点都有对应指标。若为 $Z$，两秩都偶，且公共平移相同，故 $F_1=-F_0$。若为 $V$，L105 给出相邻两秩的奇偶性翻转。把 L43 的公共平移和此处条件中的 $c$ 代入，同样有 $\epsilon(P_1-P_0)=\delta(n_1)-\delta(n_0)$，所以 $F_1=-F_0$。

对横向边，旧项的值都低于新正中心 $2W$ 一个尺度间隔，故在取负并中心化后 $F_1>q$。两端同一旧指标的符号相同。对纵向边，基础行符号恰在 $a>o+j$ 时翻转。这些行使用 $w_{a+1}$，比新块的 $W=w_{o+j+1}$ 至少大 $h$，所以 $F_1<-q$。其余基础行及旧新增块有 $F_1>q$，且符号保持。因而每个匹配对用两端符号乘 $F_1$ 后均大于 $q$。

只有新块无原像。逐项代入 L43 后，其中心化参数从 $-(q-1)$ 到 $q-1$ 按步长 $2$ 排列，故各项绝对值严格小于秩差 $q$。两端参数的 $\mathrm{HasGap}$ 由 L121 给出，再用 L146 和尺度不等式将间隙放宽到联合调和匹配的阈值。这样验证了两侧的匹配或未匹配条件。[Lean 源码 · 两端间隙](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=161#L151) · [Lean 源码 · 按指标匹配](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=165#L162)

[Lean 源码](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=165#L154)

### L167 Data.paramsCorrespond_first_arrow

设 $i+j<m$。比较偏移 $i+1$、有 $j$ 个负块的节点 $A$，与偏移 $i$、有 $j+1$ 个负块的节点 $B$，两者均在首行。设 $W=w_{i+1}$，$q=t-z$。$B$ 多一个中心 $-2W$ 的块，其他负块按中心逐一对应，基础编号也一一对应。两端都取负参数和互补权 $\delta_n=n-\mathrm{gridWeight}(\neg z,i,n)$。

具体地，写 $\Delta(n)=n-2\lfloor(n+z)/2\rfloor$。在从 $A$ 到 $B$ 的匹配中，$B$ 的中心化参数是 $-P_B-2W-\Delta(n_A)$，$A$ 的是 $P_A+2W+\Delta(n_B)$。由 L105 与两端公共平移公式，这两个值在对应指标处互为负数。基础行符号恰在 $a\le i$ 时翻转，此时 $B$ 的中心化值小于 $-q$。其余对应指标的符号相同，中心化值大于 $q$。多出的首个块的中心化值绝对值至多 $q-1$。因此从 $A$ 到 $B$ 满足匹配。交换两端后，同一对的中心化值仍满足相同符号不等式，未匹配块移到另一端但绝对值界相同，故反向也满足。两端间隙沿用 L154 中的间隙估计及取负保持间隙。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FGridParameters.lean&view=source&end=176#L167)
