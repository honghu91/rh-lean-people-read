# 网格原点的最低 K 型权

### L13 Data.exists_isSteep

固定网格选择 $z\in\{0,1\}$ 和一个无穷位 $\tau$。用网格编号排列原点的 $N=r+z$ 个坐标。前 $k-1$ 个坐标对应 $\mathrm{InitIndex}(0)$，余下 $m+z=2\varrho+2+z$ 个坐标按原编号排列。这个编号与 $\tau$ 无关。前一块符号全正，后一块的符号从 $+1$ 开始交替。

记两倍的 Harish–Chandra 参数为 $l_a=2\mathrm{rowParameter}(\tau,a)+z$，最低 $K$ 型权为 $\Lambda_a$。由最小型权的根计数公式，$L_a=l_a-2\Lambda_a$ 是其余坐标给出的有符号和，对每项取 $\pm1$。故 $|L_a|\le N$。在首块，$l_a$ 严格按编号下降，且该块全正。于是 $b<a$ 的同号坐标各贡献 $-1$，$a<b<k-1$ 的同号坐标各贡献 $1$。末块的交替符号和为 $z$，因为 $m$ 偶。因此

$$
L_a=k-2-2a+z=l_a \quad (a<k-1),
$$

末个等号用 $k$ 偶，故首块 $\Lambda_a=0$。[最低型权的根计数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l123-two_mul_lowestktype) · [Lean 源码 · 网格重编号与首块的精确修正](/?file=src%2FNew%2FExchange%2FSteepParameters.lean&view=source&end=27#L13)

在末块，令 $j=a+2-k\ge1$。有 $\Lambda_a=h_2-w_j(\tau)+(z-L_a)/2$。相邻 $w_j$ 至少相差 $h$，而两个修正的差至多 $N$，故 $\Lambda_a$ 严格递减。记 $B=w_0(\tau)$。由 $w_1\ge B+h$、$h=2h_2$ 及秩界，$\Lambda_a\le -B$。由 $j\le h$、$w_h\le2B$ 和 $|L_a|\le N$，得 $\Lambda_a\ge-3B$。这些范围、单调性、符号与首块的零权，正是 $\mathrm{IsSteep}$ 的全部条件。[权间隔](/proof/notes?file=src%2FNew%2FExchange%2FGridParameters.lean#l108-dataw_add_gap_le) · [Lean 源码 · 核对区间和单调性](/?file=src%2FNew%2FExchange%2FSteepParameters.lean&view=source&end=29#L19)

[Lean 源码](/?file=src%2FNew%2FExchange%2FSteepParameters.lean&view=source&end=29#L13)
