# 把下降逐个移过一行的提升

[方块换边如何保持短数据与等变性](/proof/notes?file=src%2FNew%2FExchange%2FGridMove.lean#l242-dataistidyexists_square_move)

### L16 Data.exists_squareLaw_grid

在网格的第 $(a,b)$ 个方块，端点是 $(a,b+1)$ 与 $(a+1,b)$，另两节点是可比较的中间空间。四条边由网格的参数匹配给出。它们的秩和、负号数和满足单方块交换条件，中间较大空间比较小空间多 $2t$ 维。将相应的两组提升角色相乘，并合并扭转的幂，得到单方块交换中的驯角色。其权为两相应无穷位权之和，满足秩的下界。按两个网格分别代入符号及角色公式，得到同一个行列式角色 $\chi$，为方块两边给定边角色乘积的逆。

应用单方块定理，可在任意线性泛函下比较先提升再下降与先下降再提升的点数据值。其比例为 $\kappa/c_\vartheta$，其中 $\kappa$ 与扭转无关，$c_\vartheta\ne0$。$|c_\vartheta|^2$ 等于共同常数乘固定形式的 $L$ 值积，所以平方代价引理给 $c$ 的成本至多为一。[单方块的证明](/proof/notes?file=src%2FNew%2FExchange%2FOneSquare.lean#l59-one_square) · [平方代价的来源](/proof/notes?file=src%2FNew%2FExchange%2FCostOfSquares.lean#l54-dataexists_istamefor_costssquares_one) · [Lean 源码 · 检查网格条件](/?file=src%2FNew%2FExchange%2FRowLadder.lean&view=source&end=34#L13)

### L40 Data.descent_past_gridPathMap

设 $a\le b<m$。原路径从 $(0,m)$ 沿竖边下降到 $(0,b)$，再沿该行水平提升 $a$ 次。额外读出的边集 $w$ 只涉及另一网格，或当前网格位置在 $a$ 及以后、属于第 $b$ 行的边。初始数据在线性作用下满足规定的边角色等变性，并可写成阶数 $n$ 的短点评价和。要把这条路径换为先到 $(a,b+1)$，再在末端下降。

按 $a$ 归纳。$a=0$ 时，下降链的递归定义已把从 $b+1$ 到 $b$ 的下降放在末端，数据和比例可沿用。若 $a$ 增一，先把最后一条水平边加入额外读出的边集，对前 $a$ 条水平边用归纳假设。此时在路径与新水平边之间只剩一个需要换序的下降。用 L16 的方块关系和短数据换边引理换过这个方块。额外 Fourier 块取空，故换边公式只替换该方块的两条边。外侧泛函只依赖 $w$，路径上用到的数据由指定的边决定，因而换边的依赖条件成立。

每过一格，短和阶数增加 $2$，比例分子和分母分别相乘，分母的平方代价加 $1$。所以经过 $a$ 格后得到阶数 $n+2a$ 的数据与成本至多为 $a$ 的分母。应用合成后的等式，得到所要求的末端下降表示。[短数据的定义](/proof/notes?file=src%2FNew%2FExchange%2FGridMove.lean#l62-dataisshortsum "从这组定义或引理的第一条中文小节开始") · [方块换边引理](/proof/notes?file=src%2FNew%2FExchange%2FGridMove.lean#l242-dataistidyexists_square_move) · [Lean 源码 · 路径归纳与代价相加](/?file=src%2FNew%2FExchange%2FRowLadder.lean&view=source&end=62#L36)
