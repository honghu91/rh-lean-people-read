# Green 尖型函数的初等分量

### L16 charpoly_eq_pow_of_isNilpotent

设 $P$ 为首一不可约多项式，且 $P(g)$ 幂零。扩域到代数闭包后，每个 $g$ 的特征值 $x$ 都令 $P(x)$ 成为 $P(g)$ 的特征值，故 $P(x)=0$。所以 $g$ 的特征多项式的每个不可约因子与 $P$ 有公共根，从而等于首一的 $P$。次数为 $\dim_k V$，得到 $\operatorname{charpoly}(g)=P^{\dim_k V/\deg P}$。Lean 用多项式代换后特征多项式的整除关系完成同一步。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean&view=source&end=21#L15)

### L26 Hall.IsCuspidal.exists_charpoly_eq_pow

设底域 $k$ 有限，$F$ 为尖型类函数，且 $F(g)\ne0$。若 $\dim V=0$，特征多项式是 $1$，可取任一首一不可约多项式的零次幂。否则选特征多项式的一个首一不可约因子 $P$，对 $P(g)$ 取稳定的核像分解 $V=W\oplus U$。在 $W$ 上 $P(g)$ 幂零，在 $U$ 上可逆。因 $P$ 是特征多项式的因子，$P(g)$ 非可逆，所以 $W\ne0$。由于 $g$ 与 $P(g)$ 交换，两部分都由 $g$ 保持。

假如 $U\ne0$，固定对角块 $g_W,g_U$，改变从 $U$ 到 $W$ 的上三角块。Sylvester 映射 $S\mapsto g_WS-Sg_U$ 是单射。若某 $S$ 在核中，则对充分大的 $N$ 有 $P(g_W)^N S=SP(g_U)^N$。因左端为零且右侧复合的 $P(g_U)^N$ 可逆，得 $S=0$。有限维性使该映射满射，因而每个这样的上三角矩阵均可沿剪切换基化为块对角矩阵。它们全与 $g$ 共轭。对上三角块作平均便得到 $F(g)$，但两个块维数均非零时，尖型条件给出平均为零。这一矛盾推出 $U=0$，再用 L16 得特征多项式为 $P$ 的幂。 [尖型条件的块平均表述](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l218-halliscuspidal) · [块上三角算子的相似类平均公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FMackeyFormula.lean#l253-hallblockaverage_simclassof) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean&view=source&end=45#L23)

### L47 greenCuspidal_congr

设 $C_\eta,C_{\eta'}$ 为两个 Green 尖型函数。假设对扩域 $K$ 中每个满足源码中根轨道条件的 $z$ 均有 $\eta'(z)=a\eta(z)$。该条件要求 $z$ 的 Frobenius 迭代恰按重数列出全部特征根，并在 $\dim V$ 次迭代后回到 $z$。在特征多项式不是单个不可约多项式的幂的共轭类上，由 L26 两函数均为零。在 $\operatorname{charpoly}(g)=P^j$ 的情形，展开 Green 函数的 Hall 和。每个涉及 $\eta(z)$ 或 $\eta'(z)$ 的 $z$ 都是 $g$ 的特征根，因为对稳定子空间及商空间取特征多项式后，它们的乘积是原特征多项式。

由不可约根的 Frobenius 轨道公式，以任一这样的 $z$ 为起点，迭代 $\dim V$ 次列出全部特征根及重数，并在第 $\dim V$ 次返回 $z$。故前提允许逐项替换 $\eta'(z)=a\eta(z)$。Hall 和的其他因子不变，将公共标量提出得到 $C_{\eta'}(g)=aC_\eta(g)$。[根轨道和重数](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean#l90-aroots_pow_eq_frobenius_orbit) · [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean&view=source&end=54#L47)
