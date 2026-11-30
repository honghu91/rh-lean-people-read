# Hodge 上同调中的对角线类

### L21 exists_diagonal_class

取 $X$ 的有限张 $d$ 维 étale 图 $a_i$。由 `EtaleChart.exists_eq_iff_coordinate_eq`，在积图 $a_i\times a_i$ 中有一个元素 $e_i$，使两点在 $X$ 中相等当且仅当 $e_i$ 的像可逆且全部坐标差为零。令 $V_i$ 为将 $e_i$ 反演所得的开图，记坐标差为 $f_{i,j}=x_j\otimes1-1\otimes x_j$ 在该图中的像。于是这些差在 $V_i$ 上切出对角线，且 $a_i$ 中的每个域值点 $z$ 的对角点 $(z,z)$ 都在 $V_i$ 中。

写 $U$ 为对角线补集，并取相对 $U$ 的 Hodge 上同调。对于张成其开像的图，`hodge_excision` 给出向该图坐标环的通用点拉回是同构。在 $V_i$ 上用此同构选取 $\xi_i$，使它在通用点处是 $[df_i/f_i]$，乘数为 $1$。由 `IsLocalSymbol.map`，在 $V_i$ 的任意点上拉回 $\xi_i$，都得到该点处的坐标差符号。

应用 `relFreeAb.exists_glued_class`。取所有包含在某个 $V_i$ 内的 étale 图的开像。两个这样的图的相交仍可用图表示，由 `exists_locus_eq_inf`，且交仍包含在第一个图所在的 $V_i$ 内。在其中一张图上，沿 $V_i$ 的坐标限制得到 étale 坐标，其两块坐标之差切出对角线。由 `hodge_vanishing_along_diagonal`，在平方零通用点上、以坐标差零点为支集的群在次数 $n<d$ 消失。`isCohomEquiv_univPoint` 与切除把这一消失传回图的相对群。再由 `hasZariskiDescent_hodgeCoeff`，所有 $V_i$ 加上 $U$ 满足粘合要求的覆盖条件，因为每个域值点要么在 $U$，要么是某张 $V_i$ 中的对角点。

在 $V_i\cap V_j$ 的图上，两组差在通用点处切出同一对角线。由 `symbolClass_eq_of_cutsOutLocus`，它们给出同一个相对符号。各限制与拉回复合相容，且切除使向这个通用点的拉回单射，故 $\xi_i$ 与 $\xi_j$ 在交上相等。粘合得到 $\delta$，其在 $V_i$ 上限制为 $\xi_i$。

最后对给定的域值点 $z$ 取包含 $(z,z)$ 的 $V_i$。任一代数 $B$ 上的点 $p$ 在该图中由坐标环映射 $\eta$ 表示。沿两个张量嵌入、局部化再接 $\eta$，得到 $\phi,\psi$，分别表示 $p$ 的两个分量。$\delta$ 在 $p$ 的拉回由 $\xi_i$ 的公式给出，符号的第 $j$ 个函数正是 $\phi(x_j)-\psi(x_j)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FDiagonalClass.lean&view=source&end=55#L21)
