# 从整矩阵配对到局部截面相配

### L14 IsPartner.mem_matchingPairs

设 $\chi$ 驯，$(\Phi,\Psi)$ 在整一般线性群上满足配对等式，并假设 $\Psi$ 局部常值。两边支持在本原块上。本原列集是整群的连续像，因而紧且开闭。对于行数据，在整群上用 $k\mapsto\chi(\det k)\Psi(y_k)$ 表示 $\Phi(x_k)$。右边在整群上局部常值，且同一 $x_k$ 上的值相同。对任一取值，其补集在紧整群上的原像闭，沿 $k\mapsto x_k$ 的像仍闭。因此 $\Phi$ 在本原行块上也局部常值，再延拓零值得到两边均为紧支撑的局部常值数据。[本原矩阵的开闭性](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l60-tamelocalcharisclopen_primitive) · [Lean 源码 · 从整群传递局部常值性](/?file=src%2FNew%2FExchange%2FPartnersMatch.lean&view=source&end=19#L14)

对任意可逆补全 $k$，局部截面各自只在唯一的本原化陪集上有贡献。取相应基变换 $g,u$，使 $x_k^{\mathsf T}g$ 和 $y_k u$ 本原。令 $j=k\operatorname{diag}(u,(g^{\mathsf T})^{-1})$，则 $x_j=g^{\mathsf T}x_k$、$y_j=y_k u$。先用 $x_j$ 本原选一个整补全。此补全的前列与 $y_j$ 都是同一核的本原整列基。两组基的换基矩阵和逆可分别用它们的整左逆算出，所以换基在整一般线性群中。由此 $(x_j,y_j)$ 有整补全，且此补全的行列式等于 $\det j$，因为行、列块固定后两补全相差单位对角块的三角矩阵。

可在这个整补全上使用原配对等式。再代入 $\det j=\det k\det u/\det g$，得到

$$
\chi(\det g)\Phi(x_j)=\chi(\det k)\chi(\det u)\Psi(y_j).
$$

左、右分别是行和列的本原化局部截面乘所需角色，即 $\breve\Phi(x_k)=\chi(\det k)\breve\Psi(y_k)$。这完成局部截面相配性的证明。[本原化的单项截面](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l55-localsection_of_primitive) · [Lean 源码 · 同时补全并比较行列式](/?file=src%2FNew%2FExchange%2FPartnersMatch.lean&view=source&end=26#L19)

[Lean 源码](/?file=src%2FNew%2FExchange%2FPartnersMatch.lean&view=source&end=26#L14)
