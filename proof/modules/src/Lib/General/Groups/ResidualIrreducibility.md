# 驯惯性本征值与整矩阵张成

### L13 IsLatticeIn.span_eq_top_of_tame_pair

通过格数据，$u(g)$ 经系数嵌入及基变换给出 $R(g)$。因系数嵌入单射，$R$ 中的矩阵等式可拉回 $u$。沿剩余域约化得表示 $\tau$。特征多项式与基变换及系数约化相容，故 $\bar\zeta$ 是 $\tau(\gamma)$ 的特征值，取非零特征向量 $v$。

由 $R(\phi^{-1}\gamma\phi)=R(\gamma)^q$ 归纳得 $R(\gamma\phi^i)=R(\phi^i\gamma^{q^i})$。约化后，$v_i=\tau(\phi)^i v$ 是特征值 $\lambda_i=\bar\zeta^{q^i}$ 的非零特征向量。范数等于 $1$ 的差在剩余域非零，所以这些 $\lambda_i$ 两两不同。当 $0\le i<|n|$ 时，$(v_i)_i$ 线性无关，因个数等于秩而为一组基。

考察 $|n|^2$ 个矩阵 $\tau(\phi^a\gamma^b)$，其中 $0\le a,b<|n|$。若其线性组合系数为 $c_{a,b}$ 且和为零，则在 $v_i$ 上有
$$
\sum_a\left(\sum_b c_{a,b}\lambda_i^b\right)\tau(\phi)^a v_i=0.
$$
对固定 $i$，外层向量是原特征基经可逆算子 $\tau(\phi)^i$ 的像，故括号内各项为零。于是对每个 $a$，次数低于 $|n|$ 的多项式 $\sum_b c_{a,b}X^b$ 在 $|n|$ 个互异点消失，只能为零。故这些约化矩阵线性无关。原矩阵在标准矩阵基下的系数方阵的行列式约化非零，从而在 $O$ 中可逆，故原矩阵已构成整矩阵代数的基。这证明 $u(G)$ 的张成是全部。

最后在 $i=|n|$ 时，利用 $R(\gamma^{q^{|n|}})=R(\gamma)$，前述等式说明 $R(\phi^{|n|})$ 与 $R(\gamma)$ 交换。其逆也与 $R(\gamma)$ 交换，并与 $R(\phi)$ 交换。拉回格后，$u(\phi^{-|n|})$ 与刚证明构成基的所有矩阵交换，故与全部矩阵交换。矩阵代数的中心是标量矩阵，由此得到 $\alpha$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGroups%2FResidualIrreducibility.lean&view=source&end=41#L13)
