# 带权陪集求和的 Hecke 迹公式

### L15 trace_eq_weighted_sum

对每个 $i$ 定义 $J_i:W\to M$，要求其在函数空间的像为
$$
(\iota J_i v)(g)=\sum_{\gamma\in S_i(g)}\rho(\gamma)v .
$$
这是有限和。将 $g$ 左乘 $e(\delta)$，陪集条件给 $S_i(e(\delta)g)=\delta S_i(g)$，所以函数按 $\rho(\delta)$ 等变。将 $g$ 右乘 $K$ 的元素，陪集条件不变。$g\in D$ 时集合为空，故函数为零。由 $\iota$ 的像的刻画及单射性，这确实给出线性映射到 $M$。

令 $E_i$ 为沿 $\iota$ 在 $r_i$ 处求值。对 $\psi\in M$，若 $\gamma\in S_i(g)$，则 $e(\gamma)r_i$ 与 $g$ 同右 $K$-陪集，于是 $\rho(\gamma)(E_i\psi)=(\iota\psi)(g)$。在 $g\notin D$ 时，按权的归一化有 $\sum_i w_i\,(\iota J_i E_i\psi)(g)=(\iota\psi)(g)$。在 $g\in D$ 时两边均为零。因此 $\sum_i w_iJ_iE_i=1$。这也使从有限积 $W^I$ 由 $J_i$ 给出的和映射满射，故 $M$ 有限维。

于是 $\operatorname{tr}(T)=\sum_i w_i\operatorname{tr}_W(E_iTJ_i)$，这里用迹的循环性。把 $T$ 展成群代数有限支撑上的右平移。在平移元 $g$ 的项中，$E_iTJ_i$ 求值用到 $S_i(\sigma^{-1}(r_i g))$，其成员 $\gamma$ 贡献 $a_gs\rho(\gamma)$。由 $\sigma$ 保持 $K$，该成员条件等价于
$$
gK=\bigl(r_i^{-1}\sigma(e(\gamma))\sigma(r_i)\bigr)K.
$$
对每个支撑元，仅有限多个 $\gamma$ 满足条件，故可重新分组。对同一 $\gamma$ 收集这些 $a_g$，得到相应陪集上的 $\operatorname{cosetFn}(K,a)$。再取迹并按 $i$ 加权，即为公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTraceFormula%2FTraceFormula.lean&view=source&end=35#L15)
