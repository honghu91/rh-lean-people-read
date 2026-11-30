# 紧群在 p 进单位群中的单生成性质

### L11 exists_procyclic_generator

先构造连续同态 $\mu$，其核包含于 $\ker\kappa$，且每个模 $\ell^{k+2}$ 的像都是循环群。若 $\ell$ 为奇素数，取 $\mu=\kappa$，用素数幂模单位群的循环性。若 $\ell=2$，取 $\mu=\kappa^2$。模 $2^{k+2}$ 的单位群中，$5$ 生成一个指数为 $2$ 的子群，由 $5$ 的阶数公式和单位群基数得到。所有平方落入该子群。又 $\kappa(g)^2=1$ 只可能有 $\kappa(g)=1$ 或 $-1$，而 $-1$ 不同余于 $1\bmod 4$，故 $\ker\mu\subseteq\ker\kappa$。

对每个 $k$ 取 $\gamma_k$，使 $\mu(\gamma_k)$ 的约化生成该有限像。紧性给出该序列在尾滤子上的一个聚点 $\gamma$。设开子群 $S$ 包含 $\ker\kappa$ 与 $\gamma$。聚点性质保证任意远的尾部都有 $\gamma_k\in S$。对任意 $g$，选整数幂 $\gamma_k^{e_k}$，使其 $\mu$ 像与 $\mu(g)$ 模 $\ell^{k+2}$ 相同。于是 $\mu(\gamma_k^{e_k})\to\mu(g)$，且其中任意远都出现属于 $\mu(S)$ 的点。$S$ 是闭子群，故紧，其连续像 $\mu(S)$ 在 Hausdorff 单位群中闭。因此 $\mu(g)\in\mu(S)$。由 $\ker\mu\subseteq S$ 得 $g\in S$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FProcyclicImage.lean&view=source&end=29#L11)
