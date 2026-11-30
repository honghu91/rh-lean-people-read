# 在单位根上同时保持多项式的低赋值

### L21 exists_root_of_unity_eval_large

给定 $0<r<1$，满足 $|\ell|_\ell<r^{\ell-1}$。每个整多项式 $F_k$ 在半径 $r$ 的 Gauss 范数至少为 $y_k>0$。取整数 $a$ 使 $r^a<|\ell|_\ell$。对 $j\ge0$ 令 $\rho_j=r^{1/\ell^j}$。设对每个 $\ell^N$ 次单位根 $\zeta$，总有一个 $k$ 使 $|F_k(\zeta-1)|_\ell<r y_k$。以下用这个假设推出乘积 $F=\prod_k F_k$ 的 Gauss 范数随 $j$ 增长太快。 [Lean 源码 · 反证假设和 Gauss 范数](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=41#L18)

固定 $j<N$。令 $m=\ell^{j+1}$、$H=(1+X)^m-1$，其根为 $t_i=\zeta_i-1$，$\zeta_i^m=1$。记 $P_i=H/(X-t_i)$，则 $\sum_iP_i=H'$。为每个根取使 $F_{k_i}(t_i)$ 小的指标，写 $Q_i=F/F_{k_i}$。由于 $F-F_{k_i}(t_i)Q_i$ 在 $t_i$ 为零，乘 $P_i$ 后相应幂差被 $H$ 整除。因此存在整多项式 $S$ 使

$$
HS=H'F^{a(j+1)}-\sum_iP_i\big(F_{k_i}(t_i)Q_i\big)^{a(j+1)} .
$$

[Lean 源码 · 插值整除和乘积导数](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=49#L42)

对 $t\ge j$，所有 $|t_i|_\ell\le\rho_t$，由本原单位根的赋值公式和 $|\ell|_\ell<r^{\ell-1}$ 得到。写 $\|\cdot\|_{\rho_t}$ 为 Gauss 范数。于是 $\|H\|_{\rho_t}=\rho_t^m$、$\|P_i\|_{\rho_t}=\rho_t^{m-1}$，而 $H'=m(1+X)^{m-1}$ 的范数是 $|\ell|_\ell^{j+1}$。又 $y_{k_i}\le\|F_{k_i}\|_{\rho_t}$。因此和中的每一项的范数严格小于 $|\ell|_\ell^{j+1}\|F\|_{\rho_t}^{a(j+1)}$，因为 $r^a<|\ell|_\ell$。非阿基米德性给出

$$
\|S\|_{\rho_t}
=|\ell|_\ell^{j+1}\|F\|_{\rho_t}^{a(j+1)}\,\rho_t^{-m}.
$$

在相邻的 $\rho_j,\rho_{j+1}$ 比较同一个 $S$，其 Gauss 范数非减，所以

$$
a(j+1)\big(\log\|F\|_{\rho_{j+1}}-\log\|F\|_{\rho_j}\big)
\ge (1-\ell)\log r>0.
$$

对 $j$ 求和，调和级数发散使右侧最终超过由 $\|F\|_{\rho_0}\ge\prod_k y_k$、$\|F\|_{\rho_N}\le1$ 给出的固定总界。故对所有充分大的 $N$，只要 $O$ 含 $\ell^N$ 阶本原单位根，就存在 $\zeta^{\ell^N}=1$ 使所有 $|F_k(\zeta-1)|_\ell\ge r y_k$。该门槛只依赖 $\ell,r$ 和各下界 $y_k$。 [Lean 源码 · Gauss 范数支配和调和级数](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=64#L50)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=64#L21)

### L72 exists_roots_of_unity_ellVal_le

固定 $\delta>0$、维数上限 $q$ 与有限多个赋值界 $B_k$。设每个整多项式 $F_{k,d}$ 的指标满足 $1\le d\le m$，至多有 $q$ 个变量，在给定整点 $u_{k,d}$ 上赋值 $\le B_k$，且逐坐标有 $\ell\mid(u_{k,d,j}-1)^a$。另给整系数首一多项式 $D_n$，次数和 $\le L$。要在同一个 $\ell^N$ 次单位根向量 $\zeta$ 的各次幂上保留这些赋值界，仅增加 $\delta$。取 $0<r<1$ 且足够接近 $1$，使 $r^q,r^{L+1}>\ell^{-\delta}$，且对每个允许的 $d$ 有 $r^{da}>|\ell|_\ell$ 及 $r^{\ell-1}>|\ell|_\ell$。 [Lean 源码 · 统一半径和归纳目标](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=88#L66)

逐个替换坐标。设当前要替换第 $j$ 个。对每个 $(k,d)$ 取一个 $x$ 满足 $x^d=u_{k,d,j}$、$|x-1|_\ell\le r$。若全部根离 $1$ 更远，把首一多项式 $(X^d-u_{k,d,j})^a$ 在 $1$ 处按根分解，所得范数将大于 $r^{da}>|\ell|_\ell$，与假设的整除矛盾。将当前的多元多项式改写为只变动此坐标的 $G_{k,d}(T)$，其中第 $j$ 坐标用 $(1+T)^d$。在 $T=x-1$ 处仍取到原来的值，所以 $G_{k,d}$ 的半径 $r$ Gauss 范数至少为此前保证的下界。 [Lean 源码 · 在半径内找 $d$ 次根](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=100#L89)

加上多项式 $\prod_n D_n(1+T)$，它首一、次数至多 $L$，其 Gauss 范数至少 $r^L$。同时应用上一命题，在每个归纳步选同一个 $\zeta_j$ 使所有 $G_{k,d}(\zeta_j-1)$ 保住此前下界的 $r$ 倍，且 $|\prod_n D_n(\zeta_j)|_\ell\ge r^{L+1}$。各因子都为整，故每个 $|D_n(\zeta_j)|_\ell\ge r^{L+1}$。至多 $q$ 次替换，$F_{k,d}$ 的范数下界总共只损失因子 $r^q$。归纳中用到的下界只有有限多组，可按上一命题统一选择足够大的 $N$ 和足够大的 $O$，使每个坐标都满足 $\zeta_j^{\ell^N}=1$。换成赋值即得 $v_\ell(F_{k,d}(\zeta^d))\le B_k+\delta$ 和 $v_\ell(D_n(\zeta_j))\le\delta$。 [单位根上同时保住范数下界](#l21-exists_root_of_unity_eval_large) · [Lean 源码 · 同时选取和控制累计损失](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=105#L92)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRootsOfUnityPoints.lean&view=source&end=105#L72)
