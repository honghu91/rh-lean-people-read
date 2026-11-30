# 任意秩的 Galois 表示与球面处相容性

### L16 sphericalCompat_std

设原秩为 $n$，取 $t=n+1$，使提升的秩 $n+t=2n+1$ 为奇数。选两个权函数 $c_i$，取值都是单位根群的阶 $m$ 的整数倍，且不超过原权的第二分量。两权只在固定的一个无穷处相差 $m$，具体取 $c_i(u)=-m((-\kappa_2(u))_++i\,\mathbf1_{u=u_0})$。范数一的全局单位的 $m$ 次幂为 $1$，故可用 exists_hasWeight_of_prod_eq_one 取具有这些权、在有限处非分歧（即在各局部单位群上平凡）的两个酉自守角色 $\mu_i$。记由它们构造的额外代数 Hecke 角色为 $\theta_{i,l}$，其中 $0\le l<t$。

在任意分裂处，其两行的任意 Hecke 值都不同。否则将相等的非零值除以其绝对值，消去公共分裂角色与正实的范数因子，得 $\mu_0/\mu_1$ 在 $u=\varpi/\bar\varpi$ 上等于 $1$。对该商用 exists_pow_eq_prod，取正整数 $k$ 和范数一的 $\gamma$，使 $u^k\gamma$ 在有限处为单位，并将角色的 $k$ 次值写成其无穷权的乘积。权差只在 $u_0$，所以 $\gamma^m=1$，其赋值为单位值。而分裂处 $u$ 具有一致化元的赋值，$k>0$ 时 $u^k\gamma$ 不会是单位，矛盾。

以两个角色分别用 exists_theta_lift_heckePoly 作 theta 提升，得到奇秩本征形式。用 sphericalCompat_of_odd 得其附着表示 $\sigma_i$，再由提升的 Hecke 多项式缩放关系，以相应角色扭转成 $\rho_i$。记 $R_i(w)=\prod_l(X-\theta_{i,l}(\varpi_w))$，这里根用源码的 Hecke 值。几乎所有 Frobenius 上，提升多项式首一，缩放的因子与角色的 $\ell$ 进伴随值相同。连续角色的值范数为 $1$，因此扭转保持特征多项式各系数的逼近界，得到 $\rho_i$ 附着于 $P R_i$。

对任意 $g$，沿趋近 $g$ 的所用 Frobenius，比较首一乘积的次高次系数（nextCoeff_mul）。$P$ 的负次高次系数趋于 $\operatorname{tr}\rho_i(g)-\sum_l\theta_{i,l}^{\mathrm{av}}(g)$。Frobenius 上的比较和分裂处不同值说明两行的伴随角色没有重合。两个迹差是同一极限，由 IsTraceNondeg.exists_cancel_chars 得一个迹配对非退化的秩 $n$ 表示，其迹为该迹差，故连续。对 $g$ 的所有幂用同一迹公式，借 charpoly_eq_mul_of_trace_pow_add 将两个添入的线性因子族从相应特征多项式中剥离。用 norm_coeff_le_of_mul_monic 消去首一因子即得原表示附着于 $P$。任一附着于 $P$ 的表示也由上述次高次系数极限具有同一迹公式。

现在设 $f$ 在 $w$ 球面。奇秩提升的局部相容性与 avatarCompatAt_of_stablyUnram 给 $\sigma_i$ 和代数角色相应的局部性质，再用 local_clauses_twist 传到 $\rho_i$。按提升权的公式，扭转后前 $n$ 个跳跃是原来的跳跃，末 $t$ 个是 $\theta_{i,l}$ 的跳跃。对共轭一侧的嵌入，末一列用 Fin.revPerm 反序比较。应用 local_clauses_of_trace_limit，取常值族 $\rho_i$ 及各一维角色，迹系数分别为 $1$ 和 $-1$。所得任一附着表示在 $w$ 上非分歧或 crystalline，其跳跃由多重集计数恰好扣去附加的 $t$ 个角色。

最后设 $w$ 分裂，$P_w$ 是此处给定的 Hecke 多项式。提升处的消去关系沿扭转给出 $P_wR_i(w)$ 对 $\rho_i$ 的 Frobenius 消去关系，基于缩放变量后的多项式相差一个标量因子。每个附加一维角色也被 $P_wR_i(w)$ 消去，因为相应线性因子整除 $R_i(w)$。同一个迹传递引理于是使 $P_wR_i(w)$ 对原附着表示消去。两行根在分裂处彼此不同，故 $R_0(w),R_1(w)$ 互素；取 Bézout 组合，两条消去关系给出 $P_w$ 本身的消去关系。由此得到所有要求的球面处相容性。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FSphericalAllRanks.lean&view=source&end=88#L16)
