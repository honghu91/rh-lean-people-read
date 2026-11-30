# 从尖点型测试向量构造奇秩 Galois 表示

### L23 exists_rep_of_cuspidal_type

记 $K=\mathbb Q(\sqrt{-d})$，$s_0$ 为 $\iota_\ell^{-1}\varepsilon|_K$。取位的滤子 $F$ 为在 $v$ 的纯滤子与集合 $\{w':w',\bar w'\notin S\}$ 的主滤子之上确界。先对每个嵌入 $\tau_0:E\to\mathbb C$ 构造一个连续表示，要求它在 $F$ 与多数 Frobenius 的位上满足 SphericalClause，跳数要求仅放在 $\tau_0$，关系为 OccursIn。然后用 exists_rep_span_diagonal 组装所有嵌入的结果。

固定 $\tau_0$。以 exists_occursInWeight 取系数表示 $\xi$、整数移位 $\mu$、中心指数 $A_0$ 和相应权重出现判据，其中 $A_0(s_0)=\mu$。用 exists_pel 取带指定嵌入 $\tau_0$ 的 CM 型、级别公倍数 $N$，及在允许级别上的 PEL 数据与良约化性质。选辅助分裂位 $w_1$，使它和共轭避开 $S$、在 $K$ 下的位及其共轭避开 $w',S$ 的下位，并使其不含 $N$。多数素范数位和 eventual_isNeat 给出这种选择，还给出后面级别的整齐性判据。

在 $S\cup\bar S$ 中只保留共轭下位既不等于 $w_0$ 下位也不等于 $w'$ 下位的那些位，并添入 $w_1$，得 $B$。$S\cup\{w_1\}$ 的每个位或其共轭落入 $B$。这是因为 $w_0,w'$ 的下位分裂且互不共轭。若两者共轭，则 $w'$ 也在 $\ell$ 上方，题设会要求其下位等于 $w_0$ 的下位，矛盾。用 exists_levelGU_conj_le 选 $\mathfrak N$，令其支持是 $B$ 与 $N$ 的支持的并，且相应级别固定 $f$、在 $w_0$ 落入局部同余群、在 $w_1$ 落入 pro-Iwahori 群。由选择可得 $\mathfrak N\notin\bar w_0$、$\mathfrak N\in w_1$、$\mathfrak N\notin\bar w_1$。称 $w$ 安全是指其在 $K$ 的下位满足 IsSplitPrimeToDisc，$\mathfrak N\notin w$，且 $\mathfrak N$ 不在共轭下位上方的任何位中。$F$ 中最终的位都安全。每个安全位和其共轭都在 $S$ 外，且 $\mathfrak N\in w_0$。因此在每个安全位选 Hecke 特征值 $t(w,j)$，其 Hecke 多项式为 $P_w$。整齐性判据用在 $w_1,\bar w_1$ 的级别条件，遂可取上述 PEL 数据 $D$。

将 $f$ 传到有符号标架的定群上。在 $Q(y,u)=[\mathrm{toFinGL}(y)\mathrm{invTransposeGL}(u)]$ 上赋值 $\varphi(Q(y,u))=\xi(y)f(u)$，其余类赋零。若两个代表给出同一类，标架的共轭关系给出有理酉变换，再接固定 $f$ 的级别变换。由 $f$ 的变换律，恰好得到这两个赋值相等。对满足 $\mathfrak N\notin\bar w$ 的分裂位，考察任一局部右轨道。若轨道同此像不交，其上函数恒零。若相交，取一个交点作代表。由 conjAtSplit_dualComponent 比较两分裂分量，得到轨道上的求值是对 $f$ 的局部右平移施加一个线性映射。此线性关系在沿中心右平移后仍成立，因为中心标量交换。由这些关系在 $w_0$ 的特例得到有理表示的等变性，标架等式给出支撑条件，中心右循环张成因此落在有限维的定形式空间中。$f\ne0$ 使此循环空间非零，故由 exists_eigencharacter 选出其中非零中心特征形式 $\psi$，中心特征记 $\omega$。将各轨道的线性关系按 $\psi$ 的线性展开相加，得到 $\psi$ 的局部右平移仍是同一个线性变换作用于 $f$ 的对应局部右平移，恒等元处该变换把 $f$ 送到 $\psi$。

在 $w_0$，该关系把 $\chi$ 的特征律传给 $\psi$。在 $w_1$，$f$ 的球面不变性使 $\psi$ 固定于所需的 pro-Iwahori 群。与级别条件合起来，$\psi$ 是 IsTestVector。$\omega$ 在使中心标量落入级别的开子群上为 $1$。对来自 $K^\times$ 的主阿代尔，中心标量与有理矩阵的作用一致，故由 $\xi$ 的中心律，$\omega$ 和指数 $A_0$ 组成代数 Hecke 特征。其基变换在安全位非分歧。实现在该位的局部单位后取范数并作中心标量，仍是整数矩阵，且在级别支持处为恒等，因为安全性排除了发生作用的共轭下位。由 $\omega$ 的级别平凡性得结论。将局部右平移关系对 Hecke 双陪集求和，再计入中心标量，可得 $\psi$ 的 Hecke 特征值
$$
\theta(w,j)=t(w,j)\omega(\operatorname{unifNorm}(w))^{-j}.
$$

令 $M$ 为所有安全位的素理想补集的交。若 $w$ 是安全位，则按定义 $M$ 避开 $w$ 的素理想。若 $w$ 不是安全位，用 exists_levelGU_conj_le，取指标类型为 Unit、指定支持为单点集 $\{w\}$、整数参数为 $N=1$。得到一个整数 $y$，它只在 $w$ 处属于该位的素理想。于是 $y$ 避开所有安全位，属于 $M$，却落在 $w$ 的理想中。这就证明 $M$ 与某个有限位的素理想不交当且仅当该位安全。$v$ 安全，故 $M$ 由非零因子组成，且局部化中 $v$ 延拓为非零真理想。局部化的极大理想因而对应安全位，于是 PEL 数据在这些极大理想处均良好。用 nonempty_universalFamily 和 exists_model 得到模型。将 $\tau_0$ 的跳数平移 $\mu$，并只在 $\tau_0|_K=s_0$ 时保留。由 exists_occursInWeight 的出现判据，结合 $\psi$ 的测试向量与 Hecke 特征关系，保留的权重非负且在模型的指定权重中出现。应用 Model.exists_galois_rep，取得连续表示及安全位上的球面条件。

用 exists_twist_algHeckeChar 按 $\omega$ 的基变换扭转。对每个安全位，若复嵌入 $s$ 经 $\iota_\ell$ 诱导该位，则 $s|_K=s_0$。$K$ 的两个复嵌入彼此共轭，若取共轭者，诱导的位会落在 $w_0$ 下位的共轭上方，与 $\mathfrak N\in w_0$ 及安全条件冲突。故扭转的跳数移位抵消原来的 $\mu$，且非分歧性令相应 Frobenius 因子恰好抵消 Hecke 系数中 $\omega(\operatorname{unifNorm}(w))^{-j}$。结果满足要求的 SphericalClause，其多项式为 $(P_w).{\rm map}\,\iota_\ell$。在多数 Frobenius 的滤子上，排除有限个坏下位、其共轭以及 $N$ 的支持即得安全性。这里素范数位在 $K$ 下的位分裂，在排除判别式后可由剩余域中 $\sqrt{-d}$ 的像给出分裂判据。连同 $F$ 的安全性，完成逐嵌入构造。

应用 exists_rep_span_diagonal，得连续的 $r$，其像线性张成含全部对角矩阵，并且在这些位上所有指定跳数均出现。对多数 Frobenius，$w,\bar w$ 避开 $S$ 且 $w\nmid\ell$。由 $f$ 的球面条件及 $f\ne0$，$P_w$ 首一且次数为 $a$，其像又由球面条件杀掉 $r$ 的 Frobenius。因为 $v$ 在 $F$ 中，在 $\varepsilon$ 给出的分解群上 $r$ 潜在晶体，由 exists_isHodgeTateFrame 取框架 $T$ 和权重 $k_i$。跳数出现及框架的计数式表明每个自由跳数 $e_j$ 都在这些权重中。

检验 rank_eq_and_charpoly_eq 所需的一参数子群条件。若多项式在 $1$ 附近的 $T^{-1}r(g)$ 上消失，把它限制到分解群。用 inv_mul_apply_of_isHodgeTateFrame，矩阵的第 $i$ 行可写为 Galois 作用后的 $T^{-1}$ 对应行乘圆分特征的 $-k_i$ 次幂。由开放分解群所诱导的局部邻域比较和 aeval_cocharacter_eq_zero，该多项式也在权重为 $k_i$ 的 Laurent 一参数矩阵乘 $T^{-1}$ 上消失。因此应用 rank_eq_and_charpoly_eq 得秩为 $a$，且在多数 Frobenius 上特征多项式为题设的 $(P_w).{\rm map}\,\iota_\ell$。在 $w',\bar w'\notin S$ 时，从 $F$ 得到该处的良好性、Frobenius 条件和跳数包含。对任一相应分解群及嵌入，潜在晶体性给出长度为秩 $a$ 的跳数多重集。$\kappa$ 指定的跳数互异，共 $a$ 个，故上述包含由基数相等提升为多重集相等，得到 Eq 所要求的球面条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FSeedRepresentation.lean&view=source&end=164#L23)
