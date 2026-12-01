# Hecke 特征商与晶体、Hodge–Tate 权

### L18 IsEigenQuotient

写 $K=\overline{\mathbb Q}_\ell$。给定 $\mathbb Q_\ell$ 线性映射 $F_i:V_i\to K^N$，要求它们交织 $\rho_i$ 与 $r$，其像合起来张成 $K^N$，且 $F_iT_{i,s}=\theta(s)F_i$。还要求任意取值于 $K$ 向量空间的 $\mathbb Q_\ell$ 线性族 $f_i$ 若满足同一特征值关系，就可写成 $\varphi F_i$，其中 $\varphi$ 是 $K$ 线性。张成性也使这样的 $\varphi$ 唯一。 [Lean 源码](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=22#L18)

### L29 exists_isEigenQuotient

令 $K=\overline{\mathbb Q}_\ell$，$W=K\otimes_{\mathbb Q_\ell}\bigoplus_i V_i$，写 $G_i(x)=1\otimes\iota_i(x)$。令 $S$ 是所有
$$
G_i(T_{i,s}x)-\theta(s)G_i(x)
$$
的 $K$ 线性张成。取 $W/S$ 的有限基，识别为 $K^N$，令 $F_i$ 是 $G_i$ 在这组坐标中的商映射。$G_i(x)$ 张成 $W$，故 $F_i(x)$ 张成 $K^N$。模去 $S$ 后上述差为零，给出特征值关系。若一族 $f_i$ 满足该关系，从直和泛性质和标量扩张得到 $W$ 上的线性映射，它杀掉 $S$ 的生成元，故下降到 $W/S$，给出所需的因子化。

因为 $T_{i,s}$ 与 $\rho_i(g)$ 交换，族 $F_i\circ\rho_i(g)$ 也满足相同关系，因而诱导 $R(g)$，满足 $R(g)F_i(x)=F_i(\rho_i(g)x)$。在这些生成向量上可直接比较出 $R(1)=1$、$R(gh)=R(g)R(h)$，故等式处处成立，且 $R(g^{-1})$ 为 $R(g)$ 的逆。取矩阵 $r(g)$ 得所需表示。使 $g\mapsto R(g)y$ 连续的向量 $y$ 组成一个 $K$ 线性子空间。它由连续性假设包含全部 $F_i(x)$，故是全空间。用于各标准基向量即得矩阵各项连续，从而 $r$ 连续。 [Lean 源码](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=44#L29)

### L51 IsEigenQuotient.isCrystalline

由 `isAdmissible_of_one_tmul_mem_span`，只须对每个目标向量 $y$ 证明 $1\otimes y$ 属于不动周期的张成。满足此条件的向量含零且对加法封闭。由特征商的张成性，归约到 $y=cF_i(x)$。交织性给出 $cF_i$ 等变。对晶体表示 $\rho_i$ 用 `baseChange_mem_span_fixedPeriods`，把 $1\otimes x$ 沿延拓映到 $1\otimes cF_i(x)$，即得该向量属于目标不动周期的张成。对任意 $y$ 由张成归纳得结论。 [等变映射保不动周期的张成](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l100-isadmissiblebasechange_mem_span_fixedperiods) · [Lean 源码](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=54#L51)

### L57 IsEigenQuotient.isKilledBy

`IsEigenQuotient.isCrystalline` 先给出目标表示潜在晶体，从而可用其线性化 Frobenius。记目标 Frobenius 为 $\Phi=\mathrm{linearFrob}(r,g,f)$。按张量线性的外延性及 $F_i(V_i)$ 的张成性，检验 $\sum_{k\in s}m_k\theta(t_k)\Phi^{d_k}$ 为零时，只需测试 $a\otimes cF_i(x)$。将 $\varphi=cF_i$ 限制为 $\mathbb Z_\ell$ 线性并延拓到周期张量积，此测试向量就是 $\varphi$ 的延拓作用于 $a\otimes x$ 的像。

由 `linearFrob_pow`，$\Phi^{d_k}$ 是与 $(g^{d_k},d_k f)$ 对应的 Frobenius，再由 `baseChange_linearFrob` 和 $\varphi$ 的等变性，把它移到 $\varphi$ 之前。关系 $F_iT_{i,t_k}=\theta(t_k)F_i$ 对纯张量成立并由加性推广，因此目标的系数作用 $m_k\theta(t_k)$ 可换成 $\varphi$ 之前的算子 $m_k T_{i,t_k}$ 的延拓。于是目标多项式作用在测试向量上的值，是源端所给零关系经 $\varphi$ 延拓后的像，仍为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=67#L57)

### L72 IsEigenQuotient.exists_word_kill_of_jump_eq_zero

写 $K=\overline{\mathbb Q}_\ell$，$\eta=a\circ\theta$。对整数 $v$，令 $W_v$ 是各 $V_i$ 的权 $v$ Hodge–Tate 形式空间的乘积。对字 $L$，令 $\Phi_v(L)$ 在第 $i$ 项以前合成 $\prod_{s\in L}T_{i,s}$ 作用。算子与 $\rho_i$ 交换，故前合成保持权空间。前合成反转算子的乘法顺序，因此 $\Phi_v([s])\Phi_v(L)=\Phi_v(L\mathbin{+\!\!+}[s])$，其中右边表示把 $s$ 接到字末尾。单字算子也因 $T_{i,s}$ 两两交换而交换。

若 $f\in W_u$ 满足每个 $s$ 的 $\Phi_u([s])f=\eta(s)f$，将 $\mathbb C_\ell$ 的 $K$ 标量结构改由 $\gamma$ 给出。由 $\gamma(x)=a(x)$，该关系成为 $f_i(T_{i,s}x)=\gamma(\theta(s))f_i(x)$。沿 $\mathbb Z_\ell\to\mathbb Q_\ell$ 的局部化延拓得到各 $f_i$ 的 $\mathbb Q_\ell$ 线性。特征商泛性质给出 $\gamma$ 半线性形式 $\varphi$ 满足 $\varphi F_i=f_i$。由 $f_i$ 的权条件和 $F_i$ 的等变性，$\varphi$ 在生成向量上有权 $u$，再用 `mem_hodgeTateMaps_of_span` 将条件延及全空间。由跳跃数为零及 `jump_eq_zero_iff` 得 $\varphi=0$，所以 $f=0$。对有限维 $W_u$ 用 `exists_words_comb_eq_zero`，得有限支撑的 $c_L$，使 $\sum_L c_L\prod_{s\in L}\eta(s)=1$ 且 $\sum_Lc_L\Phi_u(L)=0$。 [权条件由生成向量延到全空间](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l39-mem_hodgetatemaps_of_span) · [共同特征空间为零时的算子消去式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l116-exists_words_comb_eq_zero)

固定 $i$，用 `exists_isHodgeTateFrame` 取半线性形式的 $\mathbb C_\ell$ 基 $b_j$，其权为 $w_j$。在 $\mathbb C_\ell\otimes_{\mathbb Z_\ell}V_i$ 上，配对在纯张量由 $\langle e\otimes x,b_j\rangle=e\,b_j(x)$ 给出。记 $c(T_i)$ 为题述算子。把它从向量一侧移到形式一侧，则
$$
\langle c(T_i)y,b_j\rangle=\langle y,z_j\rangle ,
$$
其中 $z_j$ 为 $\sum_L c_L\Phi_{w_j}(L)$ 作用于只有第 $i$ 项等于 $b_j$ 的族后所得的第 $i$ 项。该等式在纯张量上由定义得到，且 $z_j$ 仍有权 $w_j$。若 $w_j=u$，上面的消去关系给出 $z_j=0$。若 $w_j\ne u$，将 $y$ 写成有限个纯张量之和，便可在 $\Gamma$ 的同一充分小单位邻域上使用 $z_j$ 对各向量的权关系。于是 $\langle y,z_j\rangle$ 满足由 $y$ 的权 $u$ 和 $z_j$ 的权 $w_j$ 给出的两种 cyclotomic 扭转。借助 `nhds_one_le_map_nearOne` 和 `tate_eq_zero_of_chi_twist`，两权不同迫使配对为零。每个张量空间的线性泛函都来自这样的半线性形式，这是标量扩张泛性质再沿 $\mathbb Z_\ell\to\mathbb Q_\ell$ 局部化。因此检验基 $b_j$ 已检验全体对偶，$c(T_i)y=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FEigenspace%2FEigenQuotient.lean&view=source&end=101#L72)
