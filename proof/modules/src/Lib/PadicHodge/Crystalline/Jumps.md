# 结晶上同调与 Hodge–Tate 跳跃重数

### L21 repMatrix

先把表示限制标量到 $\mathbb Z_p$，再取基 $e$ 中的矩阵。LinearMap.toMatrixAlgEquiv 保持复合及恒等元，故两步复合给出乘法单子同态。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source#L21)

### L25 coordAction

令 $M_g$ 为表示矩阵映入 $B$ 后的像。坐标作用是 $y\mapsto M_g\,j(g)(y)$，其中 $j(g)$ 逐项作用。$M_g$ 的系数来自 $\mathbb Z_p$，因而被 $j(h)$ 固定，且两部分都是 $\mathbb Z_p$-线性的。由 $M_{gh}=M_gM_h$ 和 $M_1=I$，复合与单位满足表示律。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=27#L25)

### L32 equivFun_tensorAction

按扩标量后的基将 $y$ 展成 $\sum_l y_l\otimes e_l$。各项在张量作用下变成 $j(g)(y_l)\otimes\rho(g)e_l$。取第 $i$ 坐标，得 $\sum_l (M_g)_{il}j(g)(y_l)$，即坐标表示的第 $i$ 项。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=36#L32)

### L43 crysCocycles.map

若 $1\otimes c(g)=g y-y$，取 $y$ 在 $1\otimes f$ 下的像作见证。$f$ 与两表示的作用交错，故张量映射把右边送成 $g(1\otimes f)(y)-(1\otimes f)(y)$，左边变成 $1\otimes f(c(g))$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=45#L43)

### L48 crysCocycles.coboundary_mem

取 $y=1\otimes x$。由于 Galois 作用固定标量 $1$，有 $gy-y=1\otimes(\rho(g)x-x)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=49#L48)

### L52 crysCocycles.apply_mul

若 $1\otimes c(g)=gy-y$，则 $(gh)y-y=(gy-y)+g(hy-y)$。代入各见证式并利用张量作用，得到 $1\otimes c(gh)=1\otimes(c(g)+\rho(g)c(h))$。自由性与平坦扩标量的单射判据给出 $x\mapsto1\otimes x$ 单射，故所需式在 $T$ 内成立。 [结晶条件的张量见证](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l53-cryscocycles) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=55#L52)

### L59 crysCocycles.of_smul

取 $y$ 见证 $a c$ 是结晶的。$\mathbb Z_p$ 中非零的 $a$ 在周期环中可逆，$a^{-1}$ 来自 $\mathbb Q_p$ 且被 Galois 固定。将见证等式乘 $a^{-1}$，即可用 $a^{-1}y$ 见证 $c$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=61#L59)

### L77 hodgeTateMaps.pull

定义 $f\mapsto f\circ i$。环同态的复合相容条件确保复合沿 $\gamma'$ 半线性。对每个 $x$，在 $i$ 与作用交错、且 $f$ 在 $i(x)$ 满足权重关系的共同邻域内，复合也满足权重 $u$ 的关系。点态加法和 $\overline{\mathbb Q}_p$ 标量乘与预复合交换，所以这是所需线性映射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=79#L77)

### L84 jump_baseChange

记 $\gamma=\gamma'\circ\varphi$。对任意半线性映射，沿 $f$ 拉回在两个基的求值坐标中是同一个坐标向量，因为 $f(b_i)=b'_i$，故拉回双射。pull 说明它把权重 $u$ 的子空间映入源表示的权重 $u$ 子空间。反之，若拉回后的映射有该权重，用 $f$ 在单位元附近的等变性，推出原映射在每个 $b'_i$ 上满足权重等式。$R'$ 代数于 $\mathbb Z_p$，故由 mem_hodgeTateMaps_of_span，等式推广到整个模。拉回因而限制成两个权重空间的线性等价，维数相同。 [从生成元推广 Hodge–Tate 权重条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l39-mem_hodgetatemaps_of_span) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=91#L84)

### L96 jump_twist_of_period

在半线性映射空间上乘非零的 $y$，是线性自同构。对每个 $x$，将 $\rho'(g)x=a(g)\rho(g)x$ 代入，再用 $\gamma(a(g))y=\chi(g)^{-v}j(g)y$。因 $j(g)y\ne0$，可约去这个因子，得到 $yf$ 对 $\rho'$ 满足权重 $u+v$ 的关系，当且仅当 $f$ 对 $\rho$ 满足权重 $u$ 的关系。故乘 $y$ 限制成相应权重空间的线性等价。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=100#L96)

### L104 jump_eq_zero_iff

权重空间是有限维的。其维数为零等价于子空间为零，也就是任意属于其中的映射都为零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=105#L104)

### L109 exists_jump_bound

在所有权重的映射组成的集合中，取有限个映射张成它们在 $\mathbb C_p$ 上的张成空间。给每个所选映射指定一个所属权重，选 $a$ 控制这些整数的绝对值。若 $k$ 在 $[-a,a]$ 外，则任一权重 $k$ 的映射由 mem_span_same_weight 落在所选同权重映射的张成中。该子族为空，所以映射为零，由 jump_eq_zero_iff 得重数为零。 [同权重泛函的张成判据](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l51-hodgetatemapsmem_span_same_weight) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=112#L109)

### L119 jump_eq_of_pairing

取 $T$ 的基 $v$，再用 $b$ 把对偶基拉回 $T'$ 得 $w$。经 $\gamma$ 记两表示在各自基中的矩阵为 $A(g),N(g)$。配对假设给出 $N(g)^{\mathsf T}A(g)=\chi(g)^c I$。为 $\rho$ 取 Hodge–Tate 框架 $P,k_i$，在单位元附近有
\[
 A(g)\,j(g)P\,\operatorname{diag}(\chi(g)^{k_i})=P.
\]
左乘 $N(g)^{\mathsf T}$ 再转置，得 $P^{\mathsf T}N(g)=\operatorname{diag}(\chi(g)^{c+k_i})\,j(g)(P^{\mathsf T})$。故 hasJumps_of_rows 用 $P^{\mathsf T}$ 给出 $\sigma$ 的权重 $-c-k_i$。数出等于 $u$ 的指标，恰是 $k_i=-u-c$ 的指标数。 [由矩阵各行计算 Hodge–Tate 跳跃](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l136-hasjumps_of_rows) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=128#L119)

### L132 hasJumps_of_cyclotomicGp_zpow

取有限基，并在 hasJumps_of_rows 中取单位矩阵作半线性形式的坐标矩阵。表示矩阵是 $\chi(g)^c I$，而 Galois 固定单位矩阵的项，所以每一行的权重均为 $-c$。行数就是 $T$ 的秩。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=135#L132)

### L140 jump_twist_cyclotomicGp

在 jump_twist_of_period 中取 $y=1$、$v=-c$，因为 $j(g)1=1$ 且 $\gamma$ 保持来自 $\mathbb Z_p$ 的圆分标量。所得移位是 $u-c$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=141#L140)

### L152 top_le_span_pullback

在 $e$ 上求值，把 $T'$ 的半线性形式识别成 $\mathbb C_p$ 坐标向量。由 span_flip_eq_top_iff_linearIndependent，题设的列线性无关意味着以这些向量作列的矩阵，其各行张成整个坐标空间。每一行是 $S_i$ 的一个基坐标经 $\delta_i$ 和 $f_i$ 拉回后再求值的向量。该坐标形式本身由 $b_i$ 张成，拉回与求值是线性的，故这些行都落在所需张成中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=155#L152)

### L162 exists_jump_of_linearIndependent

从各 $S_i$ 的 Hodge–Tate 框架取出一组 $\mathbb C_p$ 基，每个基形式有已知权重。用 pull 沿 $f_i$ 拉回，权重保持。由 top_le_span_pullback，这些拉回形式张成 $T'$ 上的整个半线性形式空间。若每个 $S_i$ 在 $u$ 的重数均为零，则对应权重的形式都为零。mem_span_same_weight 使 $T'$ 的任意权重 $u$ 形式由这些同权重形式张成，故也只能为零。取逆否即得结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=166#L162)

### L173 exists_jump_of_jointly_injective

把 $f_i$ 合为到有限积的映射，公共核为零使它单射。再取各 $S_i$ 的基坐标，$T$ 的基向量的像在 $R$ 上线性无关。由 linearIndependent_algebraMap_comp_iff，沿域嵌入 $\gamma$ 扩成 $\mathbb C_p$ 坐标仍线性无关。取标量同态为恒等，用 exists_jump_of_linearIndependent 即可。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=178#L173)

### L185 linearIndependent_emb_coords

记 $V$ 为以这些向量为列的矩阵，令 $W=\ker V\subseteq\mathbb C_p^\kappa$。对 $g\in G_p$，它把索引中的嵌入 $\gamma$ 置换成 $g\circ\gamma$，故对关系在 $g^{-1}\circ\gamma$ 的坐标作用 $g$，得到 $g$ 逐项作用后的系数仍在 $W$。应用零权重的 le_of_hodgeTate_stable，只需说明其中代数、整且逐项被全群固定的系数向量必为零。每个这样的系数属于 $\mathbb Q_p$ 且范数不超过 $1$，故在 $\mathbb Z_p$ 中。取任一嵌入 $R\to\mathbb C_p$，由其单射性与基坐标的分离性，关系说明每个 $f_i$ 都杀掉相应的 $e_a$ 线性组合。公共核为零使组合为零，基 $e$ 的线性无关又使系数全为零。因此 $W=0$。 [Galois 稳定子空间的权重判据](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l96-le_of_hodgetate_stable) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=197#L185)

### L201 asSemilinear

取 $f_i$ 的原函数。其 $\mathbb Z_p$-线性正是沿结构映射 $\mathbb Z_p\to R$ 的半线性，因为目标的 $\mathbb Z_p$ 作用是沿该映射限制的。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source#L201)

### L203 类型类实例 L203

$\gamma$ 是 $\mathbb Z_p$-代数同态，故与 $\mathbb Z_p\to R$ 的复合就是 $\mathbb Z_p\to\mathbb C_p$。这条等式给出 RingHomCompTriple 的相容证明。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source#L203)

### L207 类型类实例 L207

域值代数同态的个数由有限秩控制，已有有限性实例。用 Fintype.ofFinite 得到有限枚举。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source#L207)

### L209 card_algHom_eq_finrank

card_algHom_le_finrank 给出同态数不超过秩。反向把 linearIndependent_emb_coords 用于 $T'=R$、单个恒等映射和 $R$ 的 $\mathbb Z_p$ 基。它给出秩那么多个线性无关的 $\mathbb C_p$ 向量，坐标以所有嵌入为指标，所以秩不超过嵌入数。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=211#L209)

### L218 IsPotCrys.sum_jump_eq_jump_overZp

取 $\mathbb Z_p$ 上的 $R$ 基与 $R$ 上的 $T$ 基作塔式基。在每个 $\gamma$ 处选一个 Hodge–Tate 基 $b_{\gamma,i}$，并把这些形式看作 $\mathbb Z_p$-线性的。由 linearIndependent_emb_coords 与 top_le_span_pullback，合起来张成整个 $\mathbb Z_p$-半线性形式空间。利用 card_algHom_eq_finrank 及塔式基，所选形式的数目等于该空间的 $\mathbb C_p$ 维数，所以组成一组基。每个 $b_{\gamma,i}$ 仍有原权重 $k_{\gamma,i}$。由 hasJumps_of_basis，按 $\gamma$ 分组计数得限制标量后在 $u$ 的重数等于各 $\gamma$ 的重数之和。 [从带权基数出跳跃重数](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l68-hasjumps_of_basis)

任取题设集合中的 $f$，在这组基上展开。mem_span_same_weight 保证只使用 $k_{\gamma,i}=u$ 的项。再比较 $f(\zeta t)$ 与 $wf(t)$ 的展开，因 $b_{\gamma,i}$ 沿 $\gamma$ 半线性，每个系数 $a_{\gamma,i}$ 满足 $(\gamma(\zeta)-w)a_{\gamma,i}=0$。所以还只须保留 $\gamma(\zeta)=w$ 的项。这些基向量的个数正是所给的重数之和，故得到张成空间的维数上界。 [同权重泛函的张成判据](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l51-hodgetatemapsmem_span_same_weight) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean&view=source&end=234#L218)
