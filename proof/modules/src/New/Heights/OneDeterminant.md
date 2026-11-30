# 平移张成与 Gram 行列式的高度

内积约定为第一变量共轭线性。有限域上的向量用列向量表示，复内积空间的张量积采用乘积内积。

## 正定型权重的有限群估计

### L22 inner_sum_sum_eq_card_mul

设 $G$ 有限，且 $\langle u_a,v_b\rangle=f(a^{-1}b)$。展开两边有限和的内积。固定 $a$ 后，$b\mapsto a^{-1}b$ 是 $G$ 的置换，故内和为 $\sum_{s\in G}f(s)$。再对 $a$ 求和得

$$
\left\langle\sum_a u_a,\sum_b v_b\right\rangle=|G|\sum_{s\in G}f(s).
$$

[Lean 源码 · 展开双和及左乘置换](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=23#L22)

### L28 card_mul_sum_det_le

设 $\pi$ 为有限群 $G$ 在 $\mathbb F_q^n$ 上的表示，$A,A'$ 为 $n\times m$ 矩阵。设实权重 $\Theta(s)\ge0$，且有复内积空间中的 $u_a$ 满足 $\langle u_a,u_b\rangle=\Theta(a^{-1}b)$。假定对每个非零系数向量 $v$，$Av$ 在 $\pi$ 下的稳定子和 $A'v$ 在逆转置表示下的稳定子，其 $\Theta$ 权重和各至多为 $Y\ge0$。记 $B_s=A'^{\mathsf T}\pi(s)A$。要证

$$
q\sum_{\det B_s=0}\Theta(s)\le2\sum_{s\in G}\Theta(s)+q^m q^{n/2}Y.
$$

**用加性特征标检测奇异矩阵。** 取 $\mathbb F_q$ 的非平凡加性特征标 $\psi$。对每个 $s$，

$$
\sum_{y\in\mathbb F_q^m}\frac{1}{q^m}\sum_{v\in\mathbb F_q^m}\psi(y^{\mathsf T}B_s v)
=|\ker B_s^{\mathsf T}|.
$$

这是因为对 $v$ 的平均是 $B_s^{\mathsf T}y=0$ 的指标。若 $B_s$ 奇异，核至少有 $q$ 个元素。于是所求左边由先对 $s$ 乘 $\Theta(s)$ 求和、再对 $y$ 求和及对 $v$ 平均的表达式控制。 [Lean 源码 · 加性特征标正交与奇异核计数](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=46#L39)

**用两个张量和控制非零频率。** 对 $y,v\ne0$，设 $z=A'y$、$x=Av$、$r=q^{n/2}$。令 $\delta_w$ 为 $\mathbb F_q^n$ 上的坐标基向量，$f_z(w)=\psi(-z^{\mathsf T}w)/r$ 为 Fourier 基。两族分别正交归一。取

$$
U=\sum_{a\in G} f_{\pi(a)^{-\mathsf T}z}\otimes u_a,\qquad
V=\sum_{b\in G}\delta_{\pi(b)x}\otimes u_b .
$$

展开 $\|U\|^2$、$\|V\|^2$ 后，由正交性和群求和引理，两者分别等于 $|G|$ 乘以 $z$、$x$ 相应稳定子的权重和，故均至多为 $|G|Y$。交叉内积的基向量因子为 $r^{-1}\psi(z^{\mathsf T}\pi(a^{-1}b)x)$，所以

$$
\langle U,V\rangle=\frac{|G|}{r}\sum_s \Theta(s)\psi(y^{\mathsf T}B_s v).
$$

由 Cauchy–Schwarz，右边的加权和的绝对值至多为 $rY$。 [Lean 源码 · 正交张量和的平方范数](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=38#L32) · [Lean 源码 · 交叉内积与两个稳定子](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=54#L47)

**计入零频率。** $y=0$ 的贡献是 $\sum_s\Theta(s)$。$v=0$ 在平均里的权重是 $q^{-m}$，对 $y$ 求和后贡献至多相同的量。其余配对各至多为 $rY$，平均后再对 $q^m$ 个 $y$ 求和，至多为 $q^m rY$。三项相加即得。 [Lean 源码 · 单独控制零频率后求和](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=43#L39)

[Lean 源码](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=54#L28)

## Hilbert–Schmidt 界

### L58 dyadSum

固定一组标准正交基 $b$。对每个向量 $v_x$，取其在 $b$ 下坐标的复共轭，成为坐标向量 $\overline{[v_x]_b}$。将它与 $v_x$ 张量相乘后求和，得到 $\sum_x\overline{[v_x]_b}\otimes v_x$。 [Lean 源码 · 共轭坐标与向量的张量和](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=58#L56)

### L60 inner_dyadSum

取一组正交归一基 $b$，令 $D(v)=\sum_x\overline{[v_x]_b}\otimes v_x$，即 `dyadSum`。对每对 $x,y$，第一张量因子的内积是 $\langle w_y,v_x\rangle$，第二因子是 $\langle v_x,w_y\rangle$。相乘为 $|\langle w_y,v_x\rangle|^2$。将张量和的内积完全展开，得到 $\langle D(v),D(w)\rangle=\sum_{x,y}|\langle w_y,v_x\rangle|^2$。 [Lean 源码 · 用基坐标展开内积](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=62#L56)

### L67 finrank_sub_le_re_inner_dyadSum

设 $P:\mathbb C^n\to H$、$R:H\to H$ 线性，$U\subseteq\mathbb C^n$，$A\subseteq H$，且 $Pv-RPv\in A$ 对 $v\in U$ 成立。设 $\sum_x\|(P^*P-I)e_x\|\le\varepsilon$，其中 $e_x$ 为坐标基。则

$$
\dim U-\varepsilon-\sum_x\|RP e_x\|^2
\le \sum_x\|\pi_A P e_x\|^2
$$

其中 $\pi_A$ 为到 $A$ 的正交投影，右边即源码中的 dyadSum 内积实部。

取 $U$ 的一组正交归一基 $u_j$。迹的循环性给出

$$
\sum_j\|Pu_j\|^2-\dim U=\operatorname{tr}(\pi_U(P^*P-I)).
$$

以坐标基计算这条迹，因正交投影是收缩，每项绝对值至多为 $\|(P^*P-I)e_x\|$。因此 $\sum_j\|Pu_j\|^2\ge\dim U-\varepsilon$。另一方面，由假设 $\pi_{A^\perp}Pu_j=\pi_{A^\perp}RPu_j$。勾股定理给出 $\|Pu_j\|^2\le\|\pi_APu_j\|^2+\|RPu_j\|^2$。把 $u_j$ 补成全空间的正交归一基，两个和可各以相应的完整 Hilbert–Schmidt 范数平方控制，也就是对 $e_x$ 的和。最后用上一条的张量内积公式及 $A$ 上的 Parseval 等式来写右端。 [Lean 源码 · 迹、平方范数和正交投影](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=82#L64)

## 少量平移与补基

### L90 IsSpread

给定线性映射族 $B_s:V\to W$ 与误差 $\eta$。对任意子空间 $F\subseteq W$，记 $\varphi=\dim F/\dim W$。条件要求能选一个 $s$，使 $\dim B_s^{-1}(F)\le((1+\varphi)/2+\eta)\dim V$。于是当 $F$ 还远未填满时，适当的 $B_s$ 在 $W/F$ 中给出较大维数。 [Lean 源码 · 平移映射族的原像条件](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=92#L88)

### L97 exists_few_translates

设 $\eta>0$、$\dim V>0$，有一族线性映射 $B_s:V\to W$。假定对每个 $F\subseteq W$，某个 $s$ 满足

$$
\dim B_s^{-1}(F)\le\left(\frac{1+\dim F/\dim W}{2}+\eta\right)\dim V .
$$

要找一个有限指标集 $J$，使代价 $|J|\dim V\le5\dim W\log(1+\eta^{-1})$，且 $F_J=\sum_{s\in J}\operatorname{im}B_s$ 的维数至少为 $(1-4\eta)\dim W$。若 $W=0$，取空集。

设 $D=\dim W>0$，$\theta=\operatorname{codim}F_J/D$，$P(F_J)=5D\log(1+\theta/\eta)$。在满足 $|J|\dim V+P(F_J)\le5D\log(1+\eta^{-1})$ 的集合中，选 $\dim F_J$ 最大的一个。空集符合条件，维数只有有限多种可能。若 $\theta>4\eta$，由假设和秩与零化度公式可加一个像，使新余维比例 $\theta'$ 满足 $D(\theta-\theta')\ge(\theta/2-\eta)\dim V>0$。利用 $\log u\le u-1$，

$$
P(F_{J\cup\{s\}})-P(F_J)
\le -\frac{5D(\theta-\theta')}{\eta+\theta}
\le -\dim V .
$$

最后一步等价于 $5(\theta/2-\eta)\ge\eta+\theta$，由 $\theta>4\eta$ 成立。故费用仍符合预算且维数严格增加，矛盾。因此 $\theta\le4\eta$，并且势函数非负，所需两界成立。 [公式 · 平移扩张的前提](#l90-isspread) · [Lean 源码 · 极大选择及对数差上界](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=111#L94)

### L115 exists_extend_basis_of_span_eq_top

设独立族 $y$ 的张成空间为 $U$，令 $\pi:V\to V/U$。若 $S$ 张成 $V$，则 $\pi(S)$ 张成 $V/U$。从中选一组基，再为每个基元素选 $S$ 中的原像 $z_j$。在 $y,z$ 的线性关系上施加 $\pi$，先得到所有 $z$ 系数为零，然后由 $y$ 独立得到剩余系数为零。向量总数是 $\dim U+\dim(V/U)=\dim V$，故它们组成所需的基。 [Lean 源码 · 在商空间选基，再提升回原空间](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=122#L113)

## 用一项 Gram 行列式给出高度

### L129 one_determinant

设 $x$ 是 $W$ 的一组基，$u_\vartheta:W\to H_\vartheta$ 线性，且 $u_o$ 单射。记 $G_\vartheta=\operatorname{Gram}(u_\vartheta x)$、$D_\vartheta=\det G_\vartheta$。平方体积比为 $Q_\iota=D_{\vartheta_\iota}/D_o$，因为两种 Gram 行列式均含有同一个基的换基因子。$D_o\ne0$。假定 $|\sigma(D_o)|\le e^\alpha$，并有 $\gamma_\iota\ne0$ 使 $|\gamma_\iota|^{-2}$ 的高度至多为 $g$。

对 $\iota=(p,\jmath)$，局部条件要求在每个嵌入 $j$ 上，可以用矩阵 $M_j$ 将 $u_{\vartheta_\iota}x$ 重组到集合 $\Lambda_{\iota,j}$，且

$$
|j(\det M_j)|_p\ge e^{-e_p}|j(\gamma_\iota)|_p^k .
$$

假定 $\Lambda_{\iota,j\circ{\rm conj}}$ 与 $\Lambda_{\iota,j}$ 的内积配对在 $j$ 下为整，且所有有限素数集上的 $\sum_p e_p\le\delta$。要证 $Q$ 的高度至多为 $\alpha+2\delta+kg$。 [Lean 源码 · 两端假设和行列式比](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=137#L124)

分别取 $M_-=M_{\jmath\circ{\rm conj}}$ 和 $M_+=M_{\jmath}$。这两组重组向量之间的混合 Gram 矩阵为 $\overline{M_-}\, G_{\vartheta_\iota} M_+^{\mathsf T}$。每项在 $\jmath$ 下为整，故其行列式的绝对值至多为 $1$。用两套重组的行列式下界以及 $\overline\gamma_\iota\gamma_\iota=|\gamma_\iota|^2$，得到

$$
\bigl|\jmath(D_o Q_\iota(|\gamma_\iota|^2)^k)\bigr|_p\le e^{2e_p}.
$$

所以以 $D_o$ 为辅助数、复端界 $\alpha$ 和局部界 $2e_p$，族 $Q_\iota(|\gamma_\iota|^2)^k$ 的高度至多为 $\alpha+2\delta$。再乘以 $|\gamma_\iota|^{-2k}$，高度增加至多为 $kg$，消去修正因子就得到所求。 [Lean 源码 · 混合 Gram 矩阵的局部整性](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=149#L137) · [高度的乘法和幂](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l47-heightlemul)

[Lean 源码](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=149#L129)
