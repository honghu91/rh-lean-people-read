# Hodge 标架与 Breuil–Kisin 环

### L24 evalOnBasis

将半线性泛函送到其在基向量 $b_i$ 上的取值。这是 $\mathbb C_p$ 线性映射；半线性泛函由基上的值唯一确定，给出单射。反过来，任取一族 $c_i$，通过 $\gamma$ 在 $\mathbb C_p$ 上给出 $R$ 的作用，再用 Basis.constr 将 $b_i\mapsto c_i$ 线性延伸，相当于所需半线性泛函，故满射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=26#L24)

### L28 类型类实例 L28

$\overline{\mathbb Q}_p$ 对 $\mathbb Q_p$ 代数，而 $\mathbb Q_p$ 是 $\mathbb Z_p$ 的分式域。用 IsFractionRing.comap_isAlgebraic_iff 清除非零分母，将代数性传到 $\mathbb Z_p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=29#L28)

### L31 exists_algHom_lift

对任意 $r\in R$，代数性给出一个非零 $\mathbb Z_p$ 系数多项式，在 $\gamma(r)$ 处消失。将系数扩张到 $\mathbb Q_p$ 后多项式仍非零，故 $\gamma(r)$ 在 $\mathbb Q_p$ 上代数，由此在嵌入 $\overline{\mathbb Q}_p\hookrightarrow C_p$ 对应的系数域上整。由于 $\overline{\mathbb Q}_p$ 代数闭，`IsAIC.mem_range_of_isIntegralElem` 说明 $\gamma(r)$ 落在这个嵌入的像中。将 $\gamma$ 限定到该像，再用将代数闭包与嵌入像等同的代数等价取逆，得到一个 $\mathbb Z_p$-代数映射 $\delta:R\to\overline{\mathbb Q}_p$。构造保证每个 $r$ 的像经嵌入恰为 $\gamma(r)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=34#L31)

### L39 mem_hodgeTateMaps_of_span

用 exists_algHom_lift 将 $\gamma$ 的值读为 $\overline{\mathbb Q}_p$ 中的元素。对向量所属的生成子模做归纳。生成元由题设，零元由线性。加法时取两条最终性质的交，再用加法相容。乘 $r\in R$ 时，$\gamma(r)$ 的代数原像在足够靠近单位元的群元素下固定，由 eventually_nearOne_apply_eq。与归纳假设取交后，半线性及表示的线性给出相同的权重变换式。生成子模为全空间，所以逐向量满足 hodgeTateMaps。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=43#L39)

### L48 类型类实例 L48

取 $T$ 的有限生成元，把泛函送到它在这些生成元上的取值。这一 $\mathbb C_p$ 线性映射因生成性单射，目标是有限个 $\mathbb C_p$ 的积。有限维空间的子空间有限维，故得实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=49#L48)

### L51 hodgeTateMaps.mem_span_same_weight

从 $f_i$ 提取张成相同空间的复 $p$ 进线性无关子族。由半线性泛函空间有限维，这个子族有限。写 $\varphi=\sum_i c_i f_{a_i}$，并在 $T$ 的有限生成元上同时取 $\varphi$ 和子族的权重变换性质，得到共同的近单位条件。用这些变换公式比较两侧，再以生成元判等及 $\rho(g)$ 可逆，得到泛函等式。线性无关迫使每个
$$
\chi(g)^{k(a_i)-u}g(c_i)=c_i
$$
在近单位的 Galois 元素上成立。若权重不同，tate_eq_zero_of_chi_twist 给 $c_i=0$。若权重相同，exists_algebraic_of_fixed_near_one 给 $c_i\in\overline{\mathbb Q}_p$。所以只用同权重的泛函和代数系数便可表示 $\varphi$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=62#L51)

### L64 finite_hodgeTateMaps

在固定权重的泛函中选有限子族，其 $\mathbb C_p$ 张成等于整个权重空间的 $\mathbb C_p$ 张成。用 mem_span_same_weight，每个原泛函已在这个有限族的 $\overline{\mathbb Q}_p$ 张成中。有限张成给出要求的模有限性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=66#L64)

### L68 hasJumps_of_basis

对每个权重 $v$，用 mem_span_same_weight 说明权重空间由基中 $u(i)=v$ 的部分在 $\overline{\mathbb Q}_p$ 上张成。因整个基在 $\mathbb C_p$ 上线性无关，同权重子族限制标量后仍线性无关，故维数为相应指标数。这恰等于多重集中 $v$ 的出现次数，即 HasJumps。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=72#L68)

### L87 Lift.flatFq

取 $\mathcal O^\flat$ 上第 $f$ 次 Frobenius 与恒等环同态的等化子。Frobenius 迭代为 $p^f$ 次幂，因此成员满足 $x^{p^f}=x$，环封闭性来自两条环同态。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L87)

### L90 Lift.card_flatFq

用多项式 $X^{p^f}-X$。因 $f>0$，它首一、次数 $p^f$，在特征 $p$ 下可分。在 $C^\flat$ 中它分裂，且各根因首一性对 $\mathcal O^\flat$ 整，故由其整闭性都在 $\mathcal O^\flat$。所以在该环中仍分裂，根没有重数，根的数目等于次数。其根子类型恰是 flatFq。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=95#L90)

### L97 Lift.类型类实例 L97

由 card_flatFq，其基数为正数 $p^f$，用 Nat.finite_of_card_ne_zero 得有限性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L97)

### L99 Lift.类型类实例 L99

flatFq 是整环的子环，因此仍为整环；由有限整环是域，赋予域结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L99)

### L103 Lift.WittFq

对 flatFq 取 $p$ 典型 Witt 向量环，使用 Witt 构造在交换环上给出的交换环结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L103)

### L105 Lift.类型类实例 L105

沿 flatFq 到 $\mathcal O^\flat$ 的子环包含施用 Witt 函子，得到 $W(\mathrm{flatFq})\to W(\mathcal O^\flat)=A_{\inf}$ 的代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L105)

### L107 Lift.派生实例 L107

$\operatorname{WittFq}(f)=W(k)$，其中 $k=\{x\in O^\flat:x^{p^f}=x\}$。把 $k\hookrightarrow O^\flat\hookrightarrow C^\flat$ 提升到 $p$ 典型 Witt 向量，得到保持单位元的环映射 $W(k)\to W(C^\flat)$。这个映射给出所需的 $W(k)$-代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L107)

### L111 Lift.Chart

图给出 $\Lambda=W(\mathrm{flatFq})$ 上的代数映射 $\Lambda[[X]]\to A_{\inf}$，并指定单位级数 $A$、倾斜整数 $u$ 与指数 $e$。要求变量的像 $z=[u]$ 为非单位，且 $X^e A+p$ 的像与 $\xi$ 相伴。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=115#L111)

### L119 Lift.exists_algHom_X_eq

赋予目标 $I$ 进完备拓扑，$z\in I$ 使其拓扑幂零。源系数环取离散拓扑，应用形式幂级数的连续求值 aeval，得到 $\Lambda$ 代数同态。变量 $X$ 的值就是 $z$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=123#L119)

### L125 Lift.exists_chart_of_pow_mul_eq_neg

用倾斜到原整数环的满射性取 $u$，使 $u^\sharp=x$，置 $z=[u]$。等式 $x^e v=-p$ 与 $v$ 可逆说明 $x$ 和 $z$ 都是非单位，故可用 $z$ 进完备性及 exists_algHom_X_eq 得到变量映为 $z$ 的求值 $\mathrm{ev}$。其 $\theta$ 像为 $x$。
 
若单位级数 $A$ 经 $\theta\circ\mathrm{ev}$ 像为 $v$，令 $E=\mathrm{ev}(X^e A+p)$。由题设 $\theta(E)=0$，故 $\xi\mid E$。另一方面 $E$ 的 Witt 常数项的反倾斜与 $x^e$ 只差一个单位，而 $x^e$ 整除 $p$。由 theta_eq_zero_iff_dvd_of_untilt_dvd，$E$ 整除 $\theta$ 核中的 $\xi$。互相整除给出相伴，因而这些数据构成图，所列各分量保持指定取值。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=133#L125)

### L135 Lift.类型类实例 L135

所有剩余域元素的 Teichmüller 提升组成有限族。它们生成模 $p$ 的商：每个剩余值由其自己的 Teichmüller 提升给出。由 $p$ 进完备性应用 surjective_of_mkQ_comp_surjective，将这个模极大理想满射提升为从有限自由 $\mathbb Z_p$ 模的满射，故 Witt 环模有限。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=138#L135)

### L140 Lift.WittFq.exists_smul_algebraMap_eq

作用逐 Witt 坐标计算。若某个系数满足 $x^{p^f}=x$，其像仍满足，因为作用与 $p^f$ 次幂交换。故变换后的各系数都在 flatFq，重新组成 $b$ 即给所需原像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=142#L140)

### L144 Lift.wittFq_map_residue_injective

复合 flatFq 的包含与剩余映射，是从域出发的环同态，故单射。用 Witt 的 map_injective 将其单射性逐系数传到 Witt 环。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=145#L144)

### L148 Lift.FixesLambda

该性质要求对每个 $a\in\Lambda$，它在 $A_{\inf}$ 中的像由 $g$ 固定。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L148)

### L154 Lift.Chart.S

取图的代数同态的像作为 $\Lambda$ 子代数 $S$。环运算及 $\Lambda$ 的像保留在其中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L154)

### L157 Lift.Chart.z

把 $X$ 的图像连同 $X$ 为其原像的见证，视为 $S$ 的元素 $z$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L157)

### L160 Lift.Chart.maxIdeal

在 $S$ 中取由素数 $p$ 与变量的像 $z$ 生成的理想。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L160)

### L164 Lift.Chart.FixesThetaZ

要求 $g$ 固定整个 $\Lambda$ 的像，并固定 $z$ 的 $\theta$ 像，两条条件同时成立。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L164)

### L168 Lift.Chart.IsChartOf

要求任意满足 FixesThetaZ 的 Galois 元素属于 $j$ 的像。这是图与给定子群的关系。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L168)

### L170 Lift.Chart.z_eq_teichmuller

图已经指定变量的像为 $[u]$。将 $z$ 从 $S$ 包含到 $A_{\inf}$，定义即给 $z=[u]$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L170)

### L172 Lift.Chart.类型类实例 L172

若 $e=0$，则 $E$ 的像是单位级数的像与 $p$ 的和，其模 $p$ Witt 常数项为单位，故为单位。它与素元素 $\xi$ 相伴，后者为非单位，矛盾。故 $e\ne0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=173#L172)

### L176 Lift.Chart.xi_mem_span_p_z

将 $\xi$ 写成图中 $E=z^e A+p$ 的像乘一个单位。减去同一单位乘 $p$ 后，剩余项被 $z$ 整除，因为 $e>0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L176)

### L178 Lift.Chart.not_p_dvd_z

若 $p\mid z$，则由上一条，$p$ 整除 $\xi-pb$，进而整除 $\xi$，与 $p$ 不整除 $\xi$ 的既有结论矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=179#L178)

### L183 Lift.Chart.seriesEquiv

只须证原图映射单射。若有非零级数在核中，按其阶写成 $X^nF$，其中 $F$ 常数项非零。因为 $p\nmid z$，$z\ne0$；在整环 $A_{\inf}$ 中可消去 $z^n$，得 $F$ 的图像为零。施用到剩余域 Witt 环的映射。$z$ 是非单位倾斜元素的 Teichmüller 提升，在那里变为零，故 $F$ 的像约化后只剩其常数项的像。由 wittFq_map_residue_injective，$F$ 的常数项为零，矛盾。映射从其像上满射，因而得到代数同构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=187#L183)

### L190 Lift.Chart.E

在 $S$ 中以 $z^e$ 乘图的单位级数的像，再加上 $p$，即 $X^eA+p$ 对应的元素。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L190)

### L192 Lift.Chart.associated_E_xi

把 $E$ 展开并沿 $S\hookrightarrow A_{\inf}$ 取像，就是图定义中与 $\xi$ 相伴的那个元素。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L192)

### L194 Lift.Chart.theta_E

由相伴得 $\xi\mid E$。用 theta_eq_zero_iff_xi_dvd，得到 $\theta(E)=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L194)

### L196 Lift.Chart.z_dvd_E_sub_p

展开得 $E-p=z^e\mathrm{seriesEquiv}(A)$，因为 $e>0$，右侧被 $z$ 整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L196)

### L198 Lift.Chart.seriesEquiv_symm_z

$z$ 是同构在 $X$ 处的值，对它施逆同构即得 $X$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L198)

### L200 Lift.Chart.z_pow_mem_span

$\mathrm{seriesEquiv}(A)$ 可逆，所以 $z^e=(E-p)\mathrm{seriesEquiv}(A)^{-1}$ 属于 $(E,p)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L200)

### L202 Lift.Chart.exists_z_dvd_sub_const

将 $s$ 送回幂级数环。取其常数项 $a$，剩下的级数常数项为零，故由 X_dvd_iff 被 $X$ 整除。将此分解用同构送回 $S$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=203#L202)

### L205 Lift.Chart.类型类实例 L205

在 $\Lambda[[X]]$ 中，常数项满射的核是 $(X)$，而 $\Lambda$ 的极大理想为 $(p)$。因此幂级数环的极大理想是 $(p,X)$。沿 seriesEquiv 传输，即得 $(p,z)$ 极大。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=208#L205)

### L210 Lift.Chart.类型类实例 L210

在 $\Lambda[[X]]$ 上证明 $(p,X)$ 进完备性。$p$ 的差分方程在 $\Lambda$ 可解，逐幂级数系数求解后在 $\Lambda[[X]]$ 也可解；$X$ 的移位差分可用形式级数的逐阶构造求解。用 isPrecomplete_of_shiftDiff_surjective 得预完备，再用 Noether 整环中对适当理想的分离性，得完备。沿 seriesEquiv 把理想和完备性传给 $S$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=215#L210)

### L217 Lift.Chart.exists_maxIdeal_pow_le

在 $A_{\inf}$ 中，$p$ 属于 $(p,\xi)$，且 $z$ 属于其根式（也可由 $z^e$ 经单位乘为 $E-p$ 得到）。因此由有限生成理想的根式包含判据，某个 $N_0$ 次幂的 $(p,z)$ 落入 $(p,\xi)$。将包含关系取 $n$ 次幂并限制标量，取 $N=N_0n$ 即得。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=220#L217)

### L222 Lift.Chart.类型类实例 L222

将 $S$ 的理想 $(p,z)$ 扩张至 $A_{\inf}$，仍由这两个元素生成。用 isAdicComplete_span_pair 的分离性部分，取该理想幂的交为零，限制标量即得要求的 Hausdorff 性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=223#L222)

### L227 Lift.Chart.exists_adicBasis_coord_eq_self

$p$ 在 $A_{\inf}$ 中是素元素，且 $p\nmid z$，所以模 $p$ 后乘 $z$ 仍单射。另因 $z$ 是非单位，$(p,z)$ 的商中 $1$ 非零。对这个正则序列和底环的剩余域，用 exists_adicBasis，并要求所提升的剩余类基包含 $1$。得到的进基有一个基向量实际为 $1$。对 $s\in S$，它就是该向量乘 $s$ 的单坐标展开；基的坐标公式使这一坐标等于 $s$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=231#L227)

### L235 Lift.Chart.adicBasis

从 exists_adicBasis_coord_eq_self 的存在结论选取一组 $(p,z)$ 进基。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L235)

### L239 Lift.Chart.oneIndex

在刚选取的基中，选使 $S$ 上坐标恒等的那个指标，存在性由同一引理给定。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L239)

### L243 Lift.Chart.coord₀

用所选进基在 oneIndex 处的坐标映射，得到从 $A_{\inf}$ 到 $S$ 的 $S$ 线性坐标。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L243)

### L245 Lift.Chart.coord₀_coe

选取指标时附带的性质正是将 $s$ 包含到 $A_{\inf}$ 再取这个坐标得到 $s$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L245)

### L247 Lift.Chart.dvd_iff_coe_dvd

$S$ 中的整除在包含后仍成立。反之，设在 $A_{\inf}$ 有 $b=ax$。应用 $S$ 线性的 coord₀，其在 $S$ 中为恒等，得到 $b=a\,\mathrm{coord}_0(x)$，故整除在 $S$ 内已有见证。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=248#L247)

### L251 Lift.Chart.φ

用 Frobenius 在 $A_{\inf}$ 上的限制定义映射，只需验证像仍在 $S$。令 $F$ 为先代入 $X^p$ 再使用图的映射，$F(X)=z^p$。由 L202 可写 $s=a+zt$；Frobenius 将 $a$ 送入同一系数环的像，并将 $z$ 送为 $z^p$。故变换后的 $s$ 等于一个系数像加 $z^p\varphi(t)$，提供一次逼近。以 $X$ 和 $z^p$ 为对应参数，用 mem_range_of_approx，源差分可解且目标分离，故该值是 $F$ 的像。$F$ 的值已在 $S$ 中，遂能限制 Frobenius 的值域。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=256#L251)

### L259 Lift.Chart.frobE

取限制 Frobenius 在 $S$ 上的第 $n$ 次迭代，并作用于 $E$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L259)

### L261 Lift.Chart.coe_φ_pow

对 $n$ 归纳。零次两边恒等。后继时，限制 Frobenius 包含到 $A_{\inf}$ 后按定义等于完整 Frobenius，再用归纳假设复合一次。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L261)

### L265 Lift.Chart.dvd_smul_sub_of_fixesLambda

写 $s=a+zt$，$a$ 来自 $\Lambda$。由 $g$ 固定 $a$，有
$$
g(s)-s=(g(z)-z)g(t)+z(g(t)-t).
$$
第一项被 $d$ 整除。因此以 $z$ 为参数，用 mem_range_of_approx 应用于乘 $d$ 的映射；$z$ 进完备性与分离性将逐阶逼近提升为实际在乘 $d$ 的像里，得到 $d\mid g(s)-s$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=269#L265)

### L273 Lift.Chart.smul_theta_of_fixesThetaZ

$g$ 固定 $\theta(z)$，且 $\theta$ 与作用相容，因此 $g(z)-z$ 在 $\theta$ 核中，被 $\xi$ 整除。用 dvd_smul_sub_of_fixesLambda 对任意 $s$ 得 $\xi\mid g(s)-s$。再次用核判据，即得 $g\theta(s)=\theta(s)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=274#L273)

### L280 Lift.Chart.weierstrass_division

限制 Frobenius 保持 $p$ 和单位，并将 $z$ 送为 $z^p$。所以 $\varphi^n(E)$ 在幂级数环中模 $p$ 后等于 $X^{p^ne}$ 乘一个单位，阶恰为 $N$。对这个级数应用 exists_isWeierstrassDivision，得唯一次数小于 $N$ 的余式 $r$。将整除式通过 seriesEquiv 送到 $S$，多项式包含变成在 $z$ 处求值。反过来任何满足整除的次数受限多项式都给一个 Weierstrass 余式，唯一性保留。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=290#L280)

### L292 Lift.Chart.exists_dvd_sub_sum_z_pow

取 weierstrass_division 给出的余式，用 degreeLT 的幂基展开为 $\sum_{i<N}w_iX^i$。在 $z$ 处求值即为所列 $\Lambda$ 线性组合，整除性由原余式给出。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=294#L292)

### L306 hodgeMatrix

先将 $W$ 逐项包含到 $B_{\mathrm{dR}}$，再右乘对角矩阵，其第 $i$ 项为可逆周期 $t$ 的整数次幂 $t^{k_i}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source#L306)

### L310 IsHodgeTateFrame

要求对任意列向量 $w$，先将各坐标作 $g$ 作用及 $\chi(g)^{-k_i}$ 扭转再乘 $P$，所得等于先乘 $P$ 再作 $g$ 作用并左乘 $N$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=311#L310)

### L318 isHodgeTateFrame_of_hodgeMatrix

逐列展开不变性等式，将 $g(t^{k_i})$ 改成 $\chi(g)^{k_i}t^{k_i}$，并消去 $B_{\mathrm{dR}}$ 中可逆的 $t^{k_i}$。此后等式在正周期环内；逐项用 $\theta_{\mathrm{dR}}$，并用其与 $g$ 及代数系数包含的相容性。所得矩阵关系右乘逆特征对角矩阵，再作用在 $g(w)$，即给 IsHodgeTateFrame。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=322#L318)

### L327 exists_hodge_frame

**初始矩阵。** 清除 $U$ 的有限多个矩阵分母，并将所用非零分母在离散赋值环中写成单位乘 $t^d$。吸收单位后可取 $W=t^dU$ 为正周期环上的矩阵，此时 $Y=1$、各权重为 $-d$。考虑所有分解 $UY=W\operatorname{diag}(t^{k_i})$，其中 $Y$ 行列式为 $1$、代数整数系数逐项范数至多 $1$，且最终由 Galois 作用固定。在这些分解中按 $W$ 的行列式选择赋值最小者。行列式非零，由 $U,Y$ 可逆及 $t$ 的幂可逆得出。$UY$ 仍最终满足原不变性，因为 $Y$ 最终固定。
 
**最小性。** 若 $W$ 约化后有非零核，由 isHodgeTateFrame_of_hodgeMatrix，核在各坐标按 $-k_i$ 扭转的作用下最终稳定。用 le_of_hodgeTate_stable，只需排除如下型式的核向量 $a$：各坐标在 $\overline{\mathbb Q}_p$ 且范数至多 $1$，某项 $a_i=1$，非零坐标都在权重 $k_i$，各项最终固定。若有这样一个向量，则每个 $Wa$ 的分量在 $\theta_{\mathrm{dR}}$ 核中，故可除以 $t$。将 $Y$ 右乘把单位矩阵第 $i$ 列替换成 $a$ 的矩阵。此矩阵行列式为 $a_i=1$，系数仍整且最终固定，故新的 $Y$ 满足原条件。同时在 $W$ 中把第 $i$ 列替为 $(Wa)/t$，并令第 $i$ 个权重增加 $1$。因 $a$ 的支撑只在同权重上，这仍给同一个分解等式。由行列式对一列的线性及重复列消失，旧行列式等于新行列式乘 $t$。新赋值严格更小，违反极小性。故约化核为零，约化行列式非零，正周期环中的行列式是单位，$W$ 可逆。选定的 $Y,W,k$ 满足全部条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean&view=source&end=354#L327)
