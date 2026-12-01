# Fontaine 正则性、线性 Weil 作用与对偶

### L28 eventually_tensorAction_eq

对有限支撑系数 $a$ 施 Finsupp.induction_linear。零项平凡，和式取两个最终成立条件的交。单坐标用相应 $x_i$ 固定及张量作用的半线性，作用只落在系数上。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=31#L28)

### L33 coefEnd_tmul

coefEnd 是将 $T$ 上的乘 $a$ 映射换基到 $B_{\mathrm{cris}}$，在纯张量上的公式即其定义。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source#L33)

### L38 map_eq_zero_of_roots

设核理想的生成元为 $G$。由 $\phi(X)^n=1$，$G\mid X^n-1$，所以 $G$ 非零且可分（$n>0$ 且特征零）。$\phi(Q)=0$ 给 $G\mid Q$，故 $G$ 的每个根都是 $P$ 的根。若 $P=0$ 即得结论，否则在代数闭域中按根的重数检验整除。$G$ 的根全是单根，所以 $G\mid P$，从而 $\phi(P)=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=42#L38)

### L44 IsWeilPair.inv

零指数的 Weil 条件是剩余域作用恒等，取逆仍恒等。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source#L44)

### L48 exists_retraction

将 $f_i$ 合为一个联合映射，由假设它单射。$B_{\mathrm{cris}}$ 在 $\mathbf Z_p$ 上平坦，故张量后仍单射，其像在 $\mathbf Q_p$ 向量空间中可取线性左逆。将该左逆在第一张量分量 $1$ 上限制，再用 liftBaseChange 与 piRightInv，从各个张量的积定义 $B_{\mathrm{cris}}$-线性映射 $\Psi$。在 $1\otimes x$ 上，左逆等式就是所选线性左逆的等式。由线性性及张量生成性延到全体。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=52#L48)

### L61 fontaine_regularity

逐坐标把交叉相乘等式限制到 $G_p$ 的单位元邻域。Witt 商引理给 $p^n w_i=b c_i$，其中 $c_i$ 来自有限域上的 Witt 向量。由于 $p$ 在周期环中为单位，$b\mid w_i$。逐坐标取商，零坐标仍取零，所以商有有限支撑，得到 $w=ba$。代回最初的交叉相乘式，逐坐标消去非零的 $b$ 和 $g b$，得 $ga=a$ 沿 $F$ 最终成立。 [近单位不动商的 Witt 系数](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean#l87-bcrisexists_witt_ratio) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=66#L61)

### L71 le_of_fixed_mem_of_saturated

用阶梯消元引理。对于其中的非零 $v\in W$，假设支撑包含于 $v$ 的支撑的向量均与它成比例。取 $v_k\ne0$。沿 $F$ 最终有 $gv\in W$。作用不扩大支撑，故比例条件给 $v_k gv=(gv_k)v$。由 Fontaine 正则性写 $v=v_k u$，其中 $u$ 沿 $F$ 最终固定。饱和性给 $u\in W$，于是依题设 $u\in W'$。消去 $v_k$ 可得 $u_k=1$ 且 $u$ 的支撑包含在 $v$ 的支撑中。这正是消元所需的向量，故 $W\subseteq W'$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=75#L71)

### L80 IsAdmissible.exists_basis

在固定向量中取极大线性无关族。对任一族外固定向量 $y$，极大性给 $by=\sum_i w_i x_i$，其中 $b\ne0$。沿 $F$ 作用并比较独立族的系数，得 $b\,g w=(g b)w$。正则性给 $w=ba$。因为张量模是 $\mathbf Q_p$-向量空间上的换基，作为 $B_{\mathrm{cris}}$-模无挠，可消去 $b$，所以 $y$ 在该族张成中。所有固定向量按可容许性张成全空间，故该族是基。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=87#L80)

### L91 IsAdmissible.of_retraction

用 exists_basis 为每个目标选固定向量基。将联合映射在这些基中取坐标，得单射 $\Theta$。分量有限，故可将各分量的等变条件和系数作用条件在 $F$ 上同时使用，得到 $\Theta(gx)=g\Theta(x)$ 沿 $F$ 成立。由左逆，$\Theta$ 的像是一个线性映射的核，目标自由且周期环是整环，故像饱和。等变性使其沿 $F$ 稳定。像中的固定向量由单射性反映为源中的固定向量。用 le_of_fixed_mem_of_saturated，再沿 $\Theta$ 拉回，得源为固定向量的张成。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=100#L91)

### L107 IsAdmissible.of_jointly_injective

由 exists_retraction 给换基后的联合映射取左逆。tensorAction_periodTensorMap 把各 $f_i$ 的等变性传给其换基，用 IsAdmissible.of_retraction。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=108#L107)

### L118 IsWeilPair.smul_eq_of_fixed_nearOne

对 $b/1$ 用 exists_witt_ratio，得 $p^nb$ 来自某有限域上的 Witt 向量。$\varphi^m\operatorname{toGp}(s)$ 将该向量送到同类 Witt 向量，且由 Weil 对的定义保持剩余域约化。由 wittFq_map_residue_injective，两个 Witt 向量相等。再因作用固定 $p$ 且 $p$ 非零，消去 $p^n$ 得此作用固定 $b$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=123#L118)

### L129 linearFrob_apply

用潜在晶体性选取固定周期的基。定义一个 $B_{\mathrm{cris}}$-线性算子，在基上取 $\varphi^m\operatorname{toGp}(s)\otimes\rho(s)$ 的值。若 $d$ 被单位元邻域固定，eventually_tensorAction_eq 加上基的线性无关性说明它的各坐标也在该邻域固定。由 IsWeilPair.smul_eq_of_fixed_nearOne，组合 $\varphi^m\operatorname{toGp}(s)$ 固定这些坐标，所以所定义算子在 $d$ 上确为该半线性作用。此算子给出 linearFrob 的选择条件，epsilon_spec 得公式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=134#L129)

### L138 linearFrob_mul

由固定周期张成，只须在其上比较。应用 $(t,k)$ 的组合后的向量仍被单位元邻域固定，因为 $g\mapsto t^{-1}gt$ 保持近单位过滤，且张量作用满足复合律。因此可连续使用两次 linearFrob_apply，将复合写为 $(st,m+k)$ 的作用。Weil 对乘法给最后一次 linearFrob_apply 所需条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=144#L138)

### L146 linearFrob_pow

对 $n$ 归纳。$n=0$ 时在固定周期上是恒等作用，故算子为 $1$。归纳步用 Weil 对取幂及 linearFrob_mul，并用 $s^{n+1}=s^ns$、$(n+1)m=nm+m$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=148#L146)

### L153 baseChange_linearFrob

由潜在晶体性作张成归纳。对近单位固定的生成元，$f$ 的近单位等变性使其换基像仍固定，故两端可用 linearFrob_apply。在此处等式就是 $f$ 在 $s$ 处等变的张量版。两侧线性，结论延至全空间。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=156#L153)

### L158 commute_coefEnd_linearFrob

取 $f$ 为 $T$ 上的乘 $a$，它与表示作用交换。用 baseChange_linearFrob，其换基就是 coefEnd，得到交换性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=159#L158)

### L163 linearFrob_twist_cyclotomicGp

由 exists_tate_twist_unit 取周期单位 $u$，乘 $u$ 将 $\rho$ 的近单位固定周期送到 $\sigma=\chi^{-d}\rho$ 的固定周期。对 Weil 对 $(s,m)$，组合在乘 $u$ 后给 $\rho$ 的作用乘上 $u p^{md}$，这是该引理的变换公式。用 linearFrob_apply 并消去 $u$，得到两个线性算子在 $\rho$ 的固定周期上相差 $p^{md}$。由张成得算子等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=167#L163)

### L175 IsKilledBy.of_jointly_injective

将等变条件限制到 nearOne 得源的潜在晶体性，由 IsAdmissible.of_jointly_injective。对 $Q$ 作 Horner 归纳。baseChange_linearFrob 保证换基后的 $f_i$ 交换变量算子，系数项则由 $\phi$-半线性送到 $\phi$ 映射后的系数；该相容式先在纯张量上验证，再按加法延拓。于是 $Q$ 作用后的各个像等于 $P$ 在对应目标上的作用，为零。由 exists_retraction 的联合单射性，$Q$ 的作用为零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=181#L175)

### L185 IsCrystalline.linearFrob_eq_one

晶体性给出全 $\Gamma$ 固定的向量张成。对这些向量用 linearFrob_apply（$m=0$），所得作用恰为 $s$ 的作用，等于恒等。因此线性算子是 $1$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=187#L185)

### L195 IsPotCrys.eventually_linearFrob_eq_one

取 $T$ 的有限 $R$-基，将每个 $1\otimes e_i$ 写成有限个近单位固定周期的线性组合。取共同的单位元邻域使所有出现的向量均固定。对该邻域中满足惯性条件的 $g$，linearFrob_apply 给各周期上的恒等，故也固定 $1\otimes e_i$。它与 coefEnd 交换，所以固定任意 $1\otimes t$，再由张量生成性得算子为 $1$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=202#L195)

### L206 baseChangePairing_mem_fixedPeriods

取两个最终固定条件的交。对这样的 $g$，由 baseChangePairing_map 和配对等变性，配对值的作用等于两个作用后向量的配对，故不变。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=208#L206)

### L212 IsAdmissible.of_bilinear

只须证每个 $1\otimes t'$ 在固定向量的张成中。配对的张量线性化满射，故可写成纯张量配对值的有限和。每个输入的纯张量由其固定周期张成，由双线性展开及 baseChangePairing_mem_fixedPeriods，每个展开项都是固定配对值的标量倍数，结论成立。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=216#L212)

### L220 linearFrob_baseChangePairing

由两边潜在晶体性，只需在两边的近单位固定生成元上检验双线性等式。配对值仍是固定周期，三处都可用 linearFrob_apply，余下即配对在 $s$ 处的等变性与周期环作用的乘法性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=223#L220)

### L234 IsAdmissible.of_pairing

记 $B$ 为按 $\mathbf Z_p$ 限制标量的配对。取 $T$ 的有限 $R$-基 $e_i$，对 $x$ 而言所有 $B(x,e_i)$ 为零蕴含相应的线性形式为零，故这些映射联合单射。由 exists_retraction，它们换基后有左逆 $\Psi$。将每个 $1\otimes e_i$ 展开为沿 $F$ 固定周期 $d_{ij}$ 的线性组合。与 $d_{ij}$ 配对的映射沿 $F$ 等变，目标是 $\chi^c$ 的周期模，此特征可容许。用原展开的系数线性重组这些配对值，再用 $\Psi$，得到联合映射的左逆。应用 IsAdmissible.of_retraction 得 $\sigma$ 可容许。

若 $\operatorname{toGp}(s)$ 在惯性中，$\chi^c$ 是晶体表示，故其 $\beta_{s,0}$ 为恒等。将 linearFrob_baseChangePairing 用于配对，得联合施 $\beta_{s,0}$ 不变。由 linearFrob_mul 和零次幂公式，$\sigma$ 的 $\beta_{s^{-1},0}$ 是其 $\beta_{s,0}$ 的逆。因此 $\sigma$ 的 $\beta_{s^{-1},0}$ 与 $\rho$ 的 $\beta_{s,0}$ 互为配对的伴随。反复使用此等式可移过所有算子幂。$R$-双线性可把系数移到另一边，且系数作用与算子交换，故对任意 $Q$ 有相同的多项式伴随式。若 $Q$ 消去 $\rho$ 的算子，将另一边与每个 $1\otimes e_i$ 配对必均为零。由 $\Psi$ 所给的联合单射性，$Q$ 消去 $\sigma$ 的逆惯性算子。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean&view=source&end=254#L234)
