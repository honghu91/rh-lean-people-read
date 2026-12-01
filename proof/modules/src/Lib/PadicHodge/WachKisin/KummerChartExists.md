# Weil 对、Witt 常数与 Kummer 图的存在性

### L24 IsWeilPair.mul

对逆元，乘法次序反转。在剩余域上两个作用是分别取 $p^m$ 次幂和 $p^{m'}$ 次幂，复合就是取 $p^{m+m'}$ 次幂。用 IsFrob.mul_iff 和 $j$ 保持乘法得到所需 Weil 对。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=25#L24)

### L27 IsWeilPair.pow

由 IsFrob.pow，第 $n$ 次幂在剩余域上取 $(p^m)^n$ 次幂。利用 $(p^m)^n=p^{nm}$、$j(s^n)=j(s)^n$ 与逆元和幂可交换。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=28#L27)

### L32 IsWeilPair.eq_pow_of_isFrob

取素数 $\ell>p$。因 $p\nmid\ell$，$\ell$ 在 $p$ 处的乘法赋值为 $1$。对 $j(s)^{-1}$ 的两种 Frobenius 描述分别用 IsFrob.cycChar_eq，其 $\ell$ 进圆分特征值既是 $q$ 又是 $p^m$。自然数嵌入 $\mathbb Z_\ell$ 单射，故 $q=p^m$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=35#L32)

### L46 Lift.wittToQpBar

将 $W(\mathbb F_{p^f})$ 映入 $A_{\inf}$ 后施加 $\theta$，再包含进 $\mathbb C_p$。Witt 常数环代数于 $\mathbb Z_p$，由 exists_algHom_lift 可将该代数同态提升到 $\overline{\mathbb Q}_p$。取一个这样的提升。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=47#L46)

### L49 Lift.coe_wittToQpBar

exists_algHom_lift 的选择性质说，提升送到 $\mathbb C_p$ 后与原来的 $\theta$ 复合相等。对 $c$ 求值即得。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=50#L49)

### L52 Lift.wittToQpBar_injective

$W(\mathbb F_{p^f})$ 整于 $\mathbb Z_p$。提升的核在 $\mathbb Z_p$ 的收缩为零，因为提升是 $\mathbb Z_p$-代数同态且 $\mathbb Z_p$ 嵌入目标。用 Ideal.eq_bot_of_liesOver_bot 得核为零，故提升单射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=53#L52)

### L55 Lift.smul_witt_eq_iff

由 WittFq.exists_smul_algebraMap_eq，$g$ 作用于 $c$ 的像仍是某个 $b$ 的像。因 Witt 系数嵌入单射，左边等价于 $b=c$。对作用式施加 $\theta$，由 $\theta$ 等变和 coe_wittToQpBar，得 $w(b)=g(w(c))$，其中 $w$ 为 wittToQpBar。两次嵌入的单射性给出 $b=c$ 当且仅当右侧的固定条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=58#L55)

### L71 Lift.FrobGroup

用乘法记号书写加法群 $\mathbb Z$，并与 $\Gamma$ 取直积。群运算、单位及逆都逐分量定义，群律从两因子继承。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L71)

### L74 Lift.FrobGroup.snd

取第二坐标。直积逐分量相乘，所以投影保持乘法与单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L74)

### L78 Lift.FrobGroup.φ

定义 $\varphi$ 为第一坐标对应整数 $1$、第二坐标为 $\Gamma$ 单位元的直积元素。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L78)

### L81 Lift.FrobGroup.inr

取第二因子的包含，送 $g$ 到 $(0,g)$。直积的乘法给出它保持乘积与单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L81)

### L83 Lift.类型类实例 L83

$\mathbb Z$ 用 Frobenius 自同构的整数幂作用，$\Gamma$ 经 $j$ 用倾斜环自同构作用。后者保持 $p$ 次幂，故与 Frobenius 及其所有整数次幂交换。两种作用于是合成直积群的环自同构作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=85#L83)

### L87 Lift.phi_smul_oFlat

$\varphi$ 的第二坐标是单位元，而第一坐标的作用是取 $p$ 次幂。由 frobEnd_apply，这就是 $\mathcal O^\flat$ 的 Frobenius。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=88#L87)

### L90 Lift.frobGroup_phi_smul

对每个 Witt 坐标，$\varphi$ 的作用是倾斜环上的 Frobenius（phi_smul_oFlat）。Witt 向量的 Frobenius 在特征 $p$ 底环上正是逐坐标施加它，由外延性得等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L90)

### L92 Lift.phi_smul_wittCFlat

$C^\flat$ 上由 $\varphi$ 诱导的环同态与取 $p$ 次幂在 $\mathcal O^\flat$ 上相同（phi_smul_oFlat），由分式域的外延性在全域相同。再用 frobenius_eq_map_frobenius，得两个 Witt 作用一致。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=94#L92)

### L96 Lift.FrobGroup.phi_pow_smul

将群元素 $\varphi$ 的作用迭代 $n$ 次。每次由 frobGroup_phi_smul 等于 Frobenius，复合即 $n$ 次迭代。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=97#L96)

### L101 Lift.isUnit_teichmuller_sub

$[a]-[b]$ 的首 Witt 坐标是 $a-b\ne0$。它在有限子域中可逆，故在倾斜整环中可逆。由 Ainf.isUnit_iff_isUnit_constantCoeff，原差是单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=102#L101)

### L104 Lift.类型类实例 L104

$|\mathbb F_{p^f}|=p^f$，单位群恰有 $p^f-1$ 元且循环。由 of_card_le 给出所需阶数的单位根。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=105#L104)

### L109 Lift.exists_flatFq_root

若 $x=0$，取 $a=0$。若 $x\ne0$，取有限域单位群的生成元 $g$，令 $q=p^f-1$。Teichmüller 提升保持乘法，且两不同提升相差单位（isUnit_teichmuller_sub），故经 $s$ 后仍不同。于是 $s([g])$ 是原始 $q$ 次根。由 eq_pow_of_pow_eq_one，满足 $x^q=1$ 的 $x$ 是它的某个幂，取 $a$ 为 $g$ 的同次幂。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=113#L109)

### L115 Lift.fixes_roots_iff_fixesLambda

设 $g$ 固定所有 $q=p^f-1$ 次单位根。非零有限域元素的 Teichmüller 提升在代数闭包中的像是 $q$ 次单位根，零也被固定。由 smul_witt_eq_iff，这些提升都被固定。观察其首 Witt 坐标，得到 $g$ 固定每个有限域元素，故逐坐标固定整个 Witt 常数环。反向若 $g$ 固定该环，则由 exists_flatFq_root，每个 $q$ 次单位根都是某个提升的像，再用 smul_witt_eq_iff 得其固定。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=118#L115)

### L131 Lift.exists_smul_teichmuller_eq

对 $y=u,v$ 及每个 $n$，第 $n$ 个去倾斜根 $y_n$ 满足 $y_n^{p^n}=y^\sharp$，所以其 $p^ne$ 次幂是 $\pi$。指数非零，故这些根均来自 $\overline{\mathbb Q}_p$。在给定闭子群 $C$ 内，令 $X_n$ 由把 $u_n$ 送到 $v_n$ 的元素组成。作用连续使 $X_n$ 闭，根上的传递性使其非空。相邻根由取 $p$ 次幂联系，故 $X_{n+1}\subseteq X_n$。$G_p$ 紧，所以这些闭集有公共元素 $g$。将根列逐项模 $p$ 化，由 Perfection.ext 得 $gu=v$，再取 Teichmüller 提升。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=145#L131)

### L149 Lift.KummerChart

在 Chart 上加子群 $\Gamma'$，要求其指数与 $p$ 互素。它的像须固定 Witt 常数及 $\theta(z)$，也须包含固定这两者的每个 $G_p$ 元素。要求单位元附近的元素属于 $\Gamma'$，并对每个 $l\ge0$ 给出其中某个 $g$ 使 $j(g)z=[\epsilon]^l z$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=154#L149)

### L156 Lift.KummerChart.thetaPhiInv_phi_pow

对 $a$ 归纳。零次是 $\theta\varphi^0=\theta$。后继时先把多出来的一次 $\varphi$ 作用识别为 frobEnd，再用 thetaPhiInv_succ 约去一次正、逆 Frobenius，最后用归纳假设。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=157#L156)

### L162 Lift.KummerChart.differentExp

分歧指数 $e=1$ 时取 $0$，其余情形取 $v_p(e)+1$。这是 differentExp 的两个定义分支。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L162)

### L165 Lift.KummerChart.IsUnramified

要求同时满足 $E=z+p$、$e=1$ 与 differentExp 为零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source#L165)

### L167 Lift.KummerChart.chart_isChartOf

固定 Witt 常数和 $\theta(z)$ 的元素由 $k$ 的 isChartOf 属于 $j(\Gamma')$。将其原像从 $\Gamma'$ 包含进 $\Gamma$，便表明它属于 $j(\Gamma)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=168#L167)

### L173 Lift.exists_kummer_chart

记 $H=j(\Gamma)$，$K=\overline{\mathbb Q}_p^H$。$H$ 开，由 IsLocalGalois.of_finite 得 $K$ 的局部域资料，包括分歧指数 $e$、正剩余次数 $f$、$ef=[G_p:H]$，且剩余域有 $p^f$ 元。取 Frobenius 提升 $\phi\in H$，其非负幂与惯性元的乘积在 $H$ 中稠密。离散赋值环中取均匀化元 $\pi$，赋值公式给出 $\pi^e v=-p$，其中 $v$ 为单位。若 $e=1$，可把 $\pi$ 换成 $-p$，于是 $v=1$。

由 apply_eq_pow_of_isFrob，$\phi$ 的任意幂乘惯性元作用于 $q=p^f-1$ 次根时，是取 $p^{fn}$ 次幂，其中 $n$ 是该幂的指数。因 $p^{fn}\equiv1\bmod q$，这些元素均固定这些根。固定条件闭，故所有 $H$ 都固定它们。由 fixes_roots_iff_fixesLambda，$H$ 固定 Witt 常数。于是 Witt 常数通过 wittToQpBar 落在 $K$ 的整数环里，因为其 $\mathbb C_p$ 像是整数。

令 $\kappa:\mathcal O_K\hookrightarrow\mathcal O_C$。图的求值引理给出 $W(\mathbb F_{p^f})[[X]]\to A_{\inf}$，使 $\theta$ 下 $X$ 对应 $\kappa(\pi)$，且任一映为 $\kappa(v)$ 的单位级数均可构成所需图。由 $\pi^e v=-p$，在 $\mathcal O_C$ 中被所有 $\pi$ 幂整除便被所有 $p$ 幂整除，故 $\pi$ 进拓扑分离。在 $\mathcal O_K$ 模 $\pi$ 的剩余域中，每个剩余类由某个 Teichmüller 常数表示。因此任意整数可写为该常数加 $\pi$ 乘另一个整数。对源的 $X$ 进完备性和目标的 $\pi$ 进分离性应用逐次逼近引理，给每个 $x\in\mathcal O_K$ 取一个级数提升 $V(x)$。 [由均匀化元与单位构造图](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l125-liftexists_chart_of_pow_mul_eq_neg) · [完备环上的逐次逼近](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FSuccessiveApprox.lean#l26-mem_range_of_approx)

取 $A=V(v)-V(1)+1$，它提升 $v$，且 $v=1$ 时它为 $1$。$A V(v^{-1})$ 经 $\theta$ 求值为 $1$，故它与 $1$ 的差映为零，不能是单位。由局部环的 isUnit_of_mem_nonunits_one_sub_self，该乘积是单位，进而 $A$ 是单位。由求值映射的性质得到图，$\theta(z)=\kappa(\pi)$ 且 $E=z^e A+p$。

$H$ 固定图的常数及 $\theta(z)$。反过来，固定这两者的 $\sigma$ 由 Chart.smul_theta_of_fixesThetaZ 固定 $\theta(S)$。每个非零 $K$ 元素或其逆属于整数环，因此可写成某级数的 $\theta$ 值。$\sigma$ 因而固定 $K$，属于闭子群 $H$。取 $\Gamma'=\Gamma$，其指数为 $1$，含近单位元的条件立即成立。局部惯性在均匀化元的任意次数根上传递，因此可对图的倾斜坐标 $\varpi$ 和 $\epsilon^l\varpi$ 应用 Teichmüller 共轭引理，两者的去倾斜像均为 $\pi$。所得 $H$ 元素可从 $\Gamma$ 提升，给出 $j(g)z=[\epsilon]^l z$。 [惯性在均匀化元的根上传递](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean#l66-islocalgaloisexists_inertia_smul_eq_of_pow_eq)

最后若 $H$ 含绝对惯性，局部域的分歧指数是 $1$，上面的归一化使 $A=1$，所以 $E=z+p$ 且 differentExp 为零。最初取得的 $\phi$ 即所需 $p^f$-Frobenius。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChartExists.lean&view=source&end=211#L173)
