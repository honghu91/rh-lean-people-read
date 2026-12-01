# 晶体格的 Kisin 框架定理

### L18 Lift.KummerChart.JumpLattice.exists_functional_extend

在 $B_{\mathrm{dR}}$ 上把 $f$ 看作目标线性映射空间中的一个向量。$B_{\mathrm{dR}}\otimes_{A_{\inf}}W(C^\flat)$ 中的 $1$ 非零，所以由 exists_extend_of_notMem，存在以 $f$ 为其在 $1$ 处的值的线性映射。用换基及张量的泛性质将它改写成 $\mu$，则 $\mu(1\otimes t)=f(t)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FFrameTheorem.lean&view=source&end=21#L18)

### L31 Lift.KummerChart.JumpLattice.equivariant_iff_basisValues

将 $g$ 作用到行向量与 $A$ 的积上，作用可分别移入两个因子。插入余循环等式 $\rho(g)g(A)=A$，并消去右乘的可逆矩阵 $g(A)$。剩下的等式是 $\mu'$ 与 $\mu$ 的变换关系在格的各基向量上成立。由 apply_eq_of_mem_fracSpan，基上的等式延至分式张成空间，其中含所有 $1\otimes t$。反向在基向量上代入即可。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FFrameTheorem.lean&view=source&end=39#L31)

### L41 Lift.KummerChart.JumpLattice.kisinAinf_le_fracSpan

展开 kisinAinf 的第一个成员条件，某个 $\tau$ 的幂把向量送入 ainfLattice。这个幂在所取的饱和化乘子集合中，故向量属于 fracSpan。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FFrameTheorem.lean&view=source&end=42#L41)

### L44 Lift.KummerChart.JumpLattice.类型类实例 L44

沿 $A_{\inf}\to W(C^\flat)$ 应用 IsTorsionFree.trans_faithfulSMul，利用中间环的忠实标量作用及张量环境上的无挠性得到所需实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FFrameTheorem.lean&view=source#L44)

### L52 Lift.KummerChart.JumpLattice.frame_theorem

记 $a=\mathrm{jumpBound}(L)$、$S=k.S$、$E=k.E$，取格的一组 $\mathbf Z_p$ 基。由 exists_isPeriodMatrix，以 $[-a,a]$ 为跳跃范围，选晶体周期矩阵 $M$ 与相应的 $U,v$，再由 exists_frame 取 $Q,Q',Z,Y,B$。使用的关系包括 $QQ'=\tau^{2a}I$、$UZ=E^{2a}Q$、$YZ=E^{2a}I$ 和 $\varphi(Q)=v^aQB$。记按原基取线性组合的映射为 $s$。因 $\tau$ 在 $W(C^\flat)$ 中为单位，取 $n_i$ 满足 $\tau^a n_i=s(Q_{\cdot i})$。记 $\nu_m(t)=\sum_i t_i\varphi^m(n_i)$，则 [晶体表示给出周期矩阵](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FCrystallinePeriodMatrix.lean#l34-liftchartischartofexists_isperiodmatrix) · [周期矩阵的有限高标架](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixFrame.lean#l53-liftchartisperiodmatrixexists_frame)
$$
\varphi^m(\tau^a)\nu_m(t)=s(\varphi^m(Q)t).
$$
令 $\psi_m$ 为周期环先施 $\varphi^m$ 再嵌入 $B_{\mathrm{dR}}$ 的映射。由 L31 及 $M$ 的余循环关系，$\mu$ 是等变形式当且仅当行向量 $b_m(\mu)=\operatorname{basisValues}(\mu)\psi_m(M)$ 的坐标被 $\Gamma'$ 固定。因此这些坐标在 $\mathrm{hodgeFil}(0)$ 和 $\mathrm{valueField}(0)$ 中。结合上式、$U=(E\tau)^a M$ 在周期环中的关系以及 $UZ=E^{2a}Q$，消去单位 $\psi_m((E\tau)^a)$，得到
$$
\varphi^m(E)^a\mu(\nu_m(t))=b_m(\mu)\,\varphi^m(Z)t .
$$
对单一坐标使用此式，得 $n_i\in L.\mathrm{kisinAinf}$。确实 $\tau^a n_i$ 在原格内，且在正次数 $m$，$\varphi^m(E)$ 在 Hodge 零层条件中可消去，因为它不被 $E$ 整除。同一公式在任意 $l$ 给 $\varphi^l(n_i)\in\mathrm{valueFieldPoints}(\mathrm{frobKisinAinf}(l))$，所需值域包含由 $Z$ 的双交换子条件及 $\varphi^l(E)$ 的值域性质给出。

对任一 $B^+$-子模 $W$，若所有晶体形式在 $\nu_m(t)$ 上的值均落在 $W$，则 $\varphi^m(E)^{2a}t_i$ 的像也落在 $W$。为此用 L18 将 $\psi_m(M^{-1})$ 的各行延拓为形式。对应的 $b_m$ 是单位矩阵各行，所以这些形式等变，且基上的值来自晶体周期环。用 $\varphi^m(Y)$ 的第 $i$ 行对各形式值乘 $\varphi^m(E)^a$ 后作线性组合，代入 $YZ=E^{2a}I$ 得到结论。另由 $QQ'=\tau^{2a}I$，若 $x=s(\alpha)$ 在原格内，则 $\tau^a x=\nu_0(Q'\alpha)$。

先证关系保留。设 $f:A_{\inf}\to S$ 为 $S$ 线性映射，各 $v_i$ 属于分式张成空间中的值域点，且 $\sum_i c_i v_i=0$。取适当的非零公分母，将系数换成 $f(c_i)$ 后的和乘上该公分母，使之落入原格，再乘 $\tau^a$ 写成 $\nu_0(t)$。任取晶体形式，各 $v_i$ 的求值都在值域中，由 sum_map_mem_of_valueField，原关系求值后将 $c_i$ 换为 $f(c_i)$ 仍得零。取 $W=0$ 用系数检验，得各 $t_i=0$，由环境无挠性消去公分母与 $\tau^a$。 [值域上的系数替换引理](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean#l82-liftkummerchartsum_map_mem_of_valuefield)

再证张成。对 $x\in L.\mathrm{kisinAinf}$，某个 $\tau^N x$ 在原格，故 $\tau^{a+N}x=\nu_0(t)$。若右边表示的是一个正次 $\tau$ 倍数，则施 $\varphi^{m+1}$ 并用 $E\mid\varphi^{m+1}(\tau)$，各晶体形式的值在 $\mathrm{hodgeFil}(1)$。系数检验给 $E\mid\varphi^{m+1}(E)^{2a}\varphi^{m+1}(t_i)$，异次的 $E$ 因子可消去。用 tau_dvd_of_theta_frobEnd 得 $\tau\mid t_i$，故可在组合中消去一个 $\tau$。重复得到 $x=\nu_0(t')$。因此 $n_i$ 在 $A_{\inf}$ 上张成。施 $\varphi^l$ 得相应的 $A_{\inf}$ 系数表示。对值域点，将此表示写成含 $-x$ 的零关系，应用已证的关系保留性质及 $k.\mathrm{coord}_0(1)=1$，便可把系数换成 $S$ 中的系数。于是 $\varphi^l(n_i)$ 在 $S$ 上张成该值域点模。取 $l=0$ 并用 span_span_of_tower 得 $L.\mathrm{kisinAinf}=A_{\inf}L.\mathrm{kisinModule}$。

若 $3k.e\le p^l$ 且 $k.e A\le p^l\delta$，用 radius_lemma 分解 $\varphi^l(Z)=\varphi^l(E)^a DV$，其中 $D$ 被 $\Gamma'$ 固定。该引理将 $p^{4\delta}$ 倍的系数向量置于满足 $Vy=r+E^Aw$ 的系数向量的 $S$ 张成中，$r$ 为自然数向量。将这些系数代入 $\nu_l$ 和求值公式，$r$ 的贡献由 $b_l(\mu)$ 与 $D$ 的不变性固定，余项因含 $E^A$ 且其余因子在零层而落入 $\mathrm{hodgeFil}(A)$。滤层在 $g$ 下稳定，故这些向量满足所需的差值条件，它们张成 $p^{4\delta}x$。 [半径引理与统一分母](/proof/notes?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean#l60-liftchartradius_lemma)

对晶体形式及 $y=\nu_0(c)$、$c_i\in S$，$b_0(\mu)$ 的各坐标来自 $B_{\mathrm{cris}}$ 的不变元。由 exists_mem_bicommutant_of_fixed 取其在双交换子中的代表 $b$。双交换子含 $Z$ 的各条目和 $S$ 的像，故 $bZc$ 在其中，并由求值公式映到 $E^a\mu(y)$。若所有 $E^{2a}\mu(x)$ 属于 $B^+\cdot d$，对 $x=\nu_0(t)$ 将系数检验用于 $\nu_0(E^{2a}t)$，得各 $E^{2a}(E^{2a}t_i)$ 的像被 $d$ 的像整除。用 $B^+\to B_{\mathrm{dR}}$ 单射及题设对 $d$ 的消因子条件（先去外层，再去内层的 $E^{2a}$），得 $d\mid t_i$，故 $x\in dL.\mathrm{kisinAinf}$。

最后，$\tau^a\nu_0(t)=s(Qt)$ 给出 $\tau^a L.\mathrm{kisinAinf}\subseteq L.\mathrm{ainfLattice}$，而用 $Q'$ 表示的原格倍数给出反向的倍乘包含。对于 $S$ 上写成 $\nu_0(c)$ 的向量，利用 $\varphi(\tau)=E\tau v$ 及 $\varphi(Q)=v^aQB$，在坐标公式中消去公共的 $\tau^a v^a$，得到 $k.\mathrm{frobEUnit}(0)^a\varphi(\nu_0(c))=\nu_0(B\varphi(c))$。右边系数仍在 $S$，给出 Frobenius 所需的包含。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FFrameTheorem.lean&view=source&end=162#L52)
