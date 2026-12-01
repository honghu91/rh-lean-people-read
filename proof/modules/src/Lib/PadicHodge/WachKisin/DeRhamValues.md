# de Rham 周期值域与滤过稳定性

### L15 Lift.phiInvToBdR

先在 $A_{\inf}$ 上施加 Frobenius 的 $a$ 次逆幂，再用环映射送入 $B_{\mathrm{dR}}$，即 $r\mapsto\varphi^{-a}(r)$ 的结构像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=16#L15)

### L22 Lift.KummerChart.valueField

在 $\Gamma'$ 的固定域上，取所有 $b\,\varphi^{-a}(s)$ 生成的中间域，其中 $b$ 是双交换子 $S_B$ 的元素在 $B_{\mathrm{dR}}$ 中的像，$s\in S$。取 $b=1$ 或 $s=1$ 得到两个单独的生成族。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=23#L22)

### L28 Lift.phiInvToBdR_eq_zero_iff

$A_{\inf}$ 到 $B_{\mathrm{dR}}$ 的映射单射，且 $\varphi^{-a}$ 是自同构。因此这个复合的值为零等价于 $r=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=29#L28)

### L31 Lift.smul_mem_hodgeFil

将 $x$ 写成 $t^n y$，其中 $y\in B_{\mathrm{dR}}^+$。Galois 作用保持 $B_{\mathrm{dR}}^+$，且把 $t^n$ 变为 $t^n$ 乘一个单位，即相应的 cyclotomic 特征值的 $n$ 次幂。故 $g(x)$ 仍属于 $t^n B_{\mathrm{dR}}^+$，整数 $n$ 为负时单位幂同样适用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=33#L31)

### L37 Lift.KummerChart.类型类实例 L37

将图的 Galois 幺半群经第二投影及 `toGp` 映到 Galois 群，再拉回后者在 $B_{\mathrm{dR}}$ 上的保环作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=38#L37)

### L40 Lift.KummerChart.类型类实例 L40

把幺半群元素写成其 $\Gamma$ 分量的像。其作用通过对应的 Galois 自同构，在结构嵌入 $A_{\inf}\to B_{\mathrm{dR}}$ 上相容，故 $g(r x)=g(r)g(x)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source#L40)

### L42 Lift.KummerChart.smul_phiInvToBdR

由 `smul_phi_pow_comm`，Galois 作用与 Frobenius 的 $a$ 次幂交换，因此也与其逆交换。结构映射保 Galois 作用，故两种复合相同。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=43#L42)

### L45 Lift.KummerChart.galMonoid_smul_mem_hodgeFil

该作用经 L37 由 Galois 群作用给出。所以直接对其 Galois 像应用 L31。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source#L45)

### L49 Lift.KummerChart.phiInvToBdR_mem_hodgeFil_one_iff

$\varphi^{-a}(r)$ 的 de Rham 像在 $\mathrm{Fil}^1$ 当且仅当 $\theta(\varphi^{-a}(r))=0$。扭转的 Fontaine 映射在 $r$ 上的值就是 $\theta(\varphi^{-a}(r))$。由扭转 Fontaine 映射的核的整除判据，这恰是 $\varphi^a(E)$ 整除 $r$。 [第一滤过与 Fontaine 映射的核](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FDeRhamFiltration.lean#l48-algebramap_mem_hodgefil_one_iff) · [扭转 Fontaine 映射的核](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean#l27-liftfrobe_dvd_iff) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=50#L49)

### L54 Lift.KummerChart.mul_mem_hodgeFil_iff_of_not_frobE_dvd

由 L49，$\varphi^{-a}(r)$ 的 de Rham 像在 $B_{\mathrm{dR}}^+$ 内且不在其极大理想中，故为单位。它的任意整数次幂也是单位。给定滤过级是 $B_{\mathrm{dR}}^+$ 子模，乘单位与乘其逆分别给出等价式的两个方向。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=57#L54)

### L61 Lift.KummerChart.frobE_zpow_mem_hodgeFil

$\varphi^{-a}(\varphi^a(E))=E$。$E$ 在 $B_{\mathrm{dR}}^+$ 中与 $\xi$ 相伴，$\xi$ 又与 $t$ 相伴。若用单位 $w$ 写 $Ew=t$，则 $E^m=t^m w^{-m}$，故属于 $\mathrm{Fil}^m$。单位的整数次幂也覆盖 $m<0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=63#L61)

### L65 Lift.KummerChart.phiInvToBdR_mem_valueField

在 L22 的生成元取第一项 $b=1$，第二项取给定 $s$，便得到 $\varphi^{-a}(s)$ 的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=66#L65)

### L68 Lift.KummerChart.valueField_zero_le

在 $a=0$ 时，生成元是 $bs$。$s$ 经 $A_{\inf}\to B^+$ 的像已在 $S_B$ 中，故 $bs$ 仍来自 $S_B$。将这个乘积作为 $\mathcal K_a$ 的生成元的第一项，并取第二项为 $1$，可见每个 $\mathcal K_0$ 的生成元都在 $\mathcal K_a$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=69#L68)

### L73 Lift.KummerChart.mem_valueField_of_fixed

对固定的 $x$，每个 Galois 差 $g(x)-x$ 都在零子模。由 `BdR.exists_sub_mem_of_smul_sub_mem`，$x$ 与某个来自 $\Gamma'$ 固定域的常数之差也在零子模。故 $x$ 等于该常数的像。该像在 $\mathrm{Fil}^0$，也在作为中间域的 $\mathcal K_0$ 内。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=75#L73)

### L77 Lift.KummerChart.coord₀_one

将坐标回缩在 $S$ 上为恒等的公式 `coord₀_coe` 应用于 $1\in S$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source#L77)

### L82 Lift.KummerChart.sum_map_mem_of_valueField

记 $\eta$ 为 $\varphi^{-a}$ 后接结构嵌入到 $B_{\mathrm{dR}}$ 的复合。令 $A$ 为固定域上由 $b\eta(s)$ 生成的子代数，则 $\mathcal K_a$ 是 $A$ 的分式域。因指标有限，可取共同的非零分母 $d\in A$，使 $w_l=dv_l\in A$。生成族在乘法下封闭并含 $1$，故每个 $w_l$ 是有限和 $\sum_{b,s} c_{l,b,s}\,b\eta(s)$，其中 $c_{l,b,s}$ 在固定域内。

共轭映射 $f'=\varphi^{-a}f\varphi^a$ 在 $A_{\inf}$ 上是 $S$-线性的，因为 $\varphi^a$ 把 $S$ 送入 $S$，而 $f$ 保 $S$-标量。对有限族 $b\,\varphi^{-a}(s r_l)$ 在 $B^+$ 的像及上述固定域系数，应用延拓的整除引理，得到延拓后的加权和等于原和乘某个 $u\in B_{\mathrm{dR}}^+$。延拓对 $S_B$ 线性，在 $A_{\inf}$ 的像上与 $f'$ 相容，且 $f$ 对 $S$ 线性。因此延拓作用到各项时保留 $b$，把 $\varphi^{-a}(s r_l)$ 换为 $\varphi^{-a}(s f(r_l))$。恢复对 $l$ 的求和得 $\sum_l w_l\eta(f(r_l))=u\sum_l w_l\eta(r_l)$。在 $B_{\mathrm{dR}}$ 中消去共同的非零分母 $d$，因此新和是旧和的 $B_{\mathrm{dR}}^+$ 标量倍，仍在给定子模内。 [延拓后的和式整除性](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean#l26-liftchartischartofdvd_extendtobplus) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=97#L82)

### L101 Lift.KummerChart.smul_sub_mem_hodgeFil_of_valueField

由 $x\in\mathrm{Fil}^0$，将它写成 $B_{\mathrm{dR}}^+$ 元素的像。用 `exists_Ainf_approx` 取 $m$ 和 $r\in A_{\inf}$，使 $p^m x$ 与 $r$ 的结构像之差在 $\mathrm{Fil}^1$。把该关系写成以 $(p^m x,-1)$ 为系数、与 $(\varphi^{-a}(1),\varphi^{-a}(\varphi^a r))$ 配对的和。两个系数在 $\mathcal K_a$ 中。将 L82 用于坐标回缩 $\mathrm{coord}_0$，由 L77 得
$$
p^m x-\varphi^{-a}(s)\in\mathrm{Fil}^1,\qquad
s=\mathrm{coord}_0(\varphi^a r)\in S.
$$
令 $A=(g-1)\sum_l t_l$ 表示题设的作用算子。假设给出 $\varphi^a(E)$ 整除 $A(s)$。由 Frobenius 与作用交换，以及第一滤过的整除判据，$A(\varphi^{-a}(s))\in\mathrm{Fil}^1$。该滤过在各群元作用下稳定，故对上式的逼近误差施加 $A$，仍在 $\mathrm{Fil}^1$。两项相加得 $p^m A(x)\in\mathrm{Fil}^1$，因为群作用固定 $p$。由于 $\varphi^a(E)$ 不整除 $p$，可按单位倍数的滤过判据消去 $p^m$。 [第一滤过的整除判据](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean#l49-liftkummerchartphiinvtobdr_mem_hodgefil_one_iff) · [扭转后的 E 不整除 p](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean#l151-liftkummerchartnot_frobe_dvd_p) · [乘单位保持滤过](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean#l54-liftkummerchartmul_mem_hodgefil_iff_of_not_frobe_dvd) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean&view=source&end=111#L101)
