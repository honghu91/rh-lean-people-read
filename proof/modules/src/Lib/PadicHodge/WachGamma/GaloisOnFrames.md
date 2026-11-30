# Galois 作用下的 Kisin 格稳定性

### L14 Lift.KummerChart.JumpLattice.pow_smul_gal_sub_mem_span_of_dvd

假设对双交换子内每个 $y$，元素 $d$ 在 $B^+$ 中整除 $g(y)-y$。在 $B_{\mathrm{dR}}$ 中记 $b=E^m$，假设 $bx=s$，其中 $s$ 来自双交换子。$b$ 也来自双交换子，故可写 $g(s)-s=dt$、$g(b)-b=dr$，其中 $r,t$ 取自 $B^+$。由 `associated_smul_E`，$g(b)$ 与 $b$ 相伴，取单位 $v$ 使 $v g(b)=b$。由 $g(b)g(x)=g(s)$ 和 $bx=s$，
$$
bg(b)(g(x)-x)=b(g(s)-s)-(g(b)-b)s=d(bt-rs).
$$
乘 $v$ 得 $b^2(g(x)-x)=d\,v(bt-rs)$。该倍数来自 $B^+$，故所求元素属于由 $d$ 在 $B_{\mathrm{dR}}$ 中的像生成的 $B^+$-子模。 [Galois 作用保持 E 的相伴类](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean#l37-liftchartassociated_smul_e) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FGaloisOnFrames.lean&view=source&end=22#L14)

### L26 Lift.KummerChart.JumpLattice.conjForm_mem_forms

设 $\mu\in L.\mathrm{forms}$ 且 $g\Gamma'g^{-1}\subseteq\Gamma'$。共轭泛函为 $\mu^g(x)=j(g)^{-1}\mu(gx)$，其中 $j=\operatorname{toGp}$。取 $h\in\Gamma'$，则 $ghg^{-1}\in\Gamma'$。在 $1\otimes\rho(h)t$ 上求值，可用 $\mu$ 对 $ghg^{-1}$ 的协变式，所用向量为 $\rho(g)t$。再在值域作用以 $j(g)^{-1}$，群同态律将 $j(g)^{-1}j(ghg^{-1})$ 化为 $j(h)j(g)^{-1}$，即得 $\mu^g$ 对 $h$ 的协变性。 [共轭泛函的定义](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FArrow.lean#l31-conjform) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FGaloisOnFrames.lean&view=source&end=27#L26)

### L31 Lift.KummerChart.JumpLattice.smul_mem_kisinAinf

设 $g\Gamma'g^{-1}\subseteq\Gamma'$，逐一验证 `kisinAinf` 的两个条件。若 $\tau^n x$ 属于 $A_{\inf}$-格，则 $g(\tau)^n g(x)$ 也属于该格，由 `smul_mem_ainfLattice` 及半线性。$g(\tau)$ 与 $\tau$ 相伴，可把这个倍数换成 $\tau^n$，故 $g(x)$ 仍在饱和中。

对任意 $n\ge1$ 和允许的 $\mu$，Frobenius 与群作用交换，且上一条给出 $\mu^g\in L.\mathrm{forms}$。所以 $\mu(\varphi^n g(x))=j(g)\mu^g(\varphi^n x)$。原假设保证右边被作用前属于零阶 Hodge 滤过，`smul_mem_hodgeFil` 说明 Galois 作用保持该滤过。这就得到第二个条件。 [Galois 作用保持 τ 的相伴类](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l232-associated_smul_tau) · [A_inf 格在群作用下的稳定性](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachGamma%2FLetters.lean#l122-liftkummerchartjumplatticesmul_mem_ainflattice) · [Galois 作用保持 Hodge 滤过](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FDeRhamValues.lean#l31-liftsmul_mem_hodgefil) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FGaloisOnFrames.lean&view=source&end=35#L31)
