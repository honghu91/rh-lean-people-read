# Galois 作用下的 Kisin 格稳定性

### L14 Lift.KummerChart.JumpLattice.pow_smul_gal_sub_mem_span_of_dvd

在 $B_{\mathrm{dR}}$ 中记 $b=E^m$，假设 $bx=s$，其中 $s$ 来自双交换子。$b$ 也在双交换子中，故可写 $g(s)-s=dt$、$g(b)-b=dr$，其中 $r,t$ 都在该环中。由 `associated_smul_E`，$g(b)$ 与 $b$ 相伴，取单位 $v$ 使 $v g(b)=b$。由 $g(b)g(x)=g(s)$ 和 $bx=s$，
$$
bg(b)(g(x)-x)=b(g(s)-s)-(g(b)-b)s=d(bt-rs).
$$
乘 $v$ 得 $b^2(g(x)-x)=d\,v(bt-rs)$。该倍数来自 $B^+$，故所求元素属于由 $d$ 在 $B_{\mathrm{dR}}$ 中的像生成的 $B^+$-子模。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FGaloisOnFrames.lean&view=source&end=22#L14)

### L26 Lift.KummerChart.JumpLattice.conjForm_mem_forms

共轭泛函为 $\mu^g(x)=j(g)^{-1}\mu(gx)$，其中 $j=\operatorname{toGp}$。取 $h\in\Gamma'$，则 $ghg^{-1}\in\Gamma'$。在 $1\otimes\rho(h)t$ 上求值，可用 $\mu$ 对 $ghg^{-1}$ 的协变式，所用向量为 $\rho(g)t$。再在值域作用以 $j(g)^{-1}$，群同态律将 $j(g)^{-1}j(ghg^{-1})$ 化为 $j(h)j(g)^{-1}$。所得等式正是 $\mu^g$ 对 $h$ 的协变性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FGaloisOnFrames.lean&view=source&end=27#L26)

### L31 Lift.KummerChart.JumpLattice.smul_mem_kisinAinf

逐一验证 `kisinAinf` 的两个条件。若 $\tau^n x$ 属于 $A_{\inf}$-格，则 $g(\tau)^n g(x)$ 也属于该格，由 `smul_mem_ainfLattice` 及半线性。$g(\tau)$ 与 $\tau$ 相伴，可把这个倍数换成 $\tau^n$，故 $g(x)$ 仍在饱和中。

对任意 $n\ge1$ 和允许的 $\mu$，Frobenius 与该群作用交换，且上一条给出 $\mu^g\in L.\mathrm{forms}$。所以 $\mu(\varphi^n g(x))=j(g)\mu^g(\varphi^n x)$。原假设保证右边被作用前属于零阶 Hodge 滤过，`smul_mem_hodgeFil` 说明 Galois 作用保持该滤过。这就得到第二个条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachGamma%2FGaloisOnFrames.lean&view=source&end=35#L31)
