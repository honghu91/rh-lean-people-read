# Fontaine 基本正合列的核

### L14 pow_smul_mem_range_BPlus

写 $\nu=\mu s$。由于 $B_{\mathrm{cris}}=B^+[1/\mu]$，有某个 $m$ 使 $\mu^m\nu^a y$ 是 $B^+$ 中元素的像。下面逐次降低 $m$。若 $m+1>0$ 且 $c\in B^+$ 是 $\mu^{m+1}\nu^a y$ 的见证，则每个 $\varphi^j(\mu)$ 在 $B_{\mathrm{dR}}$ 中属于 $\mathrm{Fil}^1$，$\varphi^j(s)$ 属于 $\mathrm{Fil}^0$，而假设给出 $\varphi^j(y)\in\mathrm{Fil}^{-a}$。所以 $\varphi^j(c)$ 的像属于 $\mathrm{Fil}^{m+1}\subseteq\mathrm{Fil}^1$，因而 $\theta_{B^+}(\varphi^j(c))=0$。由 `mu_dvd_of_theta_frobEnd` 和 `BPlus.dvd_of_thetaBPlus_frobEnd_eq_zero`，$c$ 在 $B^+$ 中被 $\mu$ 整除。取商并在 $B_{\mathrm{cris}}$ 中消去可逆的 $\mu$，便得到小一阶的见证。归纳至 $m=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FFundamentalKernel.lean&view=source&end=23#L14)

### L29 Bcris.exists_padic_eq_of_frobEnd_fixed

Frobenius 固定性使每个 $\varphi^j(y)$ 的像都等于给定的 $x\in B_{\mathrm{dR}}^+$。用 L14 取极点阶数 $a=0$，得到 $y$ 来自 $c\in B^+$，且 $c$ 也被 Frobenius 固定，因为包含单射。取 $m$ 使 $p^mc$ 属于 $A_{\max}$ 的像。对单点集 $\{p^mc\}$ 应用 `exists_Ainf_eq_of_contraction`，取 $n=0,u=1$，闭合条件正是 Frobenius 固定性。因此有 $a\in A_{\inf}$ 的像等于 $p^{m+1}c$。它本身也被 Witt Frobenius 固定，由 $A_{\inf}$ 的包含单射性得到。用 `exists_algebraMap_eq_of_frobenius_eq`，$a$ 是某个 $b\in\mathbb Z_p$ 的像。故 $y$ 来自 $b/p^{m+1}\in\mathbb Q_p$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FFundamentalKernel.lean&view=source&end=38#L29)
