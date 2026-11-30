# 晶体格的周期矩阵

### L24 Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed

将 `exists_witt_coeff_of_isChartOf` 用于 $b$ 和 $1$。因 $b$ 固定，得到 $p^m b=w$，其中 $w$ 来自相应的有限域 Witt 环。由 `exists_bicommutant_mul_p_eq_one`，$B^+$ 的双交换子中有 $u$ 满足 $up=1$，而 $w$ 的像也在双交换子中。故 $u^m w$ 在该子环中，其在 $B_{\mathrm{cris}}$ 的像是 $(up)^m b=b$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FCrystallinePeriodMatrix.lean&view=source&end=29#L24)

### L34 Lift.Chart.IsChartOf.exists_isPeriodMatrix

由 $\rho$ 的晶体性，选晶体周期基并用给定的 $\mathbb Z_p$-基 $e$ 表出，得到 $M\in\mathrm{GL}_\iota(B_{\mathrm{cris}})$。基向量固定正好给 $R(g)\,g(M)=M$，其中 $R(g)$ 是 $e$ 中的表示矩阵。Frobenius 与 Galois 作用交换且固定 $R(g)$ 的系数，所以每个 $N_n=\varphi^n(M)$ 也满足此等式。

对每个 $N_n$ 在 $B_{\mathrm{dR}}$ 中的像用 `exists_hodge_frame`，取 Galois 固定的坐标变换 $Y_n$ 和 $B_{\mathrm{dR}}^+$ 上的可逆矩阵 $W_n$ 使 $N_nY_n=W_n\operatorname{diag}(t^{k_{n,i}})$。将框架模 $t$，由 `isHodgeTateFrame_of_hodgeMatrix` 和 `hasJumps_of_rows`，$W_n$ 的逆在模 $t$ 后给出 Hodge–Tate 分级的基，故出现的每个 $k_{n,i}$ 都对应非零跳跃，满足 $-a\le k_{n,i}\le b$。因此 $N_n$ 的各项都在 $\mathrm{Fil}^{-a}$。由 $N_n^{-1}W_n=Y_n\operatorname{diag}(t^{-k_{n,i}})$ 可知 $N_n^{-1}$ 的各项在 $\mathrm{Fil}^{-b}$。这里乘 $Y_n^{\pm1}$ 或 $W_n^{\pm1}$ 都只取 $B_{\mathrm{dR}}^+$ 线性组合。令 $\eta=E\tau$。$\eta$ 与 $\mu$ 相伴，由 `pow_smul_mem_range_BPlus` 将两组逐元素的 Frobenius 滤过界提升到 $B^+$，得到像为 $\eta^a M$ 的 $U$ 和像为 $\eta^b M^{-1}$ 的 $Z$。由 $B^+\hookrightarrow B_{\mathrm{cris}}$ 单射，有 $UZ=\eta^{a+b}I$。

任取两组不变列的可逆矩阵 $P,Q$。将 $R(g)g(P)=P$ 与 $R(g)g(Q)=Q$ 相除，得 $g(P^{-1}Q)=P^{-1}Q$。由 L24，转移矩阵 $M^{-1}\varphi(M)$ 和其逆可逐项提升为双交换子中的 $X,X'$，满足 $X'X=I$。取单位 $v$ 使 $\eta v=\mu$，并由 `exists_bicommutant_mul_phi_E_eq_one` 取 $\varphi(E)$ 在双交换子中的逆元 $w$。于是 $F=\varphi(E)^aX$ 在双交换子中，$F'=w^aX'$ 满足 $F'F=I$。因 $\varphi(\tau)=\mu=\eta v$，对 $U=\eta^aM$ 施加 Frobenius 得 $\varphi(U)=v^a UF$，该计算可经单射在 $B_{\mathrm{cris}}$ 中检验。

若 $g$ 固定图给定的资料，由 `IsChartOf` 假设可从 $\Gamma$ 取它的提升。由 $g(E)$ 与 $E$、$g(\tau)$ 与 $\tau$ 分别相伴，取 $A_{\inf}$ 中的单位 $r$ 使 $g(\eta)r=\eta$。于是 $r^aR(g)$ 是所需的 $A_{\inf}$ 矩阵，因为 $r^aR(g)g(U)=\eta^aM$。

最后验证延拓算子的整除稳定性。令 $Y=Y_0,W=W_0$。$Y^{-1}$ 的各行系数在 $\Gamma$ 的固定域中，可用余伴矩阵与固定性验证。对 $y$ 逐坐标应用延拓 $\hat f$，由 `dvd_extendToBPlus`，$Y^{-1}\hat f(y)$ 的第 $j$ 项是 $(Y^{-1}y)_j$ 乘某个 $t_j\in B_{\mathrm{dR}}^+$。因两个对角矩阵交换，在 $B_{\mathrm{dR}}$ 中由 $U=\eta^a W\operatorname{diag}(t^{k_{0,i}})Y^{-1}$ 得
$$
U\hat f(y)=W\operatorname{diag}(t_j)W^{-1}(Uy).
$$
右边的矩阵在 $B_{\mathrm{dR}}^+$ 上，故保持逐项被 $\xi^{a+b}$ 整除的条件。用 `xi_pow_dvd_iff` 与 $E$、$\xi$ 相伴，将此条件换回在 $B^+$ 中逐项被 $E^{a+b}$ 整除。至此周期矩阵的四个条件都成立，所需 Frobenius 因子为 $v^a$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FCrystallinePeriodMatrix.lean&view=source&end=84#L34)
