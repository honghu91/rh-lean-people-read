# 分裂处的 Frobenius 与 Hecke 邻点

### L23 UniversalFamily.congruence_step

记 $k_w$ 为剩余域，$q=|k_w|$，$n=D.\mathrm{rank}$，$M=m(\bot)$，$\mu=l^M$。取 $s$ 和各 $\alpha(B)$ 背后的对象 $y,y'_B$ 及其满水平结构。由 exists_isogeny 及 Hecke 矩阵的标量标架，得到线性同源 $\psi_B:y\to y'_B$，线丛类乘子为 $q^{\dim B}$，在扭点和额外标记截面上的作用由该 Hecke 矩阵给出。

好处条件给出整数 $b$，使 $\delta=D.\beta-b$ 属于 $w$ 且与 $\bar\delta$ 互素。用 exists_residue_torsion_emb 将 $k_w^n$ 通过 $\sigma$ 识别为满水平结构的 $w$-扭点标签。由 exists_param_pow_card_eq_zero，取 $t\ne0$，其 $\sigma(t)$ 对应的截面约化为零。设 $W=k_wt$。同一标量关系还给出如下消去工具。$\delta\bar\delta$ 是 $\beta-b$ 的二次域范数的像。该范数在约化中为零，故被 $l$ 整除，于是任一被 $\mu$ 杀掉的点或扭点标签也被 $\delta^M\bar\delta^M$ 杀掉。

把 $y'_B$ 沿 $\operatorname{Spec}(\mathrm{Frob}_l^{m(B)}\circ\pi)$ 拉回为 $x_B$。绝对 Frobenius 的自然性给出从该扭曲基变换到普通约化的测试对象的映射，因此 $\psi_B$ 诱导 $g_B:x_0\to x_B$，且基变换的点对应把 $g_B$ 的作用识别为先作相应 Frobenius 再作 $\psi_B$。Frobenius 将线丛类的拉回乘以 $l^{m(B)}$，故
\[
 g_B^*[L_B]=l^{m(B)}q^{\dim B}[L_0]=\mu[L_0].
\]
投影嵌入的拉回由此给出拟有限性。$\psi_B$ 的满射性给出普通约化中的原像，经拉回平方提升后，即在 $x_B$ 上给出所求原像，因为 $\mathrm{Frob}_l^{m(B)}\circ\pi$ 满射，其谱映射及基变换是闭浸入，在点上单射。由 finite_flat_of_quasiFinite，$g_B$ 为有限平坦满射。

满水平结构的单射性把 $\psi_B$ 杀掉扭点截面的条件换成逆 Hecke 矩阵杀掉扭点标签的条件。在 $w$ 处此矩阵的核由 basicCosetRep_spec 识别为 $B$，所以 $\psi_B$ 杀掉 $\sigma(v)$ 的截面恰当 $v\in B$。标量标架的 Gram 恒等式表明其核内所有扭点标签均被 $q^{\dim B}$ 杀掉，因此也被 $\mu$ 杀掉。对任意局部 Noetherian 测试 $k$-代数上的点 $u\in\ker g_B$，在扭曲后用 ker_factors_of_torsionPoint 将上述扭点消去传到 $\psi_B$ 的核，得到 $\mu u$ 在所需 Frobenius 后为零。同时由 $g_B^*[L_B]=\mu[L_0]$，$\mu u$ 与任意测试点的线丛配对为 $1$。$x_0$ 的刚性判据 eq_zero_of_pairing_eq_zero 因而给出 $\mu u=0$。

记 $\Phi_B:B\to x_0(k)$ 为 $\sigma$ 截面的约化。若 $o$ 在像中，$\Phi_B^{-1}(o)$ 是核的陪集，其基数为 $|B|/|\operatorname{im}\Phi_B|$，故用 $l^{m(B)}$ 加权后的基数为 $\mu/|\operatorname{im}\Phi_B|$。若 $o$ 在像外，加权基数为零。$\Phi$ 杀掉 $W$，因为 $\Phi(t)=0$ 且 $\mathcal O_E\to k_w$ 满射、约化与标量作用相容。因此 $A'+W=A+W$ 时两像及所有加权基数相等。

令 $\lambda=\bar\delta^M$。对 $u\in\ker g_A$，取普通约化点对应下的 $\lambda u$。由 $\mu u=0$ 和范数关系，此点被 $\delta^M$ 杀掉。对测试代数取一个到 $k$ 的剩余映射，应用 exists_ker_parameter，给 $\sigma(A)$、$\sigma(A')$ 两组截面取得同一个局部参数 $\tau$。若某扭点标签的截面被 $\psi_A$ 杀掉，则其 $\lambda$ 倍被 $\delta^M$ 杀掉，且仍在核中。由 heckeIsogeny_torsionClass，它属于 $w$-扭点，再由上述核识别知它来自 $\sigma(A)$。另一方面 $\psi_{A'}$ 杀掉全部 $\sigma(A')$ 截面。参数引理的第一方向由 $g_Au=0$ 得到 $\tau$ 的相应加权幂为零。加权指数相等，第二方向便使 $\lambda u$ 在 $A'$ 的 Frobenius 扭曲后也被 $\psi_{A'}$ 杀掉，故 $u$ 被 $\lambda g_{A'}$ 杀掉。由 exists_factor_through_isogeny 得 $g_A\gg\nu=\lambda g_{A'}$。交换 $A,A'$ 同得 $g_{A'}\gg\nu'=\lambda g_A$。

对 $u\in\ker g_{A'}$，第二个分解已给出 $\lambda g_A(u)=0$。由 $\mu u=0$，$\delta^M g_A(u)$ 也被 $\mu$ 杀掉。为了验证其配对为 $1$，将 $\delta^M$ 移到另一输入上，变为伴随标量 $\lambda$，再用 $g_A\gg\nu=\lambda g_{A'}$。两个 $g$ 有相同乘子，pairing_eq_of_fpqc_cover 将配对等式从 $g_A$ 的像下降到任意测试点，右侧因 $g_{A'}(u)=0$ 等于 $1$。由 $x_A$ 的刚性，$\delta^M g_A(u)=0$。$\delta^M$ 和 $\lambda$ 的 Bézout 等式于是给出 $g_A(u)=0$，再用 exists_factor_through_isogeny 得到 $j$ 使 $g_{A'}\gg j=g_A$。

最后，两个目标的结构环映射 $\mathcal O_E\to k$ 相同，因为扭曲指数 $l^{m(B)}$ 是 $q$ 的幂，故在 $k_w$ 上作用为恒等。借 $g_{A'}$ 的满射可消去它，检查 $j$ 的线性。配对再次从 $g_{A'}$ 的像下降，其中乘子相同且 $g_{A'}\gg j=g_A$。安全性给出的 heckeIsogeny_torsionClass 保证水平扭点标签在两边一致，故 $j$ 保持水平截面。由刚性 eq_of_hom，识别 $x_{A'}$ 和 $x_A$ 及它们到族的映射。所有额外标记截面也由 $\psi_B$ 的标记相容性与 $g_{A'}\gg j=g_A$ 对应。以 fibrePower_ext_iff 比较这些坐标即得两个扭曲后的点相等，从而所给映射经过 $A\mapsto A+W$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FCongruenceStep.lean&view=source&end=122#L23)
