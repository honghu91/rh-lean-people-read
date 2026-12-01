# 分裂处的 Frobenius 与 Hecke 邻点

### L23 UniversalFamily.congruence_step

设 $V\xrightarrow{\pi}k$ 满射，$k$ 为代数闭域，且 $s$ 约化在安全的好分裂处 $w$ 上。记 $k_w$ 为剩余域，$q=|k_w|$，$n=D.\mathrm{rank}$，$M=m(\bot)$，$\mu=l^M$，其中 $l^{m(B)}=q^{n-\dim B}$。取 $s$ 及 Hecke 邻点 $\alpha(B)$ 背后的对象 $y,y'_B$ 和满水平结构。由标量标架给出的同源构造，得到 $\mathcal O_E$ 线性同源 $\psi_B:y\to y'_B$，线丛类乘子为 $q^{\dim B}$，它对水平扭点和额外标记截面的作用由 Hecke 矩阵确定。 [标量标架给出同源](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean#l217-thetaobjecttorusmodelexists_isogeny)

好处条件给出整数 $b$，使 $\delta=D.\beta-b$ 属于 $w$ 并与 $\bar\delta$ 互素。用 $\sigma$ 将 $k_w^n$ 识别为满水平结构中被 $w$ 消去的扭点标签。取 $t\ne0$，其 $\sigma(t)$ 对应的截面约化为零，置 $W=k_wt$。$\delta\bar\delta$ 是 $\beta-b$ 的二次域范数在 $\mathcal O_E$ 中的像。它在 $k$ 中消失，因而该整数范数被 $l$ 整除。于是 $\delta^M\bar\delta^M$ 消去每个被 $\mu$ 消去的点或扭点标签。 [剩余空间与该处扭点标签](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean#l56-exists_residue_torsion_emb) · [存在约化为零的非零扭点标签](/proof/notes?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean#l207-exists_param_pow_card_eq_zero)

把 $y'_B$ 沿 $\operatorname{Spec}(\mathrm{Frob}_l^{m(B)}\circ\pi)$ 拉回为 $x_B$。绝对 Frobenius 的自然性给出从该扭曲基变换到普通约化的测试对象的映射，因此 $\psi_B$ 诱导 $g_B:x_0\to x_B$，且基变换的点对应把 $g_B$ 的作用识别为先作相应 Frobenius 再作 $\psi_B$。Frobenius 将线丛类的拉回乘以 $l^{m(B)}$，故
\[
 g_B^*[L_B]=l^{m(B)}q^{\dim B}[L_0]=\mu[L_0].
\]
由此线丛类等式及投影嵌入，得到局部拟有限性。$\psi_B$ 的满射性给出原像，经 $x_0$ 的拉回平方提升。由于 $\mathrm{Frob}_l^{m(B)}\circ\pi$ 满射，谱映射及其基变换为闭浸入，在点上单射，故提升得到 $x_B$ 中给定点的原像。于是 $g_B$ 为有限平坦满射。 [局部拟有限满射给出同源](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean#l49-finite_flat_of_quasifinite)

满水平结构的单射性说明 $\psi_B$ 消去扭点截面当且仅当逆 Hecke 矩阵消去扭点标签。此矩阵在 $w$ 处的约化核为 $B$，故 $\psi_B$ 消去 $\sigma(v)$ 的截面恰当 $v\in B$。标量标架的 Gram 恒等式表明核内扭点标签被 $q^{\dim B}$ 消去，因而也被 $\mu$ 消去。对局部 Noetherian 测试 $k$ 代数上的点 $u\in\ker g_B$，用扭点判据将消去关系传到 $\psi_B$ 的核，得到 $\mu u$ 在相应 Frobenius 后为零。再由 $g_B^*[L_B]=\mu[L_0]$，$\mu u$ 与任意测试点的线丛配对为 $1$。刚性因此给出 $\mu u=0$。 [局部双陪集代表的约化核](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l136-basiccosetrep_spec) · [从扭点截面控制同源核](/proof/notes?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean#l92-ker_factors_of_torsionpoint)

记 $\Phi_B:B\to x_0(k)$ 为 $\sigma$ 截面的约化。若 $o$ 在像中，$\Phi_B^{-1}(o)$ 是核的陪集，其基数为 $|B|/|\operatorname{im}\Phi_B|$，故用 $l^{m(B)}$ 加权后的基数为 $\mu/|\operatorname{im}\Phi_B|$。若 $o$ 在像外，加权基数为零。$\Phi$ 杀掉 $W$，因为 $\Phi(t)=0$ 且 $\mathcal O_E\to k_w$ 满射、约化与标量作用相容。因此 $A'+W=A+W$ 时两像及所有加权基数相等。

令 $\lambda=\bar\delta^M$。对有限局部测试代数上的 $u\in\ker g_A$，把 $\lambda u$ 通过普通约化的点对应送到 $y$。由 $\mu u=0$ 和范数关系，所得点被 $\delta^M$ 消去。选测试代数到 $k$ 的剩余映射，参数引理对此点给出同一个参数 $\tau$，分别用于 $\sigma(A)$、$\sigma(A')$。若扭点截面被 $\psi_A$ 消去，其标签的 $\lambda$ 倍也在核中且被 $\delta^M$ 消去。由 Hecke 扭点判据它属于 $w$ 扭点，由约化核识别知它来自 $\sigma(A)$。另一方面 $\psi_{A'}$ 消去所有 $\sigma(A')$ 的截面。参数引理的第一方向由 $g_Au=0$ 给出 $\tau$ 的对应 Frobenius 加权幂为零。两边加权指数相等，第二方向便给出 $\lambda u$ 在 $A'$ 的 Frobenius 扭曲后也被 $\psi_{A'}$ 消去。因此 $\lambda g_{A'}$ 消去 $\ker g_A$，从而有分解 $g_A\gg\nu=\lambda g_{A'}$。交换 $A,A'$ 得 $g_{A'}\gg\nu'=\lambda g_A$。 [核计算的局部参数](/proof/notes?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean#l147-exists_ker_parameter) · [Hecke 矩阵的扭点判据](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FUniversalPoints.lean#l97-heckeisogeny_torsionclass) · [通过同源分解](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean#l30-exists_factor_through_isogeny)

对 $u\in\ker g_{A'}$，第二个分解给出 $\lambda g_A(u)=0$。由 $\mu u=0$，$\delta^M g_A(u)$ 也被 $\mu$ 消去。把配对中的 $\delta^M$ 移到另一输入，变为伴随标量 $\lambda$。用 $g_A\gg\nu=\lambda g_{A'}$ 和两个同源相同的乘子，先在 $g_A$ 的像上比较配对，再由忠实平坦覆盖下降到任意测试点。另一侧有 $g_{A'}(u)=0$，所以配对为 $1$。由 $x_A$ 的刚性，$\delta^M g_A(u)=0$。$\delta^M$ 和 $\lambda$ 的 Bézout 等式给出 $g_A(u)=0$，再通过同源分解得到 $j$，使 $g_{A'}\gg j=g_A$。 [沿忠实平坦覆盖下降配对等式](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FUniformisationExists.lean#l97-pairing_eq_of_fpqc_cover)

两个目标的结构环映射 $\mathcal O_E\to k$ 相同，因为扭曲指数 $l^{m(B)}$ 是 $q$ 的幂，在 $k_w$ 上作用为恒等。由 $g_{A'}$ 的满射性消去它，验证 $j$ 的线性。由 $g_{A'}\gg j=g_A$ 及乘子相同，沿 $g_{A'}$ 下降配对等式，知 $j$ 保持配对。Hecke 扭点判据说明两边水平扭点标签相同，故 $j$ 保持水平截面。刚性由此给出 $x_{A'}$ 和 $x_A$ 在族基上的点相同，且到族的映射与这个同态交换。额外标记截面由 $\psi_B$ 的相容性及 $g_{A'}\gg j=g_A$ 对应。在纤维幂中逐坐标比较，可知两个扭曲点相等。所给映射因而通过 $A\mapsto A+W$ 分解。 [保结构映射给出刚性等同](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLiftedIsogenies.lean#l137-thetaobjectisrigideq_of_hom) · [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FCongruenceStep.lean&view=source&end=122#L23)
