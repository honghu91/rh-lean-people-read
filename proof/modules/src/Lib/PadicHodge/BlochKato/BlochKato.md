# Bloch–Kato 晶体余循环的秩

### L24 rank_comap_eq_add

将 $e$ 的定义域限制到 $e^{-1}N$。其像为 $N\cap\operatorname{im}e$，而 $\ker e\subseteq e^{-1}N$，所以限制后的核通过包含映射与 $\ker e$ 同构。对限制映射应用 rank_range_add_rank_ker。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean&view=source&end=27#L24)

### L37 crysCocycles.finrank_eq

设 $T$ 在 $\mathbb Z_p$ 上有限自由且潜在晶体，$J$ 为跳跃多重集。取 $T$ 的一组 $\mathbb Z_p$ 基 $\epsilon$。由 exists_hodge_basis 取跳跃 $k_i$ 及 Hodge 坐标变换 $N$，它将表示坐标中的半线性作用变为逐项 Galois 作用。记 $D(y)(g)=gy-y$ 为 $B_{\mathrm{cris}}$ 上按该表示作用取的余边界。令 $u$ 为进入 $B_{\mathrm{dR}}$ 再施 $N$ 的映射，$P=N((B_{\mathrm{dR}}^+)^d)=\prod_i\operatorname{Fil}^{-k_i}B_{\mathrm{dR}}$，$w:K^d\hookrightarrow B_{\mathrm{dR}}^d$，其中 $K=\mathrm{localFieldOf}\,\Gamma$。考虑两个子模
\[
 A=\{y:D(y)\text{ 的所有值来自 }T\},\qquad
 B=\{y:\varphi(y)-y\in\ker D,\ u(y)\bmod P\in\operatorname{im}(\bar w)\}.
\]
因 $D$ 与 Frobenius 交换，$y\in A$ 时 $D(y)$ 的整数坐标被 Frobenius 固定。且 $u(D(y)(g))=g\,u(y)-u(y)$ 在 $P$ 内。对每个坐标用 BdR.exists_sub_mem_of_smul_sub_mem 得 $u(y)\in w(K^d)+P$，故 $A\subseteq B$。

对 $y\in B$，写 $u(y)=w(b)+N(x)$，$x\in(B_{\mathrm{dR}}^+)^d$。由于 $w(b)$ 不变，$D(y)$ 在 $B_{\mathrm{dR}}$ 中等于 $x$ 的表示余边界，于是逐项在 $B_{\mathrm{dR}}^+$ 内。又 $\varphi(y)-y\in\ker D$，其各项均被 Frobenius 固定，故由 exists_padic_eq_of_frobEnd_fixed 来自 $\mathbb Q_p$。它们有统一的分母界：对余边界各项应用 $\theta$，三角不等式、$\mathbb Z_p$ 表示矩阵项的范数至多一、Galois 等距性给出上界 $\sum_i\|\theta(x_i)\|+\|\theta\circ x\|$。取 $p^s$ 大于这个界，可使 $p^sD(y)$ 全部落在 $T$ 的整数坐标中。因此 $B/A$ 为挠模，故 $A,B$ 等秩。

对 $D$ 的预像 $A$ 用 rank_comap_eq_add。其像经坐标识别为 $Z_f(T)$，核为 $\ker D$，所以 $\operatorname{rk} A=\operatorname{rk} Z_f(T)+\operatorname{rk}\ker D$。对 $B$ 用 $\Phi(y)=(\varphi(y)-y,u(y)\bmod P)$ 的预像计算。基本正合列 fundamental_sequence_surjective 逐坐标给出 $\Phi$ 满射，其核由 Frobenius 不变且在 $B_{\mathrm{dR}}^+$ 内的向量组成，恰为 $\mathbb Q_p^d$。在 $P$ 的商中，$w(b)$ 只保留 $k_i<0$ 的坐标，因为 qpBar_mem_hodgeFil_iff 判定代数数在各过滤项中的成员条件。故
\[
 \operatorname{rk}B=\operatorname{rk}\ker D+[K:\mathbb Q_p]\,\#\{i:k_i<0\}+d.
\]
$\ker D$ 经 $u$ 单射到 $w(K^d)$，这是对 $g\,u(y)-u(y)=0$ 用同一个不变元引理，取零子模得到的，因此该秩有限，可以从两边消去。由 finrank_fixedFieldOf 有 $[K:\mathbb Q_p]=[\mathrm{Gp}(p):\mathrm{im}(\mathcal J)]$，负跳跃的计数与 $J$ 中相应计数相同。所得秩有限，再对 $Z_f(T)$ 在 $\Gamma\to T$ 中的单射使用其 $p$ 进分离性与 free_finite_of_rank_le，得到有限生成及所述有限秩。 [Hodge 基的选取](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean#l19-ispotcrysexists_hodge_basis) · [晶体周期环基本正合列的满射性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean#l209-bcrisfundamental_sequence_surjective) · [固定域的次数](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean#l124-finrank_fixedfieldof) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean&view=source&end=90#L37)

### L95 crysCocycles.fg

由 IsPotCrys.exists_hasJumps 选取底层 $\mathbb Z_p$ 表示的跳跃多重集。应用 crysCocycles.finrank_eq 得余循环模在 $\mathbb Z_p$ 上有限生成。用 Module.Finite.of_restrictScalars_finite，同一组生成元也在 $R$ 上生成。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean&view=source&end=96#L95)

### L101 IsPotCrys.exists_coboundary_eq_smul

底层 $\mathbb Z_p$ 表示的跳跃全部为正，所以 crysCocycles.finrank_eq 给出 $Z_f(T)$ 的秩等于 $T$ 的秩。余边界映射 $d:T\to Z_f(T)$ 单射。否则非零不变向量 $x$ 给出平凡表示的等变嵌入 $a\mapsto ax$，由 T 无挠保证单射。平凡表示有跳跃 $0$，由 exists_jump_of_jointly_injective 推给 $T$，与假设矛盾。于是 $d(T)$ 与 $Z_f(T)$ 等秩，其商秩为零。用 finrank_eq_zero_iff 得 $[c]$ 被某个 $0\ne t\in\mathbb Z_p$ 杀掉，故 $tc=d(x)$ 对某个 $x\in T$ 成立。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean&view=source&end=111#L101)

### L117 crysCocycles.apply_eq_zero_of_cyclotomicGp

若 $a>0$，圆分幂表示潜在晶体且所有跳跃为 $a$，由 exists_coboundary_eq_smul 得 $tc(g)=\rho(g)x-x$，其中 $t\ne0$。取 $g=s$，由 $\rho(s)=1$ 和 $T$ 无挠得 $c(s)=0$。

若 $a=0$，群作用平凡。取任意 $\mathbb Z_p$ 线性泛函 $\ell:T\to\mathbb Z_p$。标量余循环仍晶体，存在 $y\in B_{\mathrm{cris}}$ 使 $\ell(c(g))=g(y)-y$。故 $\varphi(y)-y$ 不变。由 exists_witt_ratio，乘某个 $p^n$ 后它由 Witt 向量 $w$ 表示，由 Ainf.exists_frobEnd_sub_xi_pow_mul_eq 解出 $x\in A_{\inf}$ 使 $\varphi(x)-x=w$。另一方面 $g(y)-y$ 在 $B_{\mathrm{dR}}^+$ 内。BdR.exists_sub_mem_of_smul_sub_mem 给出 $y$ 在 $B_{\mathrm{dR}}$ 中为代数数与 $B_{\mathrm{dR}}^+$ 元素之和，所以 $y$ 本身在 $B_{\mathrm{dR}}^+$ 内。于是 $p^ny-x$ 由 exists_padic_eq_of_frobEnd_fixed 来自 $\mathbb Q_p$。对它作用 $s$ 并作差，得 $s(x)-x=p^n\ell(c(s))$，借周期环间的单射可在 $A_{\inf}$ 中取此等式。由于 $s$ 的像在惯性群，toWittResidue_smul_of_isFrob 使该差的剩余 Witt 向量为零。$\mathbb Z_p$ 在该 Witt 环中单射，故 $\ell(c(s))=0$。所有 $\ell$ 分离有限自由模 $T$ 的点，因此 $c(s)=0$。 [Witt 向量表示](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FKummerChart.lean#l87-bcrisexists_witt_ratio) · [求解 Witt 向量上的 Frobenius 差分方程](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l209-ainfexists_frobend_sub_xi_pow_mul_eq) · [Frobenius 不变的晶体周期](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FFundamentalKernel.lean#l29-bcrisexists_padic_eq_of_frobend_fixed) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean&view=source&end=136#L117)
