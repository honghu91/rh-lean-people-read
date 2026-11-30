# 晶体容许性、Tate 扭转与 Hodge–Tate 基

### L16 Lift.instLinearOrderIdealOb

$\mathcal O_{\mathrm{Flat}}$ 是赋值环，其理想按包含构成全序。这里复用该环上已有的理想全序实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L16)

### L20 Lift.baseChangePairing

先把 $b(t,-)$ 沿 $A/\mathbb Z_p$ 延拓为第二个变量上的 $A$ 线性映射，再把 $t$ 上的线性映射沿同一标量扩张，得到两个变量都 $A$ 线性的配对。纯张量的配对为 $(a\otimes t,a'\otimes t')\mapsto aa'\otimes b(t,t')$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L20)

### L22 Lift.baseChangePairing_map

对两个张量变量分别作张量积归纳。零元和加法步骤由线性性。对 $x=a\otimes t$、$y=b_0\otimes t'$，左边为 $\psi(a)\psi(b_0)\otimes b(f(t),f'(t'))$，右边为 $\psi(ab_0)\otimes f''(b(t,t'))$。由 $\psi$ 的乘法性及配对相容条件相等。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=25#L22)

### L39 overZp

将 $T$ 的 $R$ 标量限制至 $\mathbb Z_p$。每个 $\rho(g)$ 仍是 $\mathbb Z_p$ 线性，且群乘法与单位的表示律沿标量限制保留，由 actionRep 装成表示。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L39)

### L41 类型类实例 L41

用 AlgebraTensorModule.cancelBaseChange 将 $B_{\mathrm{cris}}\otimes_{\mathbb Z_p}T$ 与 $B_{\mathrm{cris}}\otimes_{\mathbb Q_p}(\mathbb Q_p\otimes_{\mathbb Z_p}T)$ 识别。括号内是域上的向量空间，自由性经扩标并沿该同构传回。$B_{\mathrm{cris}}$ 是整环，自由模给出所需无挠性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=42#L41)

### L46 periodTensorMap

取 $B\to B'$ 的结构线性映射与 $f$ 的张量积，得到由 $B\otimes_{\mathbb Z_p}T$ 到 $B'\otimes_{\mathbb Z_p}T'$ 的 $B$ 线性映射，纯张量送为 $b\otimes x\mapsto b\otimes f(x)$，右边的 $b$ 取其在 $B'$ 的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L46)

### L48 baseChange_eq_periodTensorMap

当 $B'=B$ 时，periodTensorMap 用在第一因子的结构线性映射是恒等，张量积映射就是 $f$ 的基变换，定义相同。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L48)

### L54 tensorAction_smul

对 $x$ 作张量归纳。纯张量 $a\otimes t$ 的左边是 $(m\cdot(ba))\otimes g(t)$。$m$ 对环的作用保持乘法，这等于 $(m\cdot b)$ 倍的 $(m\cdot a)\otimes g(t)$。零元和加法由线性性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=55#L54)

### L58 tensorAction_periodTensorMap

两个复合都可用张量归纳比较。零元与加法由可加性。对 $a\otimes t$，第一因子相同是 $B\to B'$ 与 $m$ 的作用相容，第二因子相同是 $f(g(t))=g'(f(t))$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=60#L58)

### L62 tensorAction_tensorAction

在纯张量上，先作用 $(n,k)$ 再作用 $(m,g)$，第一因子为 $(mn)\cdot b$，第二因子为 $(gk)(x)$。由可加性及张量归纳，等式对所有张量成立。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=63#L62)

### L67 isAdmissible_of_one_tmul_mem_span

由 baseChange_eq_span，$B_{\mathrm{cris}}\otimes_{\mathbb Z_p}T$ 由 $1\otimes x$（$x\in T$）在 $B_{\mathrm{cris}}$ 上生成。假设这些生成元全在固定周期张成的子模中，故该子模为全空间，正是 IsAdmissible。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=69#L67)

### L72 fixedPeriods.map

把 $x$ 的固定条件与 $f$ 对表示的相容条件 $h_f$ 在滤子 $F$ 上相交。对交中的 $g$，tensorAction_periodTensorMap 说明先作周期张量映射再作用等于先作用再映射。因 $g$ 固定 $x$，它固定 $x$ 的像，故该像属于目标表示的 fixedPeriods。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=75#L72)

### L78 exists_tate_twist_unit

由 exists_tPeriod 取 $\tau\in A_{\max}$，它与 $\mu p$ 相伴，且 $\varphi(\tau)=p\tau$、$j(g)(\tau)=\chi(g)\tau$。$p,\mu$ 在 $B_{\mathrm{cris}}$ 中为单位，故 $\tau$ 的像可视为单位 $u$。取 $P$ 为 $p$ 对应的单位、$t=u^{-c}$。Frobenius 与 Galois 作用以及乘 $p$ 交换，故对所有 $n$，$(\varphi^n,j(g))(u)=p^n\chi(g)u$。取整数幂后，$t$ 的变换因子为 $p^{-nc}\chi(g)^{-c}$。

在纯张量上，$\sigma(g)=\chi(g)^c\rho(g)$ 多出的标量可从第二因子移到第一因子，正好消去 $\chi(g)^{-c}$，留下 $tP^{-nc}$ 乘 $\rho$ 的张量作用。由张量归纳处理零元和加法，得到对任意 $y$ 的等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=86#L78)

### L91 IsAdmissible.tate_twist

在 exists_tate_twist_unit 中取 $n=0$。若 $y$ 是 $\rho$ 关于 $F$ 的固定周期，则单位 $t$ 乘 $y$ 是 $\sigma$ 关于同一滤子的固定周期。由于 $t$ 可逆，$y$ 也属于这些新固定周期的张成子模。原张成子模为全空间，故新的也是。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=93#L91)

### L97 IsAdmissible.mono

$F'\le F$ 时，关于 $F$ 最终成立的固定等式在 $F'$ 下仍最终成立。因此原固定周期集包含在新的集合中，其 $B_{\mathrm{cris}}$ 张成已为全空间。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=98#L97)

### L100 IsAdmissible.baseChange_mem_span_fixedPeriods

因可容许性，$x$ 属于 $\rho$ 的固定周期张成。fixedPeriods.map 把每个生成元送入 $\rho'$ 的固定周期，且 periodTensorMap 是 $B_{\mathrm{cris}}$ 线性的，所以 mapsTo_span 把 $x$ 送入目标张成。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=102#L100)

### L104 IsCrystalline.isPotCrys

IsCrystalline 是沿最大滤子 $\top$ 的可容许性。nearOne 不超过 $\top$，应用 IsAdmissible.mono 得沿 nearOne 的可容许性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source#L104)

### L106 isAdmissible_of_cyclotomicGp_zpow

平凡表示下每个 $1\otimes x$ 都固定，因为群在周期环上固定 $1$。由 isAdmissible_of_one_tmul_mem_span 得平凡表示沿 $F$ 可容许。再用 IsAdmissible.tate_twist 及所给的 $\chi^c$ 作用式得到 $\rho$ 可容许。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=108#L106)

### L112 isAdmissible_comp_iff

在 $\Gamma'$ 上作用由 $j\circ\phi$ 和 $\rho\circ\phi$ 给出。对固定周期，沿 $F$ 的最终等式按映像滤子的定义正是沿 $\phi_* F$ 的最终等式。两侧的生成集合和从它构造的张成相同。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=113#L112)

### L115 map_nearOne

记 $j=\mathcal J.\mathrm{toGp}$、$j'=j\circ\phi$，$\mathcal N$ 为 $G_p$ 中 $1$ 的邻域滤子。$j'$ 的像是含 $1$ 的开子群，由 map_comap_of_mem 有 $j'_*j'^*\mathcal N=\mathcal N$。因此 $\phi_*j'^*\mathcal N$ 经 $j$ 推送为 $\mathcal N$。因 $j$ 单射，用 comap_map 拉回，得到 $\phi_*j'^*\mathcal N=j^*\mathcal N$，即所求等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=116#L115)

### L120 IsPotCrys.comp

nearOne 分别是沿 $j$ 及 $j\circ\phi$ 拉回的同一邻域滤子。由 map_comap_le，$\phi$ 将后一滤子推至不超过前一滤子的滤子。用 IsAdmissible.mono 得沿此映像滤子的可容许性，再由 isAdmissible_comp_iff 改写为复合表示的可容许性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=121#L120)

### L129 inv_mul_apply_of_isHodgeTateFrame

把框架式写作 $N\,g(P)\,D=P$，其中 $D_{ii}=\chi(g)^{k_i}$。在左边乘 $P^{-1}$，右边依次乘 $D^{-1}$ 与 $g(P)^{-1}=g(P^{-1})$，得到 $P^{-1}N=D^{-1}g(P^{-1})$。取 $(i,\ell)$ 项即结论。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=131#L129)

### L136 hasJumps_of_rows

在基 $e$ 上求值将 $\gamma$ 半线性形式空间与 $\mathbb C_p^\iota$ 线性同构。以可逆矩阵 $Q$ 的行替换标准坐标行向量，用 Basis.ofEquivFun 拉回，得到基 $b$ 且 $b_i(e_\ell)=Q_{i\ell}$。所给矩阵等式在第 $\ell$ 列上正是 $b_i(\rho(g)e_\ell)=\chi(g)^{-k_i}j(g)(b_i(e_\ell))$。由 mem_hodgeTateMaps_of_span，将基上的最终关系推广到整个模，得 $b_i\in\mathrm{hodgeTateMaps}(\rho,\gamma,k_i)$。最后用 hasJumps_of_basis，跳跃为这些 $k_i$ 按指标计重的多重集。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=143#L136)

### L148 IsPotCrys.top_le_span_fixed

定义 $B_{\mathrm{cris}}$ 线性坐标映射，先把 $T$ 写成基 $e$ 下的坐标，再逐项经 $\delta$ 和 $\overline{\mathbb Q}_p\to B_{\mathrm{dR}}$，由扩标得到映到 $B_{\mathrm{dR}}^\iota$ 的映射。对纯张量 $b\otimes x$，有限多个 $\delta(e^\ast(x)_i)$ 在 nearOne 上最终被 $j(g)$ 固定（eventually_nearOne_apply_eq）。在该条件下，坐标中的 $\rho(g)$ 作用是矩阵 $\delta(\rho(g))$ 乘向量，第一因子则受 $j(g)$ 作用。张量归纳将这一相容关系推广到每个张量。

固定周期因而被送入题给的最终固定向量集合。由可容许性，每个 $1\otimes e_\ell$ 属于固定周期的 $B_{\mathrm{cris}}$ 张成。其像为标准第 $\ell$ 个坐标向量，所以目标固定向量的 $B_{\mathrm{dR}}$ 张成包含全部标准基向量。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=158#L148)

### L163 IsPotCrys.exists_isHodgeTateFrame

由 exists_algHom_lift，将 $\gamma$ 提升为 $\delta\colon R\to\overline{\mathbb Q}_p$，其到 $\mathbb C_p$ 的复合为 $\gamma$。用 IsPotCrys.top_le_span_fixed 和 exists_GL_col_mem_of_span，从张成 $B_{\mathrm{dR}}^\iota$ 的最终固定向量中选一组列组成可逆矩阵 $U$。指标集有限，把各列的最终固定等式合成 $U$ 的矩阵等式。exists_hodge_frame 给出 $U$ 经列变换后可写成 $W\operatorname{diag}(t^{k_i})$，其中 $W$ 在 $B_{\mathrm{dR}}^+$ 上可逆，且分解后的矩阵仍满足同一最终不变式。

取 $P=\theta_{\mathrm{dR}}(W)$，它仍可逆。isHodgeTateFrame_of_hodgeMatrix 将分解后矩阵的不变式化为 $P$ 的框架关系，逐系数使用 $\delta$ 提升 $\gamma$ 的等式。对框架应用 inv_mul_apply_of_isHodgeTateFrame 得到 $P^{-1}$ 的行关系，最后用 hasJumps_of_rows 同时取得跳跃多重集和所求半线性形式基。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=170#L163)

### L178 IsPotCrys.exists_hasJumps

由 $\gamma$ 映入非平凡域，$R$ 非平凡。对有限自由模取 finBasis，指标为 $\operatorname{Fin}(\operatorname{finrank}_R T)$。应用 IsPotCrys.exists_isHodgeTateFrame，取其给出的跳跃多重集。它给每个指标一个值并保留重复，故势等于 $\operatorname{finrank}_R T$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean&view=source&end=180#L178)
