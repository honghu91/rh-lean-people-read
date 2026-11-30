# 晶体位点的三种缺陷估计

### L17 crystalline_defect_le

设 $L$ 为晶体格，测试格的允许跳跃为 $U$，$L$ 的允许跳跃为 $U'$。两侧有共同低窗 $[-\eta,\eta]$，以及符号相反、宽度 $W$、起点按厚薄取 $b+\delta$ 或 $G+\delta$ 的远窗。记 $r_L=\operatorname{rank}_O L$，设 $j$ 是开嵌入。Kummer 图卡的分歧指数和剩余度为 $e,f$，满足 $I=[G_\ell:j(\Gamma)]=ef$ 与 $e\le h$。尺度条件是 $Q>0$、$99(Q^2+(W+1)Q+Q+W+m)\le h$、$99h^3\le G$、$99G(h^3+1)\le b$、$2\log(4b)<m$、$\delta<\eta$、$99((\eta+W)Q+\eta+h)\le h^3$。假设 $U,U'$ 的负跳跃均满足 $2u\le-h$ 且 $L$ 每个嵌入的低窗重数至多 $\mu$，或者 $U'$ 在每个嵌入都包含于 $[-\eta,0]$。对于厚位置，以及 $ell>Q$ 时的所有位置，厚薄和符号都可从图卡字母读出。图卡无分歧且 $\ell\ge7$，或 $\ell\le Q$ 且字母上的符号恒定。小素数下还要求后面用到的三连厚字母排除条件。要界的是晶体余循环除以与全部晶体测试格的杯积为余边界的部分后的归一化长度。 [杯积正交子模](/proof/notes?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean#l72-liftcuporthogonal) · [Lean 源码 · 假设和结论](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=30#L11)

令

$$
v=\lambda_{\mathrm{loss}}(h,b,\ell)
=v_\ell\!\left((2b)!\left(\prod_{\max(b-30h^3,0)<j\le b+30h^3} j\right)^{h^3}\right),
\qquad K=\left\lfloor\frac{2v}{Q}\right\rfloor .
$$

阶乘部分保证 $2b<\ell(v+1)$，因为 $v_\ell((2b)!)\ge\lfloor2b/\ell\rfloor$。又由 $2\log(4b)<m$ 和 $\ell\ge2$，对 $H\le4b$ 有 $\lfloor\log_\ell H\rfloor+1\le m$。两条界分别用来比较窗口大小和吸收步进指数。将系数嵌入的跳跃按 Teichmüller 字母汇总，获得局部判据所需的两侧窗口。若从局部判据得到对所有配对统一的指数 $10^4 K x$，其中 $x\le m$，则 $\ell^{10^4 K x}$ 消去整个缺陷模。归一化长度引理给上界 $I\cdot2r_L\cdot10^4 K x$，受目标 $Iy$ 控制。 [Lean 源码 · 阶乘与统一指数预算](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=47#L31) · [归一化缺陷长度引理](/proof/notes?file=src%2FNew%2FSelmer%2FCrystallineRank.lean#l47-normlength_defect_le)

**情形一，$\ell\le Q$。** 将低窗放宽到 $[-2G,2G]$，小远窗也包含在这个区间中。一般切点估计所用的总窗口宽度取 $9G$，令 $J=\lfloor\log_\ell(h^3)\rfloor$。假设排除了三个大跳跃字母依次相距至多 $J$ 步，并保证图卡无分歧且 $\ell\ge7$，或符号恒定。由 $2v<Q(K+1)$、$2b<\ell(v+1)$ 和 $h$ 的下界，得到 $2(b+\delta)<h^2K$。因此 $e\cdot2(b+\delta)\le\ell^{J+1}K$。再用 $b\ge99G(h^3+1)$ 控制宽度条件。应用稀疏大跳跃定理，得到指数 $10^4K(J+1)$，而 $J+1\le m$。 [Lean 源码 · 小素数](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=59#L48) · [稀疏大跳跃的指数](/proof/notes?file=src%2FNew%2FLift%2FSparseThickLetters.lean#l253-liftkummerchartpairingsidesidepairingscaledcupbounds_sparse_thick)

**情形二，$\ell>Q$ 且 $h^3\le v$。** 此时图卡无分歧且 $\ell\ge7$。用 $2b<\ell(v+1)$ 及 $2v<Q(K+1)$，结合尺度条件，得到 $b+\delta<K\ell^2$、$2(G+\delta)<K\ell$ 及所需的窗口宽度界。于是可对这两种远窗应用无分歧的两尺度定理，指数为 $10^4K(\lfloor\log_\ell(2(b+\delta))\rfloor+1)\le 10^4 K m$。 [Lean 源码 · 大赋值](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=64#L60) · [两尺度定理](/proof/notes?file=src%2FNew%2FLift%2FSparseThickLetters.lean#l273-liftkummerchartpairingsidesidepairingscaledcupbounds_two_sizes)

**情形三，$\ell>Q$ 且 $v<h^3$。** 取 $a=2(v+1)$。因为 $2b<\ell(v+1)$ 且 $b$ 远大于 $G h^3$，有 $\ell\ge9G$。这排除在 $0$ 和 $\pm(G+\delta)$ 附近的指定窗口里出现非零 $\ell$ 倍数。若 $\pm(b+\delta)$ 附近有这样的倍数，其绝对值落入 $(b-30h^3,b+30h^3]$，于是定义 $v$ 的乘积会因该因子贡献至少 $h^3$，矛盾。故可应用少低跳跃判据。 [Lean 源码 · 排除窗口内的倍数](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=69#L65)

若 $v\ge\lfloor h/5\rfloor$ 且每个嵌入的低窗重数 $\le\mu$，少低跳跃判据给出归一化长度至多 $11f(\mu(a+1)+r_L(W+1))$。由尺度条件，$a+1\le6v$、$W+1\le K$，且无分歧时 $I=f$，所以该量也受 $Iy$ 控制。若这些条件失败，原假设给出 $U'$ 全在 $[-\eta,0]$，或者 $v<\lfloor h/5\rfloor$ 且两侧的所有负跳跃满足 $2u\le-h$。后一情形有 $a=2(v+1)\le2\lfloor h/5\rfloor<h/2$，故两侧在 $[-a,0)$ 中都没有跳跃。两种情形均由同一判据得到缺陷为零。合并即得

$$
\operatorname{normLength}_O\!\left(Z_f^1(L)/(Z_f^1(L)\cap Q_{\rm cup}^{\perp})\right)\le I\,y,
\qquad y\ge 10^5\bigl(r_L K m+\mu v\bigr),
$$

其中 $Q_{\rm cup}$ 是跳跃由 $U$ 约束的晶体测试格类。 [Lean 源码 · 长度界或零缺陷](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=74#L70) · [少低跳跃定理](/proof/notes?file=src%2FNew%2FLift%2FExponentTheorems.lean#l69-liftkummerchartfew_low_jumps)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FCrystallineBound.lean&view=source&end=74#L17)
