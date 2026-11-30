# Theta 坐标的刚性及平移的挠性

### L16 IsTranslationLift.mul

先用 `IsSectionLift.comp` 复合两个截面提升。基空间上两次平移的复合是按 $z+w$ 平移，由加法结合律。截面端的复合就是 $\Phi\Psi$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=17#L16)

### L19 IsTranslationLift.pow

对 $k$ 归纳。$k=0$ 时是零平移和恒等提升，用 `isSectionLift_pullSections`。递推时把已有提升再与 $\Phi$ 相乘，应用 L16，并用 $(k+1)z=kz+z$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=20#L19)

### L22 exists_isTranslationLift_iff

截面提升给出平移拉回的 Picard 类等于原类（`picClass_eq`）。反过来，局部基环上，类相等可用 `exists_isSectionLift` 取提升。展开 `Pic.pairing` 并用加法交换律，这个类相等正等价于相应平移点与恒等映射的配对为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=25#L22)

### L30 IsThetaStructure

要求 $c_s(-t)=c_t(s)$。对每个 $m\in\mathbb Z^\times$ 和 $s\in H$，映射 $x\mapsto mx+\eta(s)$ 有提升，将坐标截面 $X_t$ 送到 $c_s(t)X_{m(s+t)}$。另外，$s\in L_g$ 时 $X_s=X_0$，$|H|$ 在 $R$ 中可逆，且对每个 $s\notin L_g$，有 $\sum_{l\in L_g}c_s(l)^2=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=37#L30)

### L46 IsThetaStructure.pull_eq_of_intertwines

记 $P=\sum_{l\in L_g}U(-l)$。从 $X_l=X_0$ 对两边用 $U(t)$，再乘 $c_t(-l)$，得 $X_{t+l}=c_t(-l)X_t$。对 $t\notin L_g$，应用此式于 $-l$，并用 $c_{-l}(t)=c_t(l)$，可得 $PX_t=(\sum_{l\in L_g}c_t(l)^2)X_t=0$。对 $t\in L_g$，先写 $X_t=X_0$，每个 $U(-l)X_0=X_{-l}=X_0$。所以 $PX_t$ 总在 $RX_0$ 中。因坐标张成，$P$ 的整个像都在此直线中。

设 $v=T(X'_0)$。由交织条件，$U(-l)v=T(X'_{-l})=v$，故 $Pv=|L_g|v$。由 $|L_g|\mid |H|$ 以及 $|H|$ 可逆，$|L_g|$ 也可逆，从而 $v=aX_0$。再用交织条件与 $c_s(0)=1$，得 $T(X'_s)=aX_s$ 对所有 $s$ 成立。应用 `IsSectionLift.pull_eq_of_coordSection` 得 $f^*N'=N$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=54#L46)

### L62 IsThetaStructure.pull_eq_of_picClass_eq

由 Picard 类相等用 `exists_isSectionLift` 取 $T$。从两套 theta 结构分别取 $U(m,s)$、$U'(m,s)$。因为 $f$ 可加且把 $\eta(s)$ 送到 $\eta'(s)$，$TU'(m,s)$ 与 $U(m,s)T$ 提升同一态射。用 $A$ 上全局函数为常数以及 `IsSectionLift.exists_eq_smul`，得 $TU'(m,s)=b(m,s)U(m,s)T$。

在坐标截面上计算 `U(1,2s) U(-1,0) U(1,s) = U(1,s) U(-1,0)`。两边将 $X_t$ 送到 $X_{s-t}$ 的倍数，系数相等由 $c_s(-t)=c_t(s)$ 和特征的加法乘法公式。坐标张成使它成为算子等式。用上面的比例关系，得到
$$
TU'(1,s)U'(-1,0)v
=U(1,2s)TU'(-1,0)U'(1,s)v .
$$
两边在移过 $T$ 后都乘同一个标量 $b(1,s)b(-1,0)$。取 $v=X'_{-s}$。由 $c'_0(t)=1$，两边的共同因子是可逆的 $c'_s(s)=c'_s(-s)$，消去得 $T(X'_{2s})=U(1,2s)T(X'_0)$。$|H|$ 为奇数，故倍乘 $2$ 在 $H$ 上双射，所需交织式对所有指标成立。应用 L46 得结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=74#L62)

### L82 IsThetaStructure.card_nsmul_eq_zero_of_lift

令 $n=|H|$，取 $U(s)$ 为 $\eta(s)$ 的 theta 提升。因为 $ns=0$ 且 $\eta$ 可加，L16、L19 给 $\Psi^n$ 和 $(\Psi U(s))^n$ 都是 $ny$ 的平移提升。全局函数为常数，故 `IsSectionLift.exists_eq_smul` 使前者为后者的标量倍。于是 $\Psi^n$ 与 $\Psi U(s)$ 交换。对 $X_0$ 求值，利用 $U(s)X_0=X_s$、$\Psi^n\Psi=\Psi\Psi^n$，再用平移提升 $\Psi$ 的单射性，得 $\Psi^n X_s=U(s)\Psi^n X_0$。

对 $\Psi^n$ 应用 L46，得按 $ny$ 平移拉回 $N$ 等于 $N$。因为 $N$ 是射影嵌入，`IsProjEmbedding.ext` 说明该平移等于恒等。沿截面 $y$ 求值得 $y+ny=y$，消去 $y$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=89#L82)
