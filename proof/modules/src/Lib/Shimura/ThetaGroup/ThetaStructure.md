# Theta 坐标的刚性及平移的挠性

### L16 IsTranslationLift.mul

用截面提升的复合引理复合两个提升。基空间上两次平移的复合是按 $z+w$ 平移，由加法结合律。截面端的复合就是 $\Phi\Psi$。 [截面提升的复合](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l171-issectionliftcomp) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=17#L16)

### L19 IsTranslationLift.pow

对 $k$ 归纳。$k=0$ 时是零平移和恒等提升，即沿恒等态射拉回截面。递推时把已有提升再与 $\Phi$ 复合，用平移提升的乘法及 $(k+1)z=kz+z$。 [拉回截面给出提升](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l162-issectionlift_pullsections) · [平移提升的乘法](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l16-istranslationliftmul) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=20#L19)

### L22 exists_isTranslationLift_iff

截面提升给出平移拉回的 Picard 类等于原类。反过来，在局部基环上，类相等给出一个截面提升。展开 Picard 配对并用加法交换律，这个类相等恰等价于相应平移点与恒等映射的配对为零。 [截面提升保存 Picard 类](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l125-issectionliftpicclass_eq) · [由 Picard 类相等构造截面提升](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l140-exists_issectionlift) · [Picard 配对的定义](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l109-picpairing) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=25#L22)

### L30 IsThetaStructure

要求 $c_s(-t)=c_t(s)$。对每个 $m\in\mathbb Z^\times$ 和 $s\in H$，映射 $x\mapsto mx+\eta(s)$ 有提升，将坐标截面 $X_t$ 送到 $c_s(t)X_{m(s+t)}$。另外，$s\in L_g$ 时 $X_s=X_0$，$|H|$ 在 $R$ 中可逆，且对每个 $s\notin L_g$，有 $\sum_{l\in L_g}c_s(l)^2=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=37#L30)

### L46 IsThetaStructure.pull_eq_of_intertwines

记 $P=\sum_{l\in L_g}U(-l)$。从 $X_l=X_0$ 对两边用 $U(t)$，再乘 $c_t(-l)$，得 $X_{t+l}=c_t(-l)X_t$。对 $t\notin L_g$，应用此式于 $-l$，并用 $c_{-l}(t)=c_t(l)$，可得 $PX_t=(\sum_{l\in L_g}c_t(l)^2)X_t=0$。对 $t\in L_g$，先写 $X_t=X_0$，每个 $U(-l)X_0=X_{-l}=X_0$。所以 $PX_t$ 总在 $RX_0$ 中。因坐标张成，$P$ 的整个像都在此直线中。

设 $v=T(X'_0)$。由交织条件，$U(-l)v=T(X'_{-l})=v$，故 $Pv=|L_g|v$。因为 $|L_g|\mid |H|$ 且 $|H|$ 可逆，$|L_g|$ 也可逆，得 $v=aX_0$。再用交织条件及 $c_s(0)=1$，有 $T(X'_s)=aX_s$ 对所有 $s$ 成立。由截面提升对坐标的判据，$f^*N'=N$。 [截面提升的坐标判据](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l145-issectionliftpull_eq_of_coordsection) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=54#L46)

### L62 IsThetaStructure.pull_eq_of_picClass_eq

由 Picard 类相等取截面提升 $T$。从两套 theta 结构分别取 $U(m,s)$、$U'(m,s)$。因为 $f$ 可加且将 $\eta(s)$ 送到 $\eta'(s)$，$TU'(m,s)$ 与 $U(m,s)T$ 提升同一态射。$A$ 上的全局函数为常数，故两个提升相差一个可逆标量，写成 $TU'(m,s)=b(m,s)U(m,s)T$。 [同一态射的两个提升相差一个单位倍数](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l180-issectionliftexists_eq_smul)

在坐标截面上计算 `U(1,2s) U(-1,0) U(1,s) = U(1,s) U(-1,0)`。两边都把 $X_t$ 送到 $X_{s-t}$ 的倍数。由 $c_s(-t)=c_t(s)$ 和每个特征的乘法公式，$c_{2s}(-s-t)=c_{s+t}(s)^2=c_s(-s-t)^2=c_s(-t)^2$，最后一步用 $c_s(-s)=c_s(s)$ 及 $c_s(-s)c_s(s)=1$。再乘 $c_s(t)$，得 $c_s(-t)$，与右侧系数相同。坐标截面张成，所以等式对算子成立。用前面的比例关系，得到
$$
TU'(1,s)U'(-1,0)v
=U(1,2s)TU'(-1,0)U'(1,s)v .
$$
两边在移过 $T$ 后均含同一可逆标量 $b(1,s)b(-1,0)$。取 $v=X'_{-s}$。由 $c'_0(t)=1$，两边的共同因子为可逆的 $c'_s(s)=c'_s(-s)$，消去得到 $T(X'_{2s})=U(1,2s)T(X'_0)$。$|H|$ 为奇数，故倍乘 $2$ 在 $H$ 上双射，所需交织式对全部指标成立。应用坐标交织判据得结论。 [由坐标交织确定线性系的拉回](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l46-isthetastructurepull_eq_of_intertwines) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=74#L62)

### L82 IsThetaStructure.card_nsmul_eq_zero_of_lift

令 $n=|H|$，取 $U(s)$ 为 $\eta(s)$ 的 theta 提升。因为 $ns=0$ 且 $\eta$ 可加，平移提升的乘方与复合使 $\Psi^n$ 和 $(\Psi U(s))^n$ 都提升按 $ny$ 平移。全局函数为常数，两者相差可逆标量，故 $\Psi^n$ 与 $\Psi U(s)$ 交换。对 $X_0$ 求值，利用 $U(s)X_0=X_s$、$\Psi^n\Psi=\Psi\Psi^n$ 及 $\Psi$ 的单射性，得 $\Psi^n X_s=U(s)\Psi^n X_0$。 [平移提升的乘方](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l19-istranslationliftpow) · [同一态射的两个提升相差一个单位倍数](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FSectionLifts.lean#l180-issectionliftexists_eq_smul)

对 $\Psi^n$ 用坐标交织判据，得按 $ny$ 平移拉回线性系 $N$ 仍为 $N$。因 $N$ 给出射影嵌入，其外延引理使该平移等于恒等。沿截面 $y$ 求值得 $y+ny=y$，消去 $y$ 即得 $ny=0$。 [由坐标交织确定线性系的拉回](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean#l46-isthetastructurepull_eq_of_intertwines) · [射影嵌入的态射外延判据](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l16-linebundleisprojembeddingext) · [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FThetaStructure.lean&view=source&end=89#L82)
