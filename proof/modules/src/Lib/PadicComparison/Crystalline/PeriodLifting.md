# 除幂基、Koszul 正合性与周期系数提升

### L20 exists_preEnvelope_basis

设 $B$ 是无 $p$ 挠的 $p$ 进完备环，$T$ 是以 $u_a v^n$ 为 $B$ 基的代数，且 $t\in B$。在 $T$ 中定义 $B$ 线性映射 $F$，将各基向量送到 $u_a z^n$。用 $(t-X)^n$ 的系数展开，$F$ 再作用一次将 $z=t-v$ 换回 $v$，故 $F$ 为对合，给出 $T$ 的新基。令 $y_n=z^n\otimes (n!)^{-1}$，它属于除幂包，且 $n!y_n=z^n$。

若 $u_a y_n$ 间有有限线性关系，将其送进 $T\otimes_{\mathbb Z}\mathbb Q$，施加新基的 $(a,n)$ 坐标并乘 $n!$，得到原系数在 $B\otimes_{\mathbb Z}\mathbb Q$ 中为零。$B$ 无整数挠，故系数全为零。为证张成，由生成代数的定义，只需处理 $T$ 的基元素乘除幂生成元的任意有限积。用 $u_a z^n=n!u_a y_n$ 化为 $u_a y_n$ 乘积，再逐个用 $y_n y_m=\binom{n+m}{n}y_{n+m}$ 吸收生成元。该乘积公式直接在有理张量环中由阶乘公式得到。因此所给族既线性无关又张成，构成所需基。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean&view=source&end=39#L20)

### L45 koszulExact_pd_line

设 $B\to E$ 是无 $p$ 挠的 $p$ 进完备 $A$ 代数之间的映射，$E$ 有 $B$ 拓扑基 $u_a y_n$，其中 $u_0=1$，$t\in B$，$v\in E^\times$，且 $n!y_n=(t-v)^n$。记 $z=t-v$。设 $q=p^3d$ 在扩标量环 $K$ 中可逆，$\gamma$ 是满足 $\gamma(v)=(1+q)v$ 的 $B$ 代数自同态。对各 $a\ne0$，按假设取 $\eta_a,c_a$ 使 $\gamma(u_a)=(1+\eta_a)u_a$ 且 $q=p\eta_a c_a$。要证明 $0\to K\otimes_A B\to K\otimes_A E\xrightarrow{\gamma-1}K\otimes_A E\to0$ 正合。由 $\gamma(z)=z-qv$，构造满足下列等式的多项式。 [除幂理想](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean#l15-pdideal)
\[
 (n+1)!\,P(X)=(z+pX)^{n+1},\qquad P(X)\in E[X].
\]
存在这样的多项式，因为 $z,p$ 都有除幂，因而 $z+pX$ 在多项式的除幂理想中。用无整数挠性约去 $(n+1)!$，算得 $P(0)=y_{n+1}$、$P'(0)=p y_n$、$P(-p^2dv)=\gamma(y_{n+1})$。把最后一次求值在零点作二项展开，二阶余项含 $p^4d^2v^2$，给出某个 $w_n$ 使
\[
 \gamma(y_{n+1})-y_{n+1}=-qv(y_n+p w_n).
\]

由 $j$ 在完备化上双射，指定拓扑基 $e_{a,n}=u_a y_n$ 上的值可唯一延拓为到完备目标的线性映射。令 $\kappa:E\to B$ 取 $(0,0)$ 系数，$m:B\to E$ 为结构映射。因 $u_0=y_0=1$，有 $\kappa m=1$，而 $\gamma m=m$。令 $S(e_{0,n})=-y_{n+1}$，当 $a\ne0$ 时令 $S(e_{a,n})=p c_a v e_{a,n}$。写 $D_0=0$、$D_{n+1}=y_n+p w_n$。定义
\[
 \begin{aligned}
 W(e_{0,n})&=-w_n,\\
 W(e_{a,n})&=-c_a\gamma(u_a)(y_n-\gamma(v)D_n)\quad(a\ne0).
 \end{aligned}
\]
在 $a=0$ 的基项上，二项展开式立即给 $(\gamma-1)S=qv(1-pW)$。在 $a\ne0$ 的基项上，把 $\gamma(y_n)=y_n-qvD_n$ 与 $\gamma(v)=(1+q)v$ 代入，使用 $p c_a\eta_a=q$ 得同一式，零次也由 $D_0=0$ 包括。

再令 $G(e_{a,n})=-\eta_a e_{a,n}$ 当 $a\ne0$，令 $G(e_{0,n})=-q((n+1)y_n-t y_{n-1})$ 当 $n\ge1$，并令 $G(e_{0,0})=-q$。则 $SG=m(qt\kappa)-qv$。在 $a\ne0$ 项上这是 $p c_a\eta_a=q$。在 $a=0,n\ge1$ 项上用 $(t-v)y_n=(n+1)y_{n+1}$，此式由两个除幂等式乘 $n!$ 再约去得到。在 $(0,0)$ 处两边为 $q(t-v)$。两个恒等式因在拓扑基上验证而成立。

$1-pW$ 可逆：若它杀掉 $x$，序列 $W^n x$ 满足 $W^n x=pW^{n+1}x$，由导出完备性的移位差映射单射得 $x=0$；满射由导出完备的逐模 $p$ 提升，因为 $x=(1-pW)x+pWx$。扩到 $K$ 后，乘 $q$ 和乘 $v$ 都可逆，故 $(\gamma-1)S$ 与 $qv$ 都双射。由 $\kappa m=1$ 得 $m$ 单射，且其像被 $\gamma$ 固定。对任一不动点 $x$，写 $x=qv y$，则 $SGy=m(qt\kappa y)-x$ 也被固定。因 $(\gamma-1)S$ 单射，$Gy=0$，所以 $x=m(qt\kappa y)$。最后，$(\gamma-1)S$ 满射蕴含 $\gamma-1$ 满射，完成正合性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean&view=source&end=85#L45)

### L95 CoeffCompBij.periodAlg_of_almostCoeff

记 $P(b)=(S\otimes_{A_{\inf}}W(\mathfrak m))\otimes_{A_{\inf}}W(b)$，其中 $W(\mathfrak m)$ 为 wittMaxIdeal，记 $Q$ 为 $p$ 进完备化。Witt 首坐标把 $W(\mathfrak m)$ 降到 $\mathfrak m$，这是模 $p$ 约化：满射由 Teichmüller 提升给出，核由 witt_reduction_spec 及各坐标的理想条件等于 $pW(\mathfrak m)$。对 $P(b)$ 用两个 Witt 首坐标，并重排张量因子，得到到 $b\otimes_{\mathcal O^\flat}(\mathcal O^\flat\otimes_{A_{\inf}} S)\otimes_{\mathcal O^\flat}\mathfrak m$ 的自然映射。重排利用 $A_{\inf}\to\mathcal O^\flat$ 满射给出的标量相容性。目标被 $p$ 杀掉，所以映射经第一层商延伸到 $Q(P(b))$。

对完美的 $b$，$W(b)\to b$ 是模 $p$ 约化，而 $W(\mathfrak m)\to\mathfrak m$ 在张量到被 $p$ 杀掉的 $b$ 后给出双射。故该自然映射在 $P(b)$ 上是模 $p$ 约化。完备化的第一层求值满射，核等于 $pQ(P(b))$，所以延伸后仍是约化。由周期环对的正则性和两边测试代数的无挠条件，可依次应用 isSMulRegular_tensor_of_flat_mod、isSMulRegular_tensor_witt 与 isSMulRegular_completion，得到 $p$ 在完备系数上正则。于是两边的乘 $p$ 和约化组成逐点短正合列，系数比较与约化交换。完备系数的各次上同调导出完备。应用 CoeffCompBij.of_mod，把题设的 almost 系数比较提升到 $Q(P(b))$ 上。 [模约化给出短正合列](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l94-modshortexact_of_isreductionmod) · [把模约化的上同调比较双射提升到完备系数](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l109-comparisonisbijectiveof_mod)

用 $N$ 的平坦扩标量条件及 $N'$ 给定的扩标量双射，将比较送到 $K\otimes_S Q(P(b))$。$W(\mathfrak m)$ 包含到 $A_{\inf}$，反向可乘 $\tau$ 映入 $W(\mathfrak m)$。张量、完备化及再扩标量后，两方向复合仍为乘 $\tau$。它在 $K$ 中是单位，所以由包含得到的自然变换逐点双射。再用 moduleCompletionIso 把模完备化识别为相应代数的完备化，便得到与所求周期系数的自然同构。系数同构与 $\beta$ 交换，故由 isBijective_iff_of_coeff_iso，双射性转移到所求比较。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean&view=source&end=145#L95)
