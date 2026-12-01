# 周期矩阵的基与整除性

### L16 Lift.tau_ne_zero

$\theta(\tau)\ne0$，而环同态将零映为零，因此 $\tau\ne0$。 [theta 像的非零性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l115-theta_tau_ne_zero) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source#L16)

### L21 Lift.lifting_the_exponent

写 $n=mp^k$，其中 $k=v_p(n)$，$p\nmid m$，置 $s=\sum_{i<m}x^i$。用 ZMod.exists_one_add_mul_pow_prime_pow_eq，条件 $f(v)\mid f(x-1)$ 与 $pf(x-1)f(v)\mid f(x-1)^p$ 给出
\[
 (1+f(x-1)f(s))^{p^k}-1=p^kf(x-1)(f(s)+f(v)f(y)).
\]
这里因 $f$ 满射，修正项可写为某个 $y\in A_{\inf}$ 的像。因 $x\equiv1\bmod v$，$s+vy\equiv m\bmod v$。$m$ 的常数 Witt 坐标是非零的素域元素，故 $m$ 是单位。$v$ 不是单位，isAdicComplete_span_singleton 和 isUnit_of_dvd_sub 给出 $s+vy$ 为单位。再用几何和式识别左边为 $f(x^n-1)$，并约去右式中的单位像，得到整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=30#L21)

### L34 Lift.Chart.associated_E_mul_tau_mu

把 $E$ 与 $\xi$ 的伴随关系乘以 $\tau$，再用 $\xi\tau=\mu$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=35#L34)

### L37 Lift.Chart.associated_smul_E

因 $\theta$ 与 Galois 作用相容且 $\theta(E)=0$，有 $\theta(gE)=0$。由 $\ker\theta=(\xi)$ 及 $E$ 与 $\xi$ 伴随，$E\mid gE$。associated_smul_of_dvd 随即给出两者伴随。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=38#L37)

### L40 Lift.Chart.exists_tau_mul_E_eq_mul_epsTilt_pow_sub

记 $k=v_p(n)$、$x=[\epsilon]$，在 $A_{\inf}/(-z\mu)$ 中应用 lifting_the_exponent，取 $v=\tau$。$\tau$ 的 Witt 剩余像为零，故它不是单位；由 $\mu=\xi\tau=x-1$ 得第一条整除。由 $\xi=pu+zs$，在此商中 $\mu^2=\mu\tau\xi$ 等于 $p\mu\tau u$ 的像，且 $\mu^2\mid\mu^p$，所以第二条整除也成立。因而 $x^n-1$ 的像整除 $p^k\mu$ 的像。将商中的见证提升回 $A_{\inf}$，可得
\[
 p^k\mu-a(x^n-1)=-z\mu q .
\]
再取 $v_0$ 使 $E\tau=\mu v_0$，得到 $E\tau(p^k+zq)=av_0(x^n-1)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=46#L40)

### L51 Lift.Chart.IsPeriodMatrix

周期矩阵的结构数据要求以下四项。存在 $W$ 使 $UW=(E\tau)^h I$。存在矩阵 $F,F'$，$F$ 的各项属于双交换子，且 $F'F=I$、$\varphi(U)=vUF$。固定图常数和 $\theta(z)$ 的每个 $g$ 都有一个 $A_{\inf}$ 上的矩阵 $\rho$，使 $\rho\,gU=U$。最后只要 $Uy=E^hw$ 可解，对每个 $S$-线性 $f$，以延拓 $\widehat f$ 逐项作用于 $y$ 后，$U\widehat f(y)$ 仍可写成 $E^h$ 乘某个向量。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=55#L51)

### L57 Lift.Chart.E_ne_zero

图中 $E$ 与素元 $\xi$ 伴随，故 $E$ 也是素元，特别地非零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source#L57)

### L63 Lift.Chart.exists_p_pow_mul_mem_amaxImage

矩阵只有有限个坐标，在局部化 $B^+=A_{\max}[1/p]$ 中可用同一 $p^k$ 清去各项分母。若 $y_j$ 落在 $A_{\max}$ 的像中，则每个 $p^k(Uy)_i$ 也落在该像中，因为它是其中元素的积之和。由 $Uy=e^h w$ 及 $e\mid\mu$，用 amaxImage.p_pow_mul_mem_of_dvd_mu，以额外的 $p^{2h}$ 清去 $e^h$。因此统一的指数 $k+2h$ 即可。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=68#L63)

### L75 Lift.Chart.IsPeriodMatrix.mulVec_injective

由 $UW=(E\tau)^h I$ 取行列式，得 $\det U\,\det W=(E\tau)^{h|d|}\ne0$，其中 $E,\tau$ 均非零。故 $\det U\ne0$，由 mulVec_injective_of_det_ne_zero 得向量作用单射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=76#L75)

### L81 Lift.Chart.IsPeriodMatrix.exists_basis

记 $S_B$ 为双交换子，省略向 $B^+$ 的嵌入。取 $W,F,F'$ 如周期矩阵的定义。由 mulVec_injective，$UW=(E\tau)^h I$ 也给出 $WUy=(E\tau)^hy$。用 exists_p_pow_mul_mem_amaxImage 分别对 $W,E\tau$ 及 $U,E$ 选统一指数 $n,k$。若 $Uy=E^hx$ 且 $x$ 在 $A_{\inf}$ 上，则 $p^ny$ 落在 $A_{\max}$ 的像里。每个延拓 $\widehat f$ 保持该像。若 $U\widehat f(y)=E^hw$，因而 $p^{k+n}w$ 的每个坐标也落在该像里。

令 $V$ 为所有这些 $p^{k+n}w_i$ 的集合。要对 $V$ 用 exists_Ainf_eq_of_contraction，取 $\xi=E\varepsilon$，说明每个 $w$ 有同类的 $w'$ 满足 $\varphi(w')=vE^hw$。令 $x'=\varphi^{-1}(vE^hx)$。对任意 $Ua=rx'$ 施加 Frobenius，用 $\varphi(U)=vUF$，约去单位 $v$，再由 $U$ 单射得 $F\varphi(a)=\varphi(r)y$。取 $a=Wx'$、$r=(E\tau)^h$，乘左逆 $F'$，便知 $\varphi(Wx')$ 逐项被 $\varphi(\tau)^h$ 整除。由 pow_dvd_of_map 将整除拉回：在一次幂上，若 $\mu=\varphi(\tau)$ 整除 $\varphi(b)$，则 $\theta(\varphi^{j+1}(b))=0$ 对每个 $j\ge0$ 成立，因为 $\theta(\varphi^j(\mu))=0$，再用 dvd_of_thetaBPlus_frobEnd_eq_zero 和 tau_dvd_of_theta_frobEnd。故 $Wx'=\tau^hy'$，约去 $\tau^h$ 得 $Uy'=E^hx'$。

取 $f'=\varphi^{-1}f\varphi$。因为 $\varphi(S)\subseteq S$，用 $\varphi$ 的单射性验证 $f'$ 的 $S$-线性。延拓也满足 $\varphi\widehat f'=\widehat f\varphi$：两边在 $A_{\inf}$ 上相同，且在 $A_{\max}$ 的像上保持整性，故由延拓的唯一性相同。稳定性给出 $U\widehat f'(y')=E^hw'$。$\widehat f$ 在 $S_B$ 上线性，且 $F$ 的各项和 $\varphi(E)^h$ 在 $S_B$ 中，所以对 $F\varphi(y')=\varphi(E)^h y$ 施加 $\widehat f$ 后得到 $F\varphi(\widehat f'(y'))=\varphi(E)^h\widehat f(y)$。将 $w'$ 的等式施加 $\varphi$，代入此式与 $\varphi(U)=vUF$，约去非零的 $\varphi(E)^h$，得到所需关系。于是对 $a=p^{k+n}w_i$、$a'=p^{k+n}w'_i$，有 $\xi^h a=\varepsilon^h v^{-1}\varphi(a')$。收缩引理给出统一的 $N=h+1+k+n$，使每个 $p^Nw_i$ 都来自 $A_{\inf}$。

设 $P\subseteq A_{\inf}^d$ 由能以 $S_B$ 上的 $y$ 解 $Uy=E^hx$ 的 $x$ 组成，它是 $S$-子模。$U$ 单射，且乘 $E^h$ 并嵌入 $B^+$ 单射，所以任取有限个 $x_j\in P$ 及对应的 $y_j$，两族满足相同的 $A_{\inf}$-线性关系。若 $x_j$ 在 $S$ 上线性无关，任一 $A_{\inf}$-关系也给出 $y_j$ 间的关系。逐个使用延拓坐标，因 $y_j$ 的分量属于 $S_B$，可把它变成系数为原系数的 $S$-坐标的关系，传回 $x_j$ 后这些坐标全为零。图的坐标分离性给出原系数全为零。因此 $\operatorname{rank}_S P\le |d|$。$P$ 是分离且无 $p$-挠的。若 $zx=px'$ 于 $P$，由 $p$ 是素元且 $p\nmid z$，$x$ 逐项被 $p$ 整除。又 $p$ 在 $S_B$ 可逆，故 $y/p$ 给出 $x/p\in P$，从而 $z$ 在 $P/pP$ 上单射。由 free_finite_of_rank_le，$P$ 有基。用其指标到 $d$ 的嵌入，把基延成由 $d$ 指标的张成族 $q_j$。取 $Q$ 的第 $j$ 列为 $q_j$，$Z$ 的第 $j$ 列为对应的 $y_j$，得 $UZ=E^hQ$ 及所需张成性质。

现任取 $Uy=E^hx$，只要求 $y$ 在 $B^+$ 上，且 $lQ=\delta g$、$p\nmid\delta$。对延拓坐标 $f_i$，先用稳定性得 $U\widehat f_i(y)=E^hw^{(i)}$。上面的收缩结论给出 $A_{\inf}$ 上的 $x^{(i)}=p^Nw^{(i)}$。因 $\widehat f_i(y)$ 的分量在 $S_B$ 中，张成性质给出 $x^{(i)}=Qs_i$，$s_i\in S^d$。对每个 $m$，在所有分量上取共同有限坐标截断 $G$，使 $y-\sum_{i\in G}b_i\widehat f_i(y)$ 属于 $p^{m+k}\operatorname{im}(A_{\max})^d$，其中 $b_i$ 是图的基元素。令 $t=p^Nx-Q\sum_{i\in G}b_i s_i$。将上述 $y$ 的差乘 $p^N$ 后施加 $U$，得到 $E^ht$。先除以 $p^{m+k}$ 使输入落在 $A_{\max}$ 的像，再用指数 $k$ 的整性结论，得 $t$ 每个分量在 $A_{\max}$ 中被 $p^m$ 整除。由 mem_span_pow_of_p_pow_dvd，它们属于 $(p,\xi)^m$。所以
\[
 l\cdot(p^Nx)-\delta\,g\cdot\sum_{i\in G}b_i s_i=l\cdot t\in(p,\xi)^m.
\]
对每个 $m$ 如此，由 dvd_of_approx 得 $\delta\mid l\cdot(p^Nx)$。因 $p$ 是素元且 $p\nmid\delta$，逐个除去见证中的 $p$ 因子并约去，得到 $\delta\mid l\cdot x$。

最后，若 $lQ=0$，对任意 $x$，用 $Wx$ 解 $Uy=E^h(\tau^h x)$。取 $\delta=z^m$、$g=0$，因为 $p\nmid z^m$，刚证的整除给出每个 $z^m$ 都整除 $\tau^h(l\cdot x)$。在 $B^+$ 用 eq_zero_of_z_pow_dvd 得乘积为零。嵌入单射且 $\tau\ne0$，故对每个 $x$ 有 $l\cdot x=0$。取坐标向量即 $l=0$，因此 $\det Q\ne0$。 [以 Frobenius 收缩取得整性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FBdR.lean#l115-exists_ainf_eq_of_contraction) · [有限秩模的自由性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean#l97-free_finite_of_rank_le) · [由各阶逼近推出整除](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l214-dvd_of_approx) · [各阶整除推出零](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FChartScalars.lean#l228-liftcharteq_zero_of_z_pow_dvd) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FWachKisin%2FPeriodMatrixBasis.lean&view=source&end=153#L81)
