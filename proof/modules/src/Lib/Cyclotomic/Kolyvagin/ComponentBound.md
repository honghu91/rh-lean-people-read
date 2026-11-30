# Kolyvagin 余循环、Artin 互反律与圆分分量的界

以下把 $\Omega^\times$ 中的乘法写成加法时，用 $g u$ 表示 Galois 作用，用 $k u$ 表示乘方，用 $u^\times$ 表示恢复乘法记号后的域元素。$B$ 是乘法赋值，主单位满足 $B(u^\times-1)<1$。

### L29 IsFrob.sub_nsmul_mem_principalUnits

令 $v$ 为 $u$ 对应的非零域元素。由 $B(v)^m=1$ 和 $m>0$ 得 $B(v)=1$。Frobenius 条件给出 $B(gv-v^a)<1$，且 $B(v^a)=1$。除以 $v^a$ 得 $B(gv/v^a-1)<1$，即所求的主单位条件。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=31#L29)

### L33 eq_of_mem_principalUnits

记 $u=\mu_m(a-b)$，其中 $\mu_m$ 为 $\mathbb Z/m\mathbb Z$ 到 $m$ 次单位根群的同构。则 $u^m=1$ 且 $B(u-1)<1$。由 $B(m)=1$，约化在 $m$ 次单位根上单射（源码引用 `eq_of_val_sub_lt_one`），所以 $u=1$。再用 $\mu_m$ 的单射性得 $a=b$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=35#L33)

### L39 mem_cycloGalGroup_of_inertia

取任意 $N$ 次单位根 $z$。$N=ma$ 蕴含 $z^a$ 是 $m$ 次单位根，故 $g(z^a)=z^a$，而 $B(z^a)=1$。因 $g$ 在惯性群中且 $B(a)=1$，对 $a$ 次根使用 `inertia_fixes_root_of_unit`，得 $g(z)=z$。于是 $g$ 属于模 $N$ 圆分特征的核。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=42#L39) · [惯性对单位根式的作用](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean#l25-inertia_fixes_root_of_unit)

### L44 exists_inertia_cycChar_eq

由 `exists_comap_intQpBar_eq` 取嵌入 $\Omega\hookrightarrow\overline{\mathbb Q}_\ell$，使 $B$ 是局部整数赋值的拉回。`exists_galois_restrict` 给出相容的限制群同态。因 $a$ 与 $\ell$ 互素，`exists_inertia_cyclotomicGp_eq` 给出圆分特征为 $a$ 的局部惯性元素。其限制属于 $B$ 的惯性群，且等变性保证限制前后在所有 $\ell$ 幂次单位根上的作用相同，故 $\ell$-进圆分特征仍为 $a$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=47#L44) · [局部圆分惯性引理](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean#l25-exists_inertia_cyclotomicgp_eq)

### L49 cycPowDirichlet_smul

设 $k=v_\ell(m)$。将模 $Nm$ 的特征值 $a$ 分别降到模 $\ell^k$ 和模 $N$。前一个同余说明 $\ell^k\mid\mathrm{cyc}_\ell(g)-a$ 于 $\mathbb Z_\ell$。因 $m$ 与 $\ell^k$ 在 $\mathbb Z_\ell$ 中相差一个单位，$m$ 也整除此差，继而整除两个 $e$ 次幂的差。映入 $O$ 后乘以由模 $N$ 同余确定的 $\psi(a)$，两边对 $x$ 的作用仅相差 $m$ 的倍数对 $x$ 的作用，由 $mx=0$ 即得等式。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=55#L49)

### L64 exists_kolyvagin_cocycles

**构造。** 记 $d_0=N\ell^n$、$R=\mathbb Z/\ell^n\mathbb Z$、$V=O/\ell^nO$，并以 $[u]_r=u/r+\mathbb Z$ 表示模 $r$ 剩余类在 $\mathbb Q/\mathbb Z$ 中的像。由 `exists_jacobi_family` 取 $J$，选择 $y(x)$ 使 $\ell^n y(x)=J(x)$。给定 $q\in P$，循环群 $(\mathbb Z/q\mathbb Z)^\times$ 的阶 $q-1$ 被 $\ell^n$ 整除。取加法对数 $L_q:(\mathbb Z/q\mathbb Z)^\times\to R$，把生成元送到 $1$。对 $S\subseteq P$ 和移位参数 $d_q\in R$，令 $\Lambda_{S,d}$ 对一个 $R$ 值函数 $F$ 先施加各个算子

$$
D_{q,d}F(x)=\sum_{u\in(\mathbb Z/q\mathbb Z)^\times}(L_q(u)-d_q)F(x+[u]_q),
$$

再取 $\sum_{a\in(\mathbb Z/d_0\mathbb Z)^\times} a^e\psi(a)F([a]_{d_0})$ 到 $V$ 中。平移彼此交换，所以可按任意顺序展开。固定 $S\subseteq P$，置 $M=d_0\prod_{q\in S}q$。这些求和仅用 $M$ 阶挠点，且 $p\equiv1\pmod M$。在这些点上，$\gamma$ 和 $g\gamma g^{-1}$ 对 $J(x)$ 的作用相同，因为模 $M$ 圆分特征的像交换。故

$$
F_g(x)=\mu_{\ell^n}^{-1}\bigl(\gamma y(x)-(g\gamma g^{-1})y(x)\bigr)
$$

在这些点上有定义。源码在其余点用逆映射的任意延拓。取 $\kappa_S(g)=\Lambda_{S,0} F_g$。 [Jacobi 族及其分布关系](/proof/notes?file=src%2FLib%2FCyclotomic%2FStickelberger%2FGaussSums.lean#l96-exists_jacobi_family) · [Lean 源码 · 定义](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=97#L71)

**换元与移位。** 若 $G(x)=F(ax)$ 在 $M$ 阶挠点上成立，$a$ 代表 $g$ 的模 $d_0$ 圆分特征值，并且每个 $q\in T\subseteq S$ 上 $a$ 的剩余类为单位 $v_q$，则

$$
(\mathrm{cyc}_\ell^e\psi)(g)\,\Lambda_{T,d}G
=\Lambda_{T,f}F,\qquad f_q=d_q+L_q(v_q).
$$

当 $T=\varnothing$，在特征和中将 $u$ 换成 $a u$，用 L49 把作用系数写成 $a^e\psi(a)$。增加一个素数 $q$ 时，在 $D_{q,d}$ 中将 $u$ 换成 $v_q u$，于是 $L_q(v_qu)-f_q=L_q(u)-d_q$，且 $a(x+[u]_q)=ax+[v_qu]_q$。这给出归纳步。取 $g=1,a=1$ 时可比较在 $M$ 阶挠点上相等的函数。若 $r\in P\setminus T$，可取 $g=1,a=r$：$r\equiv1\bmod d_0$，且在 $T$ 中各素数模下均为单位。此时把 $x\mapsto F(rx)$ 换回 $F$ 只会改变移位。

对任一 $i$ 与 $r\in S$，把 $J$ 的分布关系取到 $R$ 中得

$$
\sum_{b\in\mathbb Z/r\mathbb Z}F_i(x+[b]_r)=F_i(rx) \qquad (Mx=0).
$$

确实，$r\mid M$、$r\equiv1\bmod c$ 保证可用分布关系，所以 $U=\sum_b y(x+[b]_r)-y(rx)$ 的 $\ell^n$ 倍是挠元，$U$ 本身也是挠元。圆分特征交换性使 $\gamma$ 与 $i\gamma i^{-1}$ 在 $U$ 上作用相同，再用 $\mu_{\ell^n}$ 的单射性。现在对 $T\subseteq S$ 归纳，逐个改变 $r\in T$ 处的移位。改变前后之差是 $\Lambda_{T\setminus\{r\},d}$ 作用在 $\sum_bF_i(x+[b]_r)-F_i(x)$ 上所得值的一个标量倍数。全和先由分布等式变成 $F_i(rx)$，再由换元移去 $r$，新的移位在较小集合上由归纳假设消去。因此 $\Lambda_{T,d}F_i=\Lambda_{T,0}F_i$。 [Lean 源码 · 换元与移位无关性](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=120#L98)

**余循环与零条件。** 对 $g,i$ 取 $g$ 在模 $M$ 的圆分特征代表 $a$。$t=g y(x)-y(ax)$ 是 $\ell^n$ 阶挠元，故 $g\gamma g^{-1}$ 和 $gi\gamma(gi)^{-1}$ 在 $t$ 上作用相同。把 $y(ax)=g y(x)-t$ 代入两项 $F_{gi}(ax)-F_g(ax)$ 的单位根像，消去 $t$ 后得到 $\mu_{\ell^n}(a F_i(x))$。于是由换元、移位无关性和线性性得到
$\kappa_S(gi)=\kappa_S(g)+(\mathrm{cyc}_\ell^{e+1}\psi)(g)\kappa_S(i)$。
对每个 $x$ 而言，Galois 群在离散代数元素 $y(x)$ 上的轨道映射局部常值。只取有限多个 $M$ 阶挠点，故 $\kappa_S$ 局部常值。取 $i=\gamma$ 时交换子差是零，故 $\kappa_S(\gamma)=0$。

用于验证局部零条件的计算如下。设 $\tau$ 在 $A$ 的惯性群中且固定 $M$ 次单位根，令 $a$ 代表 $\gamma$ 的模 $M$ 圆分特征。若 $A(\ell^n)=1$，且某 $r$ 满足

$$
\tau r-r=\mu_{\ell^n}(b),\qquad
A\big((\ell^n(y(x)-m_c(x)r))^\times\big)=1,\quad m_c=\mathrm{floorDiff}\ c,
$$

其中第二式对所有 $Mx=0$ 成立，便有 $a m_c(x)b-F_\tau(x)=m_c(ax)b$ 于 $R$。为此，令 $v_x=y(x)-m_c(x)r$。由 L29，$(\tau-1)v_{ax}-a(\tau-1)v_x$ 为主单位。将其展开，使用 $\tau$ 固定 $\gamma y(x)-y(ax)$，以及 $\gamma$ 和 $\tau\gamma\tau^{-1}$ 在 $\tau y(x)-y(x)$ 上都作用为 $a$ 倍。这两项均被 $\ell^n$ 杀掉，分别来自 $J$ 的等变性及 $\tau$ 固定 $M$ 次单位根。展开结果为 $\mu_{\ell^n}(a m_c(x)b-F_\tau(x)-m_c(ax)b)$，故 L33 给出所需等式。

若 $A$ 在 $\ell,p,S$ 之外，且 $\tau$ 为固定 $N$ 次单位根的惯性元素，则 $A(M/N)=1$。由 L39，$\tau$ 固定 $M$ 次单位根。由 Jacobi 族的单位性质可取 $r=0,b=0$，故 $F_\tau$ 在所有相关挠点上为零。对 $S=\varnothing$ 和 $A=B$，取 $\ell^n$ 次根 $r$ 使 $\ell^n r$ 是底域的均匀元，并用 `exists_isTameGeneratorFor` 取 $\tau$ 使 $b=1$。$p\equiv1\bmod d_0$ 保证 $A(\ell^n)=1$ 且分解群固定 $d_0$ 次单位根。由 $\operatorname{ord}_B(J(x))=m_c(x)$，减去 $m_c(x)$ 倍均匀元使赋值为零，满足上述单位条件。于是 $F_\tau(x)=a m_c(x)-m_c(ax)$。设 $W=\Lambda_{\varnothing,0}m_c$，应用换元得到
$(\mathrm{cyc}_\ell^e\psi)(\gamma)\kappa_\varnothing(\tau)=((\mathrm{cyc}_\ell^{e+1}\psi)(\gamma)-1)W$。若 $\kappa_\varnothing$ 在 $B$ 的惯性群上为零，右端也为零。 [Lean 源码 · 局部计算与余循环](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=154#L121) · [温和惯性生成元](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean#l26-exists_istamegeneratorfor)

**Frobenius 与惯性的对应。** 取 $q\in P\setminus S$、$A$ 在 $q$ 上、$\varphi$ 为 $q$-Frobenius，并选 $v\in(\mathbb Z/q\mathbb Z)^\times$ 使 $L_q(v)=1$。有 $(q,M)=1$，且 $p\equiv1\bmod qM$。由 L44 取惯性元素 $\tau$，在模 $q$ 圆分特征上为 $v^{-1}$。由于 $A(M)=1$，$\tau$ 固定 $M$ 次单位根，$\varphi$ 在其上作 $q$ 次幂。给定 $Mx=0$，令 $Y_b=y(x+[b]_q)$、$y_*=y(qx)$，选整数提升 $\lambda_u$ 代表 $L_q(u)$。$\tau Y_{vu}-Y_u$、$\varphi Y_0-y_*$ 都被 $\ell^n$ 杀掉，这是模 $qM$ 和模 $M$ 的 Jacobi 等变性。$Y_b^{\ell^n}$ 在所有 $q$ 上方处为单位，且 $\ell^n(Y_b-Y_0)$ 在这些处为主单位。这来自 $p\ne q$ 和 Jacobi 族的局部同余。

置

$$
W_\delta=\sum_{b\bmod q}Y_b-(\delta\varphi\delta^{-1})Y_0+
\sum_{u\bmod q}^{\times}\lambda_u\big((\delta\tau\delta^{-1})Y_{vu}-Y_u\big).
$$

$W_\delta$ 是 $\delta A$ 的主单位。事实上，记 $\tau'=\delta\tau\delta^{-1}$、$\varphi'=\delta\varphi\delta^{-1}$，换元 $u\mapsto vu$ 后上式等于

$$
\sum_u^\times\big[\lambda_u(\tau'Y_{vu}-Y_{vu})
-(\lambda_{vu}-\lambda_u-1)(Y_{vu}-Y_0)\big]
-(\varphi'Y_0-qY_0).
$$

第一项和最后一项由 L29 属于主单位，指数差 $\lambda_{vu}-\lambda_u-1$ 被 $\ell^n$ 整除，故中项也属于主单位。由 $q\mid qM$、$(q,c)=1$ 的分布关系，$\ell^n(\sum_bY_b-y_*)$ 为挠元。结合上面的两个 $\ell^n$ 阶挠元关系，得 $W_1$ 为挠元。故 $\gamma W_1$ 是 $W_1$ 的某个整数倍，在 $A$ 仍为主单位。另一方面，$\gamma W_{\gamma^{-1}}$ 从 $\gamma^{-1}A$ 搬回 $A$，也是主单位。

展开两者之差，并用 $\gamma$ 与其任意共轭在 $\ell^n$ 次单位根上的作用相同，可消去 $\tau Y_{vu}-Y_u$ 和 $\varphi Y_0-y_*$ 的修正项。因此
$\mu_{\ell^n}\big(\sum_u^\times L_q(u)F_\tau(x+[u]_q)-F_\varphi(qx)\big)=\gamma W_1-\gamma W_{\gamma^{-1}}$。
由 $A(\ell^n)=1$ 和 L33，括号内等于零。把此等式代入 $\Lambda_{S\cup\{q\},0}$ 的插入公式，再用 $q\equiv1\bmod d_0$ 做换元并消去移位，即得 $\kappa_{S\cup\{q\}}(\tau)=\kappa_S(\varphi)$。 [Lean 源码 · Frobenius 到惯性](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=186#L155)

[Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=186#L64)

### L196 cycPowDirichlet_smul_eq_self

若 $g$ 属于模 $Nm$ 圆分特征的核，则 $g$ 与 $g^{-1}$ 的模 $Nm$ 特征皆为 $1$。对 $g$ 和 $g^{-1}$ 分别在 L49 取 $a=1$，由 $\psi(1)=1$ 两个标量均对 $y$ 作用为恒等。逆特征在 $g$ 的值就是原特征在 $g^{-1}$ 的值。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=198#L196)

### L202 zeroSubgroup

由余循环等式，$z(1)=0$，两个零点的积仍是零点，且 $z(g^{-1})=-\chi(g)^{-1}z(g)$。故零点集是子群。`vanishingCocycles` 的局部常值条件保证它是开集，因而可作为开子群。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source#L202)

### L204 not_cycloGalGroup_le_zeroSubgroup

假设模 $f$ 的圆分核包含于 $z$ 的零点子群。对任意 $g$，元素 $(\gamma g)^{-1}g\gamma$ 属于圆分核，因为圆分特征的像交换。所以 $z((\gamma g)^{-1}g\gamma)=0$。展开两个次序的余循环等式，由 `sah` 得 $(\chi(\gamma)-1)z(g)=(\chi(g)-1)z(\gamma)=0$。逐点即 $(\chi(\gamma)-1)z=0$，与假设矛盾。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=206#L204) · [交换子等式](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l95-sah)

### L209 finite_vanishingCocycles

给有限模 $M$ 离散拓扑，并由 $\chi$ 定义 Galois 作用。每个点的稳定子含有开的模 $N\ell^n$ 圆分核，所以作用连续。取有理数上 $N$ 与 $\ell$ 上方的有限处集 $S_0$。若惯性元素在 $S_0$ 之外，因 $N$ 在该处的赋值是 $1$，惯性固定 $N$ 次单位根。它也属于 $\ell$ 之外处的惯性群，故由假设在 $s$ 中。给定余循环在其上为零，且局部常值蕴含连续，所以它嵌入 `selmerZ1.finite_unramified_cocycles` 给出的有限余循环集。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=216#L209) · [有限性引理](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean#l58-selmerz1finite_unramified_cocycles)

### L220 exists_inertia_cycPowDirichlet_eq

在 $B$ 处应用 L44 取惯性元素 $i$，其 $\ell$-进圆分特征为 $a$。$a\equiv1\bmod N$ 蕴含 $i$ 在 $N$ 的 $\ell$ 幂部分模下的特征为 $1$。写 $N=\ell^{v_\ell(N)}N'$，则 $B(N')=1$。由 L39，$i$ 固定全部 $N$ 次单位根，故 $\psi$ 因子是 $1$，所求特征值为 $a^e$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=225#L220)

### L233 artin_law_component

置 $K=\mathbb Q(\mu_{Nm})$、$G=\operatorname{Gal}(\Omega/K)$、$\Upsilon=\mathrm{cyc}_\ell^e\psi$、$d=2(a^e-1)$。由假设 $y$ 受 $G$ 固定，视为 $K^\times$ 的元素。$q\equiv1\pmod{Nm}$ 使 $q$ 在 $K$ 中完全分裂。对每个模 $Nm$ 的单位 $u$，取 $w_u$ 为 $s(u)^{-1}B$ 限制到 $K$ 的处。完全分裂保证这些 $w_u$ 构成 $q$ 上方的全部处，每处恰取一次。确实，两处相同会使两提升的商模 $G$ 落在 $B$ 的分解群在商群中的像，而该像平凡。反过来，$q$ 上方的处均由 Galois 共轭得到。由于分歧指数和剩余次数均为 $1$，由赋值的共轭相容性有
$k_u:=\operatorname{ord}_{w_u}(y)=\operatorname{ord}_{B}(s(u)y)\in\mathbb Z$。 [Lean 源码 · $q$ 的上方处与次数](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=249#L239) · [Lean 源码 · 处的枚举](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=269#L263)

用所有加法同态 $\lambda:O/\ell^\nu O\to\mathbb Q/\mathbb Z$ 检验目标元素是否为零。这些同态分离点。定义 $\eta(g)=\lambda(d\,x(g))$ 于 $G$。$m x=0$ 与 L196 使 $G$ 在 $x$ 的值上作用平凡，故 $\eta$ 是连续同态且 $m\eta=0$。在 $G$ 中的复共轭 $c$ 满足 $2x(c)=x(c^2)=0$，故 $\eta(c)=0$。

在 $\ell$ 上方的处 $A$，由 L220 取惯性元素 $\delta$ 使 $\Upsilon(\delta)=a^e$。对 $g\in G$ 属于该处分解群，$(\delta^{-1}g)^{-1}(g\delta^{-1})$ 属于同一分解群，且因圆分像交换，它固定 $N$ 次单位根，故由 $\mathrm{component}$ 的局部零条件 $x$ 在此交换子上为零。对 $\delta^{-1},g$ 使用 `sah` 给出
$(a^e-1)x(g)=(\Upsilon(g)^{-1}-1)x(\delta^{-1})=0$，最后一步用 L196。因此 $\eta$ 在 $\ell$ 上方的分解群上为零。在 $\ell$ 之外，$G$ 中的惯性元素固定 $N$ 次单位根，$x$ 的另一局部零条件直接给出 $\eta=0$。所以 $\eta$ 在所有有限处非分歧。 [Lean 源码 · 全局特征的局部消失](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=256#L248)

由 $y$ 给出的主伊代尔的有限 Artin 像经 $\eta$ 为零，因为无穷处的复共轭也被杀掉。在 $q$ 之外，若 $\eta$ 杀该处分解群，局部 Artin 项为零。否则由假设，$y$ 是单位乘一个惯性所固定的元素的 $m$ 次幂，该项也为零，这是 `sum_ord_smul_frob_eq_zero` 的第二种局部条件。该引理用 $m\eta=0$ 消去这部分。于是
$\sum_u k_u\,\eta(s(u)^{-1}\varphi s(u))=0$。
因 $\varphi\in G$，它在 $x$ 的值上作用平凡。余循环共轭公式和 L49 给出 $x(s(u)^{-1}\varphi s(u))=u^e\psi(u)x(\varphi)$。将该式代入求和，再用 $\lambda$ 的任意性，得到 $(\sum_u k_u u^e\psi(u))d\,x(\varphi)=0$。 [Lean 源码 · Artin 求和及代回](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=271#L257) · [局部项汇总引理](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l83-sum_ord_smul_frob_eq_zero)

[Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=271#L233)

### L279 reciprocity_mod_ell

记 $z=\kappa(\tau)$、$W=Oz$。$W$ 有限且被 $\ell$ 杀掉，取其 $\mathbb F_\ell$-基 $b_i$。以 $\mu_\ell$ 将第 $i$ 坐标读成单位根，再延拓成加法同态 $L_i:M\to\Omega^\times$。这种延拓存在，因为代数闭域的乘法群可除。在 $G=\operatorname{Gal}(\Omega/\mathbb Q(\mu_{N\ell}))$ 上，L196 使作用于 $\kappa$ 的标量平凡，而 $G$ 固定值域中的这些 $\ell$ 次单位根。$\kappa$ 局部常值，故 $L_i\kappa|_G$ 是连续的乘法余循环。用 `hilbert90_unitsRep` 取 $r_i$，使 $L_i\kappa(g)=g r_i-r_i$ 于 $G$。则 $y_i=\ell r_i$ 受 $G$ 固定。在既不位于 $\ell$ 上方也不位于 $T$ 上方的处，$\kappa$ 杀掉 $G$ 的惯性群，故惯性固定 $r_i$。在 $q$ 之外的其余处，题设给出 $x$ 在分解群上为零。这正是 L233 的两个局部分支。应用该引理，得到

$$
m_{iu}=\operatorname{ord}_B(s(u)y_i)\in\mathbb Z,\qquad
C_i=\sum_{u\bmod N\ell}^{\times}m_{iu}u^e\psi(u),\qquad
C_i\big(2(a^e-1)x(\varphi)\big)=0.
$$

在 $B$ 选 $\pi^\ell=q$，用加法记号写成 $\ell\pi=q$。因 $\tau$ 固定 $q$，有 $\tau\pi-\pi=\mu_\ell(j)$ 对某个 $j\in\mathbb F_\ell$。对 $u$ 令 $z_u=\kappa(s(u)^{-1}\tau s(u))$。因 $\tau\in G$，余循环的共轭公式给出 $z_u=\Upsilon_+(s(u))^{-1}z\in W$，其中 $\Upsilon_+=\mathrm{cyc}_\ell^{e+1}\psi$。$\ell(m_{iu}\pi-s(u)r_i)$ 在 $B$ 的加法赋值是 $m_{iu}-m_{iu}=0$。由 L29，$\tau-1$ 作用到 $m_{iu}\pi-s(u)r_i$ 后所得为主单位。用 Hilbert 90 等式及 $s(u)$ 将单位根指数乘以 $u$，此差恰为
$\mu_\ell(m_{iu}j-u\,\operatorname{coord}_i(z_u))$。
$q\ne\ell$，所以 L33 给出 $m_{iu}j=u\,\operatorname{coord}_i(z_u)$。因此在 $W$ 中

$$
u^e\psi(u)\sum_i(m_{iu}j)b_i
=\Upsilon_+(s(u))z_u=z.
$$

对 $u$ 求和得到 $\sum_i C_i(j b_i)=\varphi(N\ell)z$。因每个 $C_i$ 都消去同一个非零向量，它们不能为单位，故属于局部环 $O$ 的极大理想。又 $j b_i\in Oz$，所以上式左边为 $t z$，其中 $t$ 在极大理想中。由 $\varphi(N\ell)$ 是单位，$t-\varphi(N\ell)$ 也是单位；它杀掉 $z$，遂得 $z=0$。 [Lean 源码 · 延拓、Hilbert 90 与 Artin 条件](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=300#L284) · [Lean 源码 · 局部坐标与单位消去](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=317#L301)

[Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=317#L279)

### L321 exists_frob_notMem

令 $K_m$ 为模 $m$ 的圆分特征核。它是开子群，开子群 $U,V$ 也是闭集。若 $K_m$ 被两个子群的并覆盖，则 $K_m$ 含于其中一个子群：否则可取 $x\in K_m\cap(V\setminus U)$ 与 $y\in K_m\cap(U\setminus V)$，而 $xy$ 两边都不属于。由两个非包含假设，开集 $K_m\setminus(U\cup V)$ 非空。对它用 `chebotarev` 并排除 $m$ 的素因子，得到某个 $q$ 上方处 $A$ 的 Frobenius $\sigma$ 落在此开集。因 $q\nmid m$，其模 $m$ 圆分特征是 $q\bmod m$。$\sigma\in K_m$ 遂给 $q\equiv1\pmod m$，而 $\sigma$ 同时避开两子群。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=326#L321) · [Chebotarev 的开集形式](/proof/notes?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean#l22-chebotarev)

### L337 sum_floorDiff_dvd

当 $n=0$ 时商环是零环，结论成立。令 $n=k+1$，并记 $D=(a^{e+1}-1)X$，

$$
T_j=\sum_{0\le x<N\ell^j}\left\lfloor\frac{ax}{N\ell^j}\right\rfloor x^e\psi(x),
\qquad E=\ell^e\psi(\ell).
$$

$\Upsilon(\mathrm{cmConj})=-1$ 给出 $\psi(-1)=-(-1)^e$，所以可用 `IsStickelbergerBound` 的第二个条件。它给同一个 $w\in O$，使 $D\equiv2wT_j\bmod\ell^jO$ 对 $j=k,k+1$ 成立。按模 $N\ell^{k+1}$ 的单位、$\ell$ 的倍数和余项拆分 $T_{k+1}$。前一部分记为 $U$。第二部分写 $x=\ell y$ 后是 $E T_k$，因为分子与分母的 $\ell$ 约掉。余项对应 $x$ 与 $N$ 不互素，故 $\psi(x)=0$。这些部分不重叠，得到 $T_{k+1}=U+E T_k$。

因为 $e>0$，将模 $\ell^k$ 的同余乘以 $E$ 后可提升至模 $\ell^{k+1}$。两式相减得 $(1-E)D=2wU$ 于目标商环。将单位类求和中 $\lfloor a\langle-x/(N\ell^{k+1})\rangle\rfloor$ 的部分按 $x\mapsto-x$ 换元。权重 $x^e\psi(x)$ 变号，这是上面的奇性等式，且取标准代表元与取负值在商环中相容，因为模数同时是 $N$ 与 $\ell^{k+1}$ 的倍数。故 $\mathrm{floorDiff}$ 和式在商环中等于 $2U$。$E$ 在此环幂零，故 $1-E$ 由有限几何级数可逆。于是 $D=(w(1-E)^{-1})(2U)$，给出所需的整除关系。 [Stickelberger 界的定义](/proof/notes?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean#l31-isstickelbergerbound) · [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=360#L337)

### L367 nsmul_component_eq_zero

假设 $4X^2z\ne0$。取 $z'=2X^2z$，仍属 $\mathrm{component}$。它在复共轭上为零，而逆扭转特征在该处为 $-1$，因此特征值减 $1$ 对 $z'$ 的作用为 $-4X^2 z\ne0$。由 L204 和 L321，存在 $p\equiv1\bmod N\ell^\nu$、$B$ 在 $p$ 上、Frobenius $\sigma$，使 $2X^2z(\sigma)\ne0$。

由 `IsStickelbergerBound` 的第一个条件选 $a\equiv1\bmod N$、$(a,\ell)=1$，和整数 $b$ 使 $X=(a^e-1)(a^{e+1}-1)b$。因 $a\ge1$，自然数减法与送入 $O$ 后的减法一致。取 $J$ 为参数 $a$ 的 Jacobi 族，并在 $M=N\ell^\nu$ 级取 $y=J([1]_M)$。圆分核固定 $y$，$y$ 在 $p$ 之外是单位。故 L233 可用 $m=\ell^\nu$ 和局部见证 $r=0$ 应用到 $z,y$。代表 $u$ 的 Galois 元素将 $y$ 送到 $J([u]_M)$，其在 $B$ 的次数是 $\mathrm{floorDiff}\ a([u]_M)$。由此互反律为 $T\,2(a^e-1)z(\sigma)=0$，其中 $T$ 是 L337 的和式。L337 给 $T k=(a^{e+1}-1)X$ 于 $O/\ell^\nu O$。将互反式乘以 $k b$ 并代入 $X$ 的分解，得 $2X^2 z(\sigma)=0$，矛盾。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=378#L367)

### L387 exists_detecting_points_component

设 $m=v_\ell(X)+1$，反设任意 $m$ 个 Galois 元素都不能检测 $\mathrm{component}$ 中全部非零余循环。由 $\ell>N+e+3$，可取模 $\ell$ 的生成元，并用中国剩余定理选正整数 $a$ 将它提升且使 $a\equiv1\bmod N$。因为 $0<e<e+1<\ell-1$，$a^e-1$ 和 $a^{e+1}-1$ 在 $O$ 中都是单位。$2$ 与 $\varphi(N\ell)=\varphi(N)(\ell-1)$ 也都是单位，因为其各因子均与 $\ell$ 互素。选 $\ell$ 上方一处，用 L220 取惯性元素 $\gamma$，使 $\Upsilon_+(\gamma)=a^{e+1}$，其中 $\Upsilon_+=\mathrm{cyc}_\ell^{e+1}\psi$。特别地 $\Upsilon_+(\gamma)-1$ 可逆。 [Lean 源码 · 选单位与惯性元素](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=402#L389)

**有限的辅助素数。** 对有限素数集 $T$，记 $Y(T)$ 为取值于 $O/\ell^m O$、特征为 $\Upsilon_+$ 且在 $\mathrm{inertiaOff}(N,\ell,T)$ 上为零的余循环模。记 $Z=\{0\ne z\in\mathrm{component}:\ell z=0\}$。L196 和 L209 说明 $Z$ 与 $Y(\varnothing)$ 都有限，因为相应的系数模有限，且圆分核在其上平凡。对 $z\in Z$，其在复共轭上为零，特征值减 $1$ 作用为 $-2$，故 L204 说明任一圆分核均未包含在其零点子群中。对每一对 $(y,z)$，其中 $y\in Y(\varnothing)$ 且在模 $aN\ell^m$ 的圆分核上有某个非零取值，$z\in Z$，用 L321 选一个 $q\equiv1\bmod aN\ell^m$ 和 Frobenius $\sigma_q$，使 $y(\sigma_q)$ 与 $z(\sigma_q)$ 均非零。所选素数构成有限集 $Q$，并保留每对所对应的处与 Frobenius。 [Lean 源码 · 有限配对与 Chebotarev](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=413#L403) · [Lean 源码 · 汇集 $Q$](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=439#L435)

**扩大素数集。** 称一个有限集 $T$ 满足条件 $J$，若每个 $r\in T$ 均为 $1\bmod N\ell$，且每个被 $\ell$ 杀掉的 $y\in Y(T)$ 都属于 $Y(\varnothing)$。对 $r\equiv1\bmod N\ell$，在任意上方处取 Frobenius $\sigma_r$。对 $z\in Z$，若 $z(\sigma_r)=0$，则 $z$ 在 $r$ 上方所有分解群上为零。确实，这些处相互共轭，$\sigma_r$ 固定 $N\ell$ 次单位根，依 L196 及共轭公式 $z$ 在所有相应的共轭 Frobenius 上也为零。各惯性群固定 $N$ 次单位根且处在 $\ell$ 之外，故 $z$ 也杀掉它们。惯性与 Frobenius 生成分解群的稠密子群，而 $z$ 的零点子群闭，所以结论成立。

因此，若 $J(T)$ 且 $|T|\le m$，反设给出一个非零余循环 $x$ 在各 $\sigma_r$ 上为零。取它的最后一个非零 $\ell$ 幂倍数 $z$，可这样做是因为 $\ell^\nu x=0$。于是 $z\in Z$，且在 $T$ 上方所有分解群上为零。若另有 $q\equiv1\bmod N\ell$ 而 $z$ 在 $q$ 上方某分解群上非零，则 $q\notin T$，且 $J(T\cup\{q\})$ 成立。为证明后者，取一个被 $\ell$ 杀掉的 $y\in Y(T\cup\{q\})$。在 $q$ 上方任一处的 Frobenius 上，$z$ 均非零，否则上一段的结论会使它在 $q$ 上方所有分解群上为零。于是 $2(a^e-1)z$ 在这些 Frobenius 上也非零。用 L279，$y$ 在 $q$ 上方的惯性群上为零：在 $q$ 之外，若某处位于 $T$ 上方则 $z$ 杀该处分解群，否则属于 L279 的另一分支。结合 $y$ 原来的零条件，得 $y\in Y(T)$。再由 $J(T)$ 得 $y\in Y(\varnothing)$。 [Lean 源码 · Frobenius 检测与扩集](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=434#L414)

**下降归纳。** 对 $T=\varnothing$ 取上述 $z\in Z$，由 L204、L321 取
$p\equiv1\bmod(N\ell^m\prod_{q\in Q}q)$，以及 $B$ 上的 Frobenius $\tau$ 使 $z(\tau)\ne0$。扩大条件得 $J(\{p\})$。由 L64 以参数 $a,\gamma,p,Q$ 构造 $\kappa_S$，$S\subseteq Q$，并保留空集的特殊值等式。

从 $i=m$ 向下归纳，证明若 $S\subseteq Q$、$|S|\le i$ 且 $J(\{p\}\cup S)$，则 $\ell^i\kappa_S\in Y(\varnothing)$。起点是 $\ell^m$ 杀系数模。若结论在 $i+1$ 成立，取符合条件的 $S$。令 $y=\ell^{i+1}\kappa_S\in Y(\varnothing)$。若 $y\ne0$，则 $y(\gamma)=0$，且 $\Upsilon_+(\gamma)-1$ 是单位。由 L204，模 $aN\ell^m$ 圆分核上有 $y$ 的非零取值。由于 $|\{p\}\cup S|\le i+1\le m$，按上一段取 $w\in Z$ 在 $\{p\}\cup S$ 上方各分解群为零。利用 $(y,w)$ 对应的 $q\in Q$ 和 Frobenius $\sigma_q$，得到 $q\notin\{p\}\cup S$ 且 $J(\{p\}\cup S\cup\{q\})$，因为 $w(\sigma_q)\ne0$。L64 给 $q$ 上方惯性元素 $\rho$ 使 $\kappa_{S\cup\{q\}}(\rho)=\kappa_S(\sigma_q)$。对 $S\cup\{q\}$ 应用层 $i+1$ 的归纳假设，其 $\ell^{i+1}$ 倍在 $\rho$ 上为零，因 $q\equiv1\bmod N\ell$ 且所得余循环属于 $Y(\varnothing)$。这与 $y(\sigma_q)\ne0$ 矛盾。故 $y=0$，即 $\ell^i\kappa_S$ 被 $\ell$ 杀掉。它属于 $Y(\{p\}\cup S)$，再用 $J$ 的定义得到结论。 [Lean 源码 · 辅助素数 $p$ 与下降](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=449#L435)

取 $i=0,S=\varnothing$，得 $\kappa_\varnothing\in Y(\varnothing)$。它杀掉 $B$ 处的惯性，因为 $p\equiv1\bmod N\ell$。L64 的空集等式说明 $\Upsilon_+(\gamma)-1$ 杀掉 L337 的和式，故该和式在 $O/\ell^m O$ 中为零。由 L337 得 $\ell^m\mid (a^{e+1}-1)X$ 于 $O$，可消去单位 $a^{e+1}-1$。写 $X=\ell^{m-1}X'$，其中 $X'$ 与 $\ell$ 互素。由 $O$ 为特征零整环可消去 $\ell^{m-1}$，得 $\ell\mid X'$ 于 $O$。$X'$ 在 $O$ 中是单位，因此 $\ell$ 也是单位。于是 $Z$ 的元素既被 $\ell$ 杀掉又非零，矛盾。原反设不成立，故存在所求的 $m$ 个检测点。 [Lean 源码 · 整除矛盾](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=452#L449)

[Lean 源码](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=452#L387)
