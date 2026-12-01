# 在辅助层把局部迹关系转成投影分母界

设 $N_x(g)=a(g)R_x(g)$ 为特征系统 $x$ 的归一化 Galois 表示，$O$ 为 $\ell$ 进整数环。辅助层由位点族 $Q$ 给出。各位点的算子保持该层的整形式，并与对角的 Hecke 作用交换。

### L44 BaseLevel.weightedSum_ext

设 $\rho$ 是局部有限群 $\Gamma$ 的作用，$c:\Gamma\to\mathbb Z/\ell^\nu\mathbb Z$ 是角色。在特征系统 $x$ 的向量 $y$ 上，检验以 $g(v)=f(v-k)-if(v)$ 加权所得的算子等式。两边对 $f$ 线性，可取复角色基中的 $f=\psi$。此时加权和有因子 $\psi(-k)-i$。因子为零时两边都为零。否则，左乘重排群和知加权后的向量按 $\psi^{-1}\circ c$ 变换，且局部算子保持特征系统 $x$。因为 $\psi^{-1}(k)=\psi(-k)$，该向量非零时恰可使用给定的等式。再用特征系统张成层空间，得算子等式。 [角色加权群和的左乘公式](/proof/notes?file=src%2FNew%2FPatching%2FOnePrime.lean#l64-mul_weightedsum) · [Lean 源码 · 逐特征系统、逐加法角色检验](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=59#L40)

### L66 BaseLevel.charpoly_mem_heckeAlgebra

先取未扭转的 $R_x$。在层外的通常 Frobenius 处，每个 Hecke 多项式系数作为 $x$ 的函数，都由某个保持整格的球形算子实现。沿趋近给定 $g$ 的 Frobenius 取极限，附着性使这些系数同时收敛到 $\operatorname{charpoly}(R_x(g))$ 的系数。Hecke 代数在特征系统的函数空间中是闭的，故极限仍在其中。再乘整标量 $a(g)^{\#n-i}$，便得到 $\operatorname{charpoly}(N_x(g))$ 的第 $i$ 个系数。次数以上的系数为零。 [Lean 源码 · 逼近、闭性与标量扭转](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=77#L63) · [Hecke 代数的闭性](/proof/notes?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FHeckeAlgebra.lean#l80-baselevelisclosed_heckealgebra)

### L81 BaseLevel.traceElem

给定 $P(X)=\sum_k p_kX^k$，迹函数 $x\mapsto\operatorname{tr}(P(N_x(h))N_x(g))$ 等于 $\sum_k p_k\operatorname{tr}N_x(h^kg)$。每个迹是特征多项式次高次系数的相反数，所以上一条及 Hecke 代数对线性组合的封闭性给出这个迹算子。 [Lean 源码 · 按多项式展开迹](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=85#L79)

### L96 BaseLevel.exists_tie

固定辅助位点 $j$，记其剩余域大小为 $q$，几何 Frobenius 为 $\phi$，温和惯性生成元为 $\tau$。写 $m=\ell^\nu$，在使 $m=0$ 的环中检验同余。设在旧层上，凡 Hecke 元素 $T$ 非零的系统，归一化多项式都有从 $1$ 到 $q^{t-1}$ 的根串，剩余因子整除给定的 $e$，且 $t>0$。记 $\Gamma_j$ 为此处有限一般线性群，$M_j$ 为它的全群和。要构造保持整格的局部算子 $F_j$，使其群作用差和惯性迹分别满足下面的一阶关系。 [Lean 源码 · 单位点关系的假设和结论](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=103#L91)

**把整 Hecke 算子施到直线角色加权和。** 用局部 Artin 对应取实现 $\tau$ 的单位及实现 $\phi$ 的均匀化元 $\varpi$。取直线稳定子 $H$ 和对数角色 $b$，其转移由行列式决定。令

$$
p(X)=(X-q^{t-1})e(X),\qquad G(X)=p(a(\phi)X).
$$

先作 $H$ 上按 $b$ 的加权和，再作用 $G(U)$，其中 $U$ 是 $\operatorname{diag}(\varpi,1,\ldots,1)$ 的 pro-Iwahori Hecke 算子。因为 $b$ 在 pro-Iwahori 上平凡，加权和落在它的固定空间。局部整算子引理使所得 $B(f)$ 仍为整算子，并保持右乘 $H$ 对权的平移规律。取常数权时 $B(1)$ 被 $H$ 固定，副本上的 Higman 平均提供局部所需的倍数 $c$。 [Lean 源码 · 加权、pro-Iwahori 固定性与整算子](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=131#L104) · [直线角色及其转移](/proof/notes?file=src%2FNew%2FPatching%2FOnePrime.lean#l15-exists_line_stabilizer_log) · [Hecke 作用保整](/proof/notes?file=src%2FLib%2FLocalGL%2FTaylorWiles%2FAuxPlaceOperators.lean#l73-baselevelexists_localops_aeval_hecke)

**用根串处理加权和的余项。** 在抽象一阶引理中令左算子为 $T\mathcal N$，其中 $\mathcal N$ 是全辅助层群的和。它在右乘局部群时不变。为证 $T\mathcal N B(1)=0$，注意其像在旧层中，只支持在 $T(x)\ne0$ 的系统。对此类系统，每个旧层本征形式与 $B(1)$ 的像正交，因为根串引理在 pro-Iwahori 固定向量上给 $G(U)$ 像的正交性。把群和移到配对对侧，旧层本征形式被各群元固定，正交性因而延续到 $T\mathcal N B(1)$。旧层谱分解于是给出所需为零。一阶引理的第一部分现在构造 $F_j$，使 $cF_j(\rho_j(g)-1)$ 模 $m$ 等于 $M_j Z_g$，且 $T\mathcal N Z_g=0$。 [Lean 源码 · 根串给旧层上的正交消去](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=151#L132) · [酉球形表示的根串正交性](/proof/notes?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean#l79-chain_lemma) · [抽象一阶算子](/proof/notes?file=src%2FNew%2FPatching%2FOnePrime.lean#l81-one_prime_first_order)

**核对两个加权迹关系。** 写 $P_g(f)=\operatorname{tr}(f(N_x(\phi))N_x(g))$，$r_g(f)=P_{\tau g}(f)-P_g(f)$，视为特征系统函数。在转移角色的加权空间上，局部相容把 $\tau$ 送成 $\rho_j(\gamma)$ 对应的标量，归一化角色在 $\tau$ 上为 $1$。按角色逐个检验，得到转移加权后的 $r_g(f)$ 等于 $(\rho_j(\gamma)-1)$ 乘同样转移加权后的 $P_g(f)$。取常数权和 $f=1$，全群和乘 $\rho_j(\gamma)-1$ 为零，所以 $M_jr_g(1)=0$。 [Lean 源码 · 转移角色下惯性与有限群元一致](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=167#L152) · [抛物型的惯性相容](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTypeFrobenius.lean#l26-galrep_of_parahoric_type)

对直线角色的权差 $f(\,\cdot-n!)-f$，只留下在 $n!$ 上非平凡的角色。在这些抛物型空间，局部 Frobenius–Hecke 相容把 $G(U)$ 在加权本征形式上的作用读成迹式中的 $p(N_x(\phi))$。由此，$B$ 加权的 $r_g(1)$ 等于直线角色加权的 $r_g(p)$。两个关系正是抽象一阶引理的输入。因此乘 $2n!$ 后，$F_jr_g(1)$ 模 $m$ 等于 $M_jP_g(p)$。又因 $q\equiv1\pmod m$，在商环中 $p(X)=(X-1)e(X)$，得到所需的 Frobenius 迹。 [Lean 源码 · 用非平凡抛物型核对第二个关系并约化 $q$](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=178#L167) · [Frobenius 与抛物层 Hecke 算子](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTypeFrobenius.lean#l50-hecke_eq_frob_on_parahoriceigenspace)

[Lean 源码](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=178#L96)

### L190 BaseLevel.exists_diagOp_mem_ellIntegralForms

取旧层形式 $l,y$，设 $y$ 支撑在 $\mathcal X$ 内，且在 $p(b(x))\ne0$ 的系统上与 $l$ 一致，又有自然数 $d$ 使 $dl$ 整。要构造共同的对角算子 $s$，在所选系统 $\pi$ 上满足 $v_\ell(m s(\pi))\le\gamma$，并使 $dc\,s(y)$ 整。 [Lean 源码 · 所需同余和分母界](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=201#L185)

**构造迹理想并筛到所需的系统。** 在 Hecke 代数上添变量 $X_j$，令理想由 $\ell^\nu$ 倍的迹和各个惯性迹减去 $X_j$ 倍的相应 Frobenius 迹生成。迹函数与特征多项式系数已在 Hecke 代数，故这个理想满足 Ribet 引理的假设。它给出多项式 $f$，满足 $bf$ 属于此理想。在 $\mathcal X$ 上，$b=0$ 且 $f$ 的每个真整除 $X^o=\prod_jX_j$ 的单项式系数为零。顶系数 $f_o(\pi)$ 带有给定赋值界。对每个可用 Hecke 元素 $u_x$ 使 $u_x(x)=0$ 且 $|u_x(\pi)|_\ell\ge1$ 的系统 $x$，选一个这样的 $u_x$。令

$$
A=\prod_x u_x,\qquad T=A p(b),\qquad P=c^2 T,\qquad k=|J|+1.
$$

$T(x)\ne0$ 时正好可以对旧层系统应用题设根串条件。定义 $s=A^k f_o$。在 $\pi$ 的 $A$ 因子范数至少为 $1$，乘这些因子不会增大赋值，所以 $s$ 保住所需的预算。 [Lean 源码 · 迹理想、筛选乘积和顶系数](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=223#L202) · [Ribet 元素的系数条件](/proof/notes?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean#l75-isribetelement)

**用 $l$ 构造检测整性的商模。** 设 $\mathcal E$ 为保整算子环，用 $U\mapsto Ul$ 取像。将 $\mathcal E$ 除以这个映射下 $\ell^\nu\mathcal E l$ 的原像，成为 $\mathcal E$ 模 $B$。左乘作用 $\sigma$ 在这里杀掉 $\ell^\nu$。令 $z$ 是全辅助层 Higman 算子 $\Psi$ 的类，$\mathcal N$ 是全群和。由 $l$ 被全群固定和 Higman 平均，有 $\mathcal N\Psi l=cl$。若 Hecke 元素 $r$ 是 $T$ 的倍数，则 $r(l)=r(y)$，因为 $l,y$ 在 $p(b)\ne0$ 的系统上一致。因此

$$
\sigma(r)\sigma(\mathcal N)z=0
\quad\Longleftrightarrow\quad
\exists V\in\mathcal E,\quad \ell^\nu V l=c\,r(y).
$$

此处 Hecke 元素在两边均按相应对角算子作用。 [Lean 源码 · 商模和零元判据](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=237#L220)

**按系数组装局部算子。** 对每个 $j$ 用单点引理取 $F_j$，记 $M_j$ 为该处全群和。不同位点的算子交换。对指数向量 $e$，令 $\Theta_e$ 是各位点对应算子的乘积后取 $\sigma$，按 $e_j=0,1$ 分别用 $F_j,M_j$，其他取零。则 $\Theta_o=\sigma(\mathcal N)$。若 $F_j t=M_j r$ 且 $M_jt=0$ 在商环中成立，这些定义给 $\Theta_e t=\Theta_{e+\mathbf e_j}r$。此处及下文省略商模上标量和算子的 $\sigma$ 记号。 [Lean 源码 · 不同位点交换及位点指数递推](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=263#L238) · [单点算子的构造](#l96-baselevelexists_tie)

**消去低次项。** 要证若 $n+\deg e\ge k$ 且 $\Theta_o T v=0$，则 $P^n\Theta_e v=0$。$n=0$ 时，由 $\deg e\ge k>|J|$ 得 $\Theta_e=0$。从 $n$ 到 $n+1$，令 $W=P^n\Theta_e c$。若 $e_j=0$，单点群作用差给 $W(\rho_j(g)-1)=P^n\Theta_{e+\mathbf e_j}Z_g$，且 $\Theta_o T Z_g=0$。指数增加一，故归纳假设使右侧为零。若 $e_j=1$，该处群和右乘作用差为零。若 $e_j>1$，该项本已为零。因此 $W$ 右乘任意群元不变。在 Higman 平均式左乘 $W$ 得 $Wc=W\Psi\Theta_o$。作用于 $Tv$，由 $P=c^2T$ 得 $P^{n+1}\Theta_e v=0$。 [Lean 源码 · 消去条件的归纳和 Higman 平均](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=279#L264)

**只留下顶系数。** 定义 $\mathcal L(\sum_e f_eX^e)=\sum_e\Theta_e\sigma(f_e)$，并记 $\kappa=2n!$，其中 $n$ 为目标秩。迹理想的生成元乘任意带系数单项式后都被 $\kappa\mathcal L$ 消去。对于 $\ell^\nu$ 倍的迹，由商模定义即得。对于惯性与 Frobenius 的差，使用单点迹关系与位点指数递推；Hecke 系数与各局部算子交换。因此 $\kappa\mathcal L$ 消去整个迹理想。令 $C_0=(p(0)c^2)^k$。由多项式常数项得 $P^k-C_0 A^k=bv_0$。模数整除条件给 $w\kappa C_0=\ell^\nu$。将消去式用于 $v_0bf$ 并乘 $w$，得 $w\kappa P^k\mathcal L(f)=0$，因为 $w\kappa C_0 A^k\mathcal L(f)$ 已被模数杀掉。 [Lean 源码 · 迹理想的消去和模数的整除](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=291#L280) · [Lean 源码 · 取差的因子 $b$](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=223#L216)

在 $z$ 上求值。对 $e<o$，$f_e$ 在 $\mathcal X$ 上为零，故 $Tf_e(y)=0$。商模判据给 $\Theta_o T\sigma(f_e)z=0$，消去归纳给 $P^k\Theta_e\sigma(f_e)z=0$。若 $e$ 不逐坐标小于等于 $o$，则 $\Theta_e$ 本身为零。于是只剩 $\Theta_o$ 的项，商模判据给 $\ell^\nu Vl=cw\kappa P^k f_o(y)$。在 $y$ 的支撑上 $b=0$，所以 $P^kf_o(y)=C_0 A^k f_o(y)=C_0s(y)$，右边成为 $\ell^\nu c\,s(y)$。在原形式空间约去非零模数，得 $Vl=c\,s(y)$。因为 $V$ 保整且 $dl$ 整，故 $dc\,s(y)$ 整。 [Lean 源码 · 顶系数与整性恢复](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=304#L292)

[Lean 源码](/?file=src%2FNew%2FPatching%2FOnePrimeTie.lean&view=source&end=304#L190)
