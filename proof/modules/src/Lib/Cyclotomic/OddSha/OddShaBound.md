# CM 域上奇部分的长度界

文中以单坐标识别秩一的 Tate 扭转模与 $O/\ell^nO$。记 $\varphi$ 为欧拉函数，$h_K$ 为数域 $K$ 的类数。

### L19 exists_detecting_points_cocycles

**取点与计数。** 设 $N\ge1$，$E\subseteq\mathbb Q(\mu_N)$，$\ell$ 为素数。置 $M=N\ell^2$、$K=\mathbb Q(\mu_M)$。因 $M>2$，$K$ 是全复域。由 $E\subseteq\mathbb Q(\mu_N)\subseteq K$，包含映射 $j:G_K\to G_E$ 的像是模 $M$ 圆分特征 $f$ 在 $G_E$ 上的核。取 $S_K$ 为 $K$ 中 $\ell$ 上方的处集。在 $S_K$ 各处为 $M$ 次幂的有限 idèle 子群具有有限非零指数 $I$。对 $K,S_K,M$ 应用同态检测引理，得到点 $b_i\in G_K$ 和整数 $m_i\ge2$，满足 $\prod_i m_i\mid h_K I$。这些点检测所有被 $M$ 消去且在 $S_K$ 外非分歧的局部常值同态。取 $s$ 为所有 $j(b_i)$ 加上 $f$ 各像值的一个原像。给像之外的单位类任选默认值，故总点数至多 $\varphi(M)+\#\{i\}$。 [Lean 源码 · 取点](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=33#L23) · [伊代尔子群指数界](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l44-index_pow_at_places_le) · [同态检测引理](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l213-exists_detecting_points_hom)

设 $d=[K:\mathbb Q]=\varphi(M)\le M$。分歧指数与剩余次数的乘积在 $\ell$ 上方诸素理想处求和等于 $d$，且每项至少为 $1$，故 $|S_K|\le d$。圆分判别式公式给 $|\operatorname{disc}(K)|\le M^d$。应用类数界 $(2^d|\operatorname{disc}(K)|)^{d+1}$ 与指数界 $M^{2|S_K|+d}$，再用 $M\le2^M$，得到

$$
2^{\#\{i\}}\le\prod_i m_i\le h_K I
\le (2^{M+M^2})^{M+1}\,2^{3M^2}
=2^{M^3+5M^2+M}.
$$

因此 $|s|\le M^3+5M^2+2M\le M^4$，最后一步用 $M\ge3$，从而 $M^3-M^2-5M-2\ge 2M^2-5M-2\ge M-2$。若 $N\le y,\ell\le y^2$，则 $M\le y^5$，故 $|s|\le y^{20}$。 [Lean 源码 · 点数界](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=47#L34) · [类数界](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FClassNumberBound.lean#l10-classnumber_le)

**检测余循环。** 固定系数与扭转，设 Selmer 余循环 $z$ 在 $s$ 上为零。对满足 $\ell^k z=0$ 的 $z$ 按 $k$ 归纳，可从 $k=n$ 应用结果。$k=0$ 直接给 $z=0$。若 $\ell^{k+1}z=0$，则 $Mz$ 仍满足 Selmer 条件且在 $s$ 上为零，并被 $\ell^k$ 杀掉，因为 $\ell\mid M$。归纳假设给 $Mz=0$。对 $u\in G_K$，模 $M$ 的圆分特征为 $1$，所以 L196 取平凡 Dirichlet 特征后说明 $j(u)$ 的 Tate 扭转作用在 $z$ 的值上平凡。由余循环等式，$z(j(u)g)=z(j(u))+z(g)$。特别地 $z\circ j$ 是局部常值同态。若 $K$ 的一处在 $\ell$ 外，其下方的 $E$ 处也在 $\ell$ 外，$G_K$ 的惯性群映入 $G_E$ 对应的惯性群。由 Selmer 条件，$z\circ j$ 在这些惯性群上为零。它又被 $M$ 消去且在 $b_i$ 上全为零，由同态检测引理得到 $z\circ j=0$。任取 $g\in G_E$，令 $c\in s$ 为 $f(g)$ 的选定原像，则 $gc^{-1}=j(u)$ 对某个 $u\in G_K$，故 $z(g)=z(j(u))+z(c)=0$。 [Lean 源码 · 按 $\ell$ 幂归纳](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=57#L48) · [扭转作用为恒等](/proof/notes?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean#l196-cycpowdirichlet_smul_eq_self)

[Lean 源码](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=57#L19)

### L69 exists_length_shaOdd_le

**构造共同上界。** 设 $N\ge1$ 且 CM 域 $E\subseteq\mathbb Q(\mu_N)$。要找一个 $1\le X\le 2^{4(N+t+3)^{27}}h_E$，使所有素数 $\ell$、所有 $0\le e<t$ 及所有 $n$ 的 $\mathrm{shaOdd}(\ell,E,O,e,n)$ 长度至多为 $v_O(X)$。系数环 $O$ 是 $\mathbb Z_\ell$ 上的特征零离散赋值环，各 $O/\ell^mO$ 有限，且含有阶为 $(\mathbb Z/N\mathbb Z)^\times$ 的指数的本原单位根。令 $y=N+t+3$。对 $0<e<t$，取 $X_e>0$，满足 $X_e\le2^{(N+e+3)^6}$ 和 $\mathrm{IsStickelbergerBound}(N,e,X_e)$。定义

$$
Y_e=4\varphi(N)\cdot 4X_e^2,\qquad
X=\left(\prod_{0<e<t} Y_e\right)^{y^{20}}h_E.
$$

各因子与类数均为正，空积为 $1$。有 $X_e\le2^{y^6}$，并且 $16\varphi(N)\le16y\le2^{y+4}\le2^{2y^6}$，因为 $y\ge4$。故 $Y_e\le2^{4y^6}$，而因子数至多 $y$。升至 $y^{20}$ 次方再乘 $h_E$，给 $X\le 2^{4y^{27}}h_E$。 [Stickelberger 整数的存在性](/proof/notes?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean#l70-exists_isstickelbergerbound) · [Lean 源码 · 整数上界](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=79#L73)

**零扭转。** 当 $e=0$，Tate 扭转的作用平凡，所以余循环是同态。$\mathrm{shaOdd}$ 的局部零条件使它在 $\ell$ 上方的惯性上为零，Selmer 非分歧条件给其余处的惯性零值。对全复域 $E$ 用 `exists_detecting_points_hom` 取空处集与 $m=0$，此时指数为 $1$，每个同态都满足 $0z=0$。取其检测点及消去相应取值的整数 $m_i$，则 $\prod_i m_i\mid h_E$。由 `length_le_of_detecting_points`，逐点取值给单射，从而模长至多 $v_O(\prod_i m_i)\le v_O(h_E)\le v_O(X)$。 [Lean 源码 · 零扭转](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=85#L80) · [取值点数与长度](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l150-length_le_of_detecting_points)

**正扭转的特征分解。** 固定 $0<e<t$，记 $c$ 为复共轭，$\iota:G_E\hookrightarrow G_{\mathbb Q}$ 为限制标量所得的闭嵌入，$K_N$ 为模 $N$ 圆分核。$K_N$ 包含于 $\iota(G_E)$。选模 $N$ 圆分特征的提升 $s(u)$，令 $s(1)=1$，这可将任意一组提升同除以原来的 $s(1)$ 实现。记 $\beta(g)=cgc^{-1}g^{-1}$。因圆分特征的像交换，$u\beta(g)u^{-1}$ 在 $K_N$ 中，定义 $b(u,g)\in G_E$ 为它沿 $\iota$ 的唯一提升。它的 $\ell$-进圆分特征是 $1$。于是对 $x\in\mathrm{shaOdd}$ 有 $x(b(u,g)k)=x(b(u,g))+x(k)$。定义

$$
\Upsilon_\psi=\mathrm{cyc}_\ell^e\psi,\qquad
T_\psi(u,g)=\Upsilon_\psi(u)x(b(u,g)),\qquad
z_\psi(g)=\sum_{u\in(\mathbb Z/N\mathbb Z)^\times}T_\psi(s(u),g).
$$

$b(u,\cdot)$ 连续，因为在闭嵌入 $\iota$ 后是连续的群运算。因此 $z_\psi$ 局部常值。对 $v\in K_N$ 考察 $vu$ 与 $u$。$b(vu,g)$ 是 $b(u,g)$ 在 $G_E$ 中按 $v$ 的提升所作的共轭；$b(u,g)$ 的圆分特征为 $1$，所以余循环共轭公式使 $x$ 的值乘以 $v$ 的逆 Tate 标量 $\mathrm{cyc}_\ell(v)^{-e}$。这与 $\Upsilon_\psi(v)=\mathrm{cyc}_\ell(v)^e$ 抵消，故 $T_\psi(vu,g)=T_\psi(u,g)$。由 $\beta(gh)=\beta(g)g\beta(h)g^{-1}$ 得 $b(u,gh)=b(u,g)b(ug,h)$，从而
$T_\psi(u,gh)=T_\psi(u,g)+\Upsilon_\psi(g)^{-1}T_\psi(ug,h)$。
右乘 $g$ 置换模 $N$ 圆分商的各类。求和得 $z_\psi(gh)=z_\psi(g)+\Upsilon_\psi(g)^{-1}z_\psi(h)$。 [Lean 源码 · 构造与余循环等式](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=105#L86)

由于 $\beta(c)=1$，$z_\psi(c)=0$。其余待验零条件都取 $g\in K_N$。记 $w_u$ 为 $ugu^{-1}$ 在 $G_E$ 的提升，则 $b(u,g)w_u=w_{uc}$。若 $g$ 是 $\ell$ 之外的惯性元素，$w_u$ 在共轭处的惯性内，而其下方的 $E$ 处仍在 $\ell$ 之外。若 $g$ 在 $\ell$ 上方的分解群内且圆分特征为 $1$，则 $w_u$ 满足 $E$ 上同样的条件。第一种情形应用 Selmer 的非分歧条件，第二种应用正扭转的 $\mathrm{shaLocalSet}$。这样 $x(w_u)=0$ 对所有 $u$ 成立，给出 $x(b(u,g))=x(w_{uc})-x(w_u)=0$。所以 $z_\psi\in\mathrm{component}(\ell,e,\psi,n)$。 [Lean 源码 · 局部零条件](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=112#L106) · [原模的局部条件](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l91-shalocalset "从这组定义或引理的第一条中文小节开始")

若所有 $\Upsilon_\psi(c)=-1$ 的 $z_\psi$ 为零，则每个 $z_\psi$ 在 $\iota(g)$ 和 $\iota(\mathrm{conjGal}(g))$ 上有同值。奇特征的项由假设为零。其余特征在 $c$ 为 $1$，因为 $c^2=1$ 且 $O$ 是整环，这一分支用余循环律和 $z_\psi(c)=0$。另一方面，由足够的单位根可用 `sum_characters_eq`。对 $\psi$ 求和，除 $u=1$ 外各权重的和为零。在 $u=1$ 处，$b(1,\iota(g))g=\mathrm{conjGal}(g)$，所以

$$
\sum_\psi z_\psi(\iota(g))
=\varphi(N)\big(x(\mathrm{conjGal}(g))-x(g)\big).
$$

比较 $g$ 与 $\mathrm{conjGal}(g)$ 两次等式，使用该共轭是对合以及 $x(\mathrm{conjGal}(g))=-x(g)$，得 $4\varphi(N)x=0$。这也给全体 $x$ 的统一消去数 $Y_e$。确实，L367 使 $4X_e^2$ 杀掉每个奇 $z_\psi$，而分解 $x\mapsto z_\psi$ 线性。再对 $4X_e^2x$ 使用刚才的结论。 [Lean 源码 · 字符正交性与消去](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=125#L113) · [圆分分量消去数](/proof/notes?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean#l367-nsmul_component_eq_zero)

**点数与长度。** 若 $\ell\le y^2$，用 L19 取至多 $y^{20}$ 个检测点，因为 $\mathrm{shaOdd}$ 是其中 Selmer 模的子模。若 $\ell>y^2$，则 $\ell>N+e+3$。由圆分分量的检测定理，对每个满足 $\Upsilon_\psi(c)=-1$ 的分量 $z_\psi$ 取 $v_\ell(X_e)+1$ 个检测点 $\gamma_{\psi,i}$。在 $G_E$ 中取 $b(s(u),\gamma_{\psi,i})$，遍历所有 $u$、上述 $\psi$ 与指标 $i$。若 $x$ 在这些点为零，则这些分量都在相应检测点为零，因而全为零。于是 $4\varphi(N)x=0$。又有 $\ell^n x=0$，且 $4\varphi(N)\le4N<y^2<\ell$，所以两整数互素，得到 $x=0$。模 $N$ 的单位和 Dirichlet 特征各有 $\varphi(N)\le y$ 个。由 $X_e\le2^{y^6}\le\ell^{y^6}$，有 $v_\ell(X_e)+1\le y^6+1\le y^{18}$。故此分支也只需至多 $y^{20}$ 个检测点。

两种情形下，每个点的取值都被 $Y_e$ 杀掉。用 `length_le_of_detecting_points` 再用点数界，得模长至多 $v_O(Y_e^{y^{20}})$。由于 $0<e<t$，$Y_e^{y^{20}}\mid X$，所以此模长也至多 $v_O(X)$，完成对所有 $e<t$ 与所有 $\ell,n,O$ 的统一估计。 [Lean 源码 · 点数及长度估计](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=134#L121) · [圆分分量的检测点](/proof/notes?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean#l387-exists_detecting_points_component)

[Lean 源码](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=134#L69)
