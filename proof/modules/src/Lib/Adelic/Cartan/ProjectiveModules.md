# 有限群作用下的 Higman 判据与乘法不变量

令 $R$ 为交换环，$G$ 为带拓扑的群，$A$ 为带连续 $G$ 作用的离散 $R$ 模。记 $\rho_A$ 为该作用，$\ell$ 为素数。

### L24 DiscreteModule.IsHigmanProjective

对有限指数子群 $Q\le G$，在每个左陪集选定代表 $g$。若存在加法自同态 $\tau$ 使得 $\sum_{gQ\in G/Q}\rho_A(g)\tau\rho_A(g^{-1})=1_A$，就称 $A$ 相对于 $Q$ 满足 Higman 条件。这里 $1_A$ 是恒等映射。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source#L24)

### L27 DiscreteModule.TrivialOn

子群 $Q$ 平凡作用是指对每个 $g\in Q$、$a\in A$，都有 $\rho_A(g)a=a$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source#L27)

### L31 DiscreteModule.FiniteKilledFixedInj

给定自然数 $n,m$ 与 $z\in G$，这个条件要求 $A$ 有限、$nA=0$、$Q$ 平凡作用，且自同态 $\rho_A(z)-m1_A$ 为单射。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source#L31)

### L37 DiscreteModule.permModule

若离散群 $\Delta$ 作用于有限集 $Y$，把函数空间 $A^Y$ 作成 $G\times\Delta$ 模，定义

$$
((g,\delta)f)(y)=\rho_A(g)f(\delta^{-1}y).
$$

逐点作用和置换变量彼此可交换。连续性可逐坐标检验，因为 $Y$ 有限、$\Delta$ 离散且 $A$ 的作用连续。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=38#L37)

### L43 DiscreteModule.FiniteKilledFixedInj.of_isShortExact

设 $0\to A\xrightarrow{\iota}B\xrightarrow{\pi}M\to0$ 为短正合序列，且 $B$ 满足上述四项条件。有限性、$n$ 零化和 $Q$ 平凡作用分别通过 $\iota$ 与 $\pi$ 传给子模和商模。令 $T=\rho(z)-m1$。在子模上，$T_Aa=0$ 蕴含 $T_B\iota(a)=0$，两次利用单射得 $a=0$。在商模上，有限性使 $T_B$ 的单射性等价于满射性。由于 $\pi T_B=T_M\pi$ 且 $\pi$ 满射，$T_M$ 也满射，继而由 $M$ 有限得 $T_M$ 单射。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=48#L43)

### L52 DiscreteModule.FiniteKilledFixedInj.isHigmanProjective_of_coprime

令 $d=[G:Q]$，假设 $\gcd(d,n)=1$。取整数 $a,b$ 使 $an+bd=1$。令 $\tau=b1_A$，它与每个 $\rho_A(g)$ 可交换。Higman 条件中的和为 $bd\,1_A=1_A$，最后一步用 $nA=0$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=54#L52)

### L59 DiscreteModule.devissage_induction

设 $n=\ell^j$、$P\triangleleft G$，且每个 $g\in P$ 的某个 $\ell$ 幂次方属于 $Q$。设性质 $p$ 对满足四项条件的模定义，已知它对被 $\ell$ 零化且由 $P$ 平凡作用的相应模成立，并且在题设的短正合序列中可由两端传到中项。

对有限模 $B$ 的长度归纳。$B=0$ 时直接用已知情形。若 $B\ne0$，则其加法群为非平凡有限 $\ell$ 群。$P$ 在 $B$ 上的像也是有限 $\ell$ 群，因为每个像元素有 $\ell$ 幂阶，若群阶有另一个素因子，Cauchy 定理便给出该素数阶的元素。轨道计数给 $\#B^P\equiv\#B\equiv0\pmod\ell$。再由 Cauchy 定理，$B^P$ 中有阶 $\ell$ 的元素。因此 $W=B^P\cap\ker(\ell1_B)$ 非零。$P$ 正规保证 $B^P$ 在 $G$ 下稳定，故 $W$ 是 $G$ 子模。

在 $0\to W\to B\to B/W\to0$ 中，两端继承中项的四项条件。$W$ 另外被 $\ell$ 零化且由 $P$ 平凡作用，故已有 $p(W)$。商模长度严格小于 $B$ 的长度，故由归纳得 $p(B/W)$，再由短正合的假设得 $p(B)$。 [短正合序列的两端继承条件](#l43-discretemodulefinitekilledfixedinjof_isshortexact)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=71#L59)

### L79 DiscreteModule.exists_open_sylow

设 $G$ 为紧拓扑群，$U$ 为开正规子群。$G/U$ 离散且紧，因而有限。取其中一个 Sylow $\ell$ 子群并取其在 $G$ 中的逆像 $P$。$P$ 开且包含 $U$，指数等于该 Sylow 子群的指数，和 $\ell$ 互素。每个 $g\in P$ 在商群中的像有 $\ell$ 幂阶，故存在 $k$ 使 $g^{\ell^k}\in U$。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=82#L79)

### L88 DiscreteModule.exists_permModule_isHigmanProjective

设 $z$ 模 $U$ 居中，在 $\Gamma=G/U$ 中记其像为 $\bar z$。写 $\operatorname{ord}(\bar z)=\ell^j d$，其中 $\ell\nmid d$。令 $S=\langle\bar z^{\ell^j}\rangle$。这是阶为 $d$ 的中心子群。对满足四项条件的 $A$，其中 $n=\ell,Q=U,m=1$，以及任意有限 $\Gamma/S$ 集 $Y$，让 $B=A^Y$ 通过 $G\to\Gamma\to\Gamma/S$ 置换变量，同时由 $G$ 作用于取值。$B$ 有限、被 $\ell$ 零化，且 $U$ 平凡作用。

在特征 $\ell$ 的加法模上，

$$
(\rho_A(z)-1)^{\ell^j}=\rho_A(z^{\ell^j})-1.
$$

若 $\rho_B(z)f=f$，则 $\rho_B(z^{\ell^j})f=f$。$z^{\ell^j}$ 在 $Y$ 上平凡作用，所以逐点得到 $(\rho_A(z)-1)^{\ell^j}f(y)=0$。由 $\rho_A(z)-1$ 的单射性，$f=0$。

若 $a:Y\to\mathbb F_\ell$ 满足对每个 $y$ 都有 $\sum_{\delta\in\Gamma/S}a(\delta^{-1}y)=1$，令 $(\tau f)(y)=d^{-1}a(y)f(y)$，其中 $d^{-1}$ 在 $\mathbb F_\ell$ 中取值。对 $G/U$ 的代表元作共轭求和时，取值上的 $G$ 作用相消。每个 $\delta\in\Gamma/S$ 出现 $d$ 次，故所得映射在每个 $y$ 上是乘以 $\sum_\delta a(\delta^{-1}y)=1$。这正是 $B$ 相对于 $U$ 的 Higman 条件。 [Higman 条件](#l24-discretemoduleishigmanprojective)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=108#L88)

### L113 DiscreteModule.eq_one_of_prod_quotient

设 $\Delta$ 有限，$X$ 为带不动点 $x$ 的有限 $\Delta$ 集。设 $f$ 取非负有理数值，空集的值为 $1$，且删去任意一条轨道时，$f$ 分解为补集的值与该点稳定子所给标准陪集空间的值的乘积。又设每个 $K\le\Delta$ 都满足 $f(X\times\Delta/K)=1$。要证明 $f(\Delta/K)=1$。

按子群的严格包含关系归纳。投影 $X\times\Delta/K\to\Delta/K$ 表明每条轨道在第二坐标归一成 $K$ 之后，它的稳定子包含于 $K$。逐条删去轨道，严格小于 $K$ 的稳定子贡献 $1$，其余每条轨道贡献 $f(\Delta/K)$。点 $(x,K)$ 的稳定子正是 $K$，故这样的轨道至少有一条。于是 $1=f(X\times\Delta/K)=f(\Delta/K)^r$，其中 $r\ge1$。取非负实数中的根，结论成立。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=125#L113)

### L134 DiscreteModule.IsMultiplicative.eq_one_of_isHigmanProjective

仍设 $G$ 紧、$U$ 开且正规，$z$ 模 $U$ 居中。设 $\varphi$ 定义在有限、被 $\ell$ 零化、由 $U$ 平凡作用且 $\rho(z)-1$ 单射的模上。假定 $\varphi$ 在短正合序列中乘法相容，并在满足相对于 $U$ 的 Higman 条件时取值 $1$。零模满足 Higman 条件，故取值为 $1$。将一个模同构放到以零模为核的短正合序列中可知 $\varphi$ 在模同构下不变。

取上一构造的商群 $\Delta=(G/U)/S$。对有限 $\Delta$ 集 $Y$，令 $f(Y)=\varphi(A^Y)$。上一构造保证这些模满足所需条件。沿一条轨道及其补集分解函数空间，并将轨道识别为陪集空间，得到 $f$ 的轨道乘法公式，且 $f(\varnothing)=1$。 [函数模的条件](#l88-discretemoduleexists_permmodule_ishigmanprojective)

令 $V=\mathbb F_\ell^\Delta$ 取左平移作用，$\Lambda(v)=\sum_{\delta\in\Delta}v(\delta)$，$W=\ker\Lambda$。对 $e\in\mathbb F_\ell$，选 $u_e\in V$ 使 $\Lambda(u_e)=e$，并取 $u_0=0$。用 $w\mapsto w+u_e$ 将 $\Lambda^{-1}(e)$ 的作用移到 $W$，所得作用记为 $\alpha_e$。其线性部分始终是 $\Delta$ 在 $W$ 上的平移表示，因为

$$
\alpha_e(\delta)(w)=\delta w+(\delta u_e-u_e).
$$

令 $X_e$ 为带作用 $\alpha_e$ 的 $W$。$X_0$ 有不动点 $0$。对每个子群 $K$，$X_1\times\Delta/K$ 上有一个迹为 $1$ 的函数，即将第一坐标视为 $\Lambda^{-1}(1)$ 中的函数，再在 $\Delta$ 的单位元处求值。平移平均的和正是全部坐标之和 $1$。由 Higman 条件得 $f(X_1\times\Delta/K)=1$。 [函数迹给出的 Higman 条件](#l88-discretemoduleexists_permmodule_ishigmanprojective)

为比较两个 $f$ 值，取 $H\le G\times\operatorname{Perm}(W)$ 为满足 $\sigma(w)-\sigma(w')=\bar g(w-w')$ 的配对 $(g,\sigma)$，其中 $\bar g$ 是 $g$ 在 $\Delta$ 中的像。其到 $G$ 的投影的核由平移组成，每个核元素的 $\ell$ 次方为 $1$。两个作用给出提升 $s_e(g)=(g,\alpha_e(\bar g))$。令 $H$ 通过 $\sigma$ 置换 $W$，通过 $\bar g$ 作用于 $\Delta/K$，并通过 $g$ 作用于取值 $A$。在此 $H$ 模上沿 $s_e$ 限制作用，所得正是对应于 $X_e\times\Delta/K$ 的函数模。

对这个 $H$ 模应用分层归纳，引理中的正规子群取上述投影的核，$Q$ 取平凡子群，$n=\ell,z=1,m=0$。归纳的性质是每当沿两条提升得到的两个 $G$ 模都满足 $\varphi$ 的适用条件时，它们的 $\varphi$ 值相同。若核平凡作用，两条提升在模上的作用本身相同，故性质成立。对短正合序列，两种限制作用都保持正合，适用条件从中项传给两端，再用 $\varphi$ 的乘法性得到中项的结论。因此 $f(X_0\times\Delta/K)=f(X_1\times\Delta/K)=1$。 [分层归纳](#l59-discretemoduledevissage_induction) · [短正合序列的两端继承条件](#l43-discretemodulefinitekilledfixedinjof_isshortexact)

最后对 $X_0$ 用轨道引理，得所有 $f(\Delta/K)=1$。取 $K=\Delta$，函数模 $A^{\Delta/\Delta}$ 由唯一坐标同构于 $A$，故 $\varphi(A)=1$。 [有不动点的乘积与陪集空间](#l113-discretemoduleeq_one_of_prod_quotient)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCartan%2FProjectiveModules.lean&view=source&end=167#L134)
