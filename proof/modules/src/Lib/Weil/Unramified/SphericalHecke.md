# 分裂位点的球 Hecke 算子、共同谱与层表示

设 $E$ 是 CM 数域，$G_f$ 是有限阿代尔酉群，$K_0$ 是其标准整矩阵子群。记 $\bar w$ 为 $w$ 的共轭位点。分裂时，$w,\bar w$ 的坐标互由酉性确定，一对位点上的作用可用 $\operatorname{GL}_N(E_w)$ 表示。 [分裂位点的局部嵌入](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l152-atsplit)

### L22 maxCompactAt

定义 $K(w)=K_0\cap G_f[\{w,\bar w\}]$，其中后一个群由在这对位点以外分量都为 $1$ 的元素组成。分裂时它是局部整群 $\operatorname{GL}_N(\mathcal O_w)$ 的像。 [Lean 源码 · 对整群加上位点支撑条件](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=22#L20)

### L26 heckeSplit

在分裂位点 $w$，通过 $\operatorname{atSplit}_w$ 将表示 $\pi$ 限制到 $\operatorname{GL}_N(E_w)$。对 $0\le j\le N$，$T_{w,j}$ 是基本双陪集 $\operatorname{GL}_N(\mathcal O_w)\operatorname{diag}(\varpi_w I_j,I_{N-j})\operatorname{GL}_N(\mathcal O_w)$ 的 Hecke 算子。在球形向量上，它等于对相应陪集代表的作用求和。对 $j>N$，基本双陪集为空，算子为零。 [基本局部 Hecke 算子](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l137-heckegl) · [Lean 源码 · 将局部算子通过分裂嵌入施加到 $\pi$](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=26#L24)

### L30 sphericalAt

在表示空间中取被 $K(w)$ 逐点固定的子空间，称其中的向量在 $w$ 球形。 [Lean 源码 · 局部紧群的固定空间](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=30#L28)

### L35 FinPlace.IsSplit.star

分裂条件是 $w\ne\bar w$。共轭是双射且平方为恒等，所以施加共轭后仍是不相等的一对，$\bar w$ 也分裂。 [Lean 源码 · 用共轭的单射性保持不等](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source#L35)

### L37 Gf.supportedOn_star

单点支撑条件允许该点和其共轭位点。把 $w$ 换成 $\bar w$ 只交换该对，因而定义同一个支撑子群。 [Lean 源码 · 展开两个单点的允许支撑](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source#L37)

### L41 levelSpace_le_sphericalAt

若 $w,\bar w$ 都不在有限集合 $S$，$K(w)$ 中的元素在 $S$ 的分量都是 $1$。因此 $K(w)\subseteq K_0\cap\operatorname{trivialOn}(S)$。被后一群固定的向量便被 $K(w)$ 固定。 [Lean 源码 · 从位点避开条件得子群包含](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=42#L39)

### L44 mem_sphericalAt_iff

分裂嵌入的像正好是支撑于 $w,\bar w$ 的子群，并将局部整矩阵对应到与 $K_0$ 的交。因此在 $w$ 球形等价于在限制表示下被 $\operatorname{GL}_N(\mathcal O_w)$ 固定。 [Lean 源码 · 以分裂嵌入的像比较两个固定条件](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=45#L44)

### L47 map_heckeSplit

设 $L$ 对标量同态 $\sigma$ 半线性，并对所有支撑在 $w,\bar w$ 的 $g$ 在给定 $v$ 上满足 $L(\pi(g)v)=\pi'(g)L(v)$。展开 Hecke 陪集和，$L$ 保持加法，指标函数取值 $0,1$ 经 $\sigma$ 保持。逐项移过 $L$ 得 $L(T_{w,j}v)=T'_{w,j}L(v)$。 [Lean 源码 · 根据指标函数逐项传递半线性映射](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=49#L47)

### L51 heckeSplit_comm_of_trivialOn

若 $g$ 在 $w,\bar w$ 上平凡，它与每个支撑在该对位点的元素对易。这是分量乘法逐处给出的。于是 $\pi(g)$ 满足上一条对每个陪集代表的交换条件，故与 $T_{w,j}$ 交换。 [支撑与平凡分量给出群元素对易](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l82-gfcommute_supportedon_trivialon) · [Lean 源码 · 在 Hecke 和上应用对易性](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=53#L51)

### L60 heckeSplit_star

设 $v$ 在 $w$ 球形。两种分裂嵌入使用同一支撑子群。从 $\bar w$ 的局部矩阵改写成 $w$ 的矩阵，要经过域共轭和逆转置。此映射保持局部整群，两边的整群固定条件对应。基本双陪集的对角元在共轭后仍有相同均匀化元赋值，转置保持该双陪集，所以逆转置将其送到基本双陪集的逆。运输陪集求和，得

$$
T_{\bar w,j}v
=T_{1_{D_{w,j}}(\,\cdot\,^{-1})}v
$$

在通过 $w$ 的局部表示上成立。 [运输固定向量上的 Hecke 求和](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l72-heckefun_comp) · [Lean 源码 · 核对共轭位点的逆陪集](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=66#L57)

### L68 heckeSplit_dual

若 $i+j=N$，均匀化标量 $\varpi_w I_N$ 乘在 $D_{w,i}^{-1}$ 上，将 $i$ 个原先的 $\varpi_w^{-1}$ 对角项化为 $1$，其余 $j$ 项化为 $\varpi_w$。重排对角项后双陪集为 $D_{w,j}$。由共轭位点公式及局部对偶公式，$\pi(\operatorname{atSplit}_w(\varpi_w I_N))T_{\bar w,i}v=T_{w,j}v$。 [局部互补双陪集公式](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l190-heckegl_dual) · [Lean 源码 · 用分裂嵌入传递公式](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=70#L68)

### L72 heckeSplit_comm_of_atPlace_mem

设 $g_w\in\operatorname{GL}_N(\mathcal O_w)$。写 $g=g_0\operatorname{atSplit}_w(g_w)$，其中 $g_0$ 在该对位点平凡。局部整因子固定球形的 $v$，也固定 $T_{w,j}v$，因为双陪集指标双不变。$g_0$ 的作用与 $T_{w,j}$ 对易。合起来得 $T_{w,j}\pi(g)v=\pi(g)T_{w,j}v$。 [Lean 源码 · 分解出整局部因子并应用对易性](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=75#L72)

### L80 heckeSplit_adjoint

设 $B$ 是两个表示间的不变配对，对第一变量按 $\sigma$ 半线性，且两个输入在 $w$ 球形。用局部 Hecke 配对的伴随公式，把双陪集由左边移到右边，变为逆双陪集。其指标函数的值 $0,1$ 在 $\sigma$ 下不变。由共轭位点公式，右边的算子便是 $T'_{\bar w,j}$，即

$$
B(T_{w,j}v,v')=B(v,T'_{\bar w,j}v').
$$

[局部双陪集求和的伴随配对](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l131-isbiinvariantheckefun_adjoint) · [Lean 源码 · 用共轭位点识别伴随算子](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=83#L77)

### L87 heckeSplit_mem_levelSpace

设 $v$ 在 $w$ 球形，且在 $K\subseteq K_0$ 下按 $\chi$ 作用。每个 $g\in K$ 的 $w$ 分量都是局部整矩阵，故在 $v$ 上应用 L72，得到 $\pi(g)T_{w,j}v=T_{w,j}\pi(g)v=\chi(g)T_{w,j}v$。因此层和层特征保持。 [Lean 源码 · 将层上的作用移过 Hecke 算子](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=89#L85)

### L93 heckeSplit_comm

设 $v$ 在两个分裂位点 $w,u$ 球形。若 $u$ 与 $w,\bar w$ 都不同，两算子的代表支撑在互不相交的位点对上，逐项对易。若 $u=w$，用同一个 $\operatorname{GL}_N(E_w)$ 上球 Hecke 代数的交换性。若 $u=\bar w$，把第二算子换成同一局部群的逆双陪集算子，仍为球 Hecke 算子，其作用也保持局部球形条件，所以仍可应用球 Hecke 代数的交换性。三种情形均得 $T_{w,i}T_{u,j}v=T_{u,j}T_{w,i}v$。 [局部整群的双不变 Hecke 函数相互交换](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l147-isbiinvariantheckefun_comm) · [Lean 源码 · 分别处理不相交、相同和共轭位点](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=99#L91)

### L106 IsUnitary.le_span_hecke_eigenvectors

设有限维复子空间 $U$ 在一个共轭稳定的分裂位点集上球形，且被所有这些 $T_{w,j}$ 保持。酉正定配对下，限制到 $U$ 的算子两两对易，且 $A=T_{w,j}|_U$ 的伴随是同族的 $A^*=T_{\bar w,j}|_U$。设 $U$ 内共同特征向量的张成是一个真子空间。对伴随算子族用对易算子的共同广义特征空间引理，得到一组特征值 $c$，其共同广义特征空间并未包含于这个张成。 [选取张成之外的共同广义特征空间](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l97-exists_eigenvector_of_commute) · [Lean 源码 · 对共轭位点算子族应用引理](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=113#L103)

对于其中的 $x$，若 $(A^*-c)^m x=0$，对 $m$ 归纳得 $(A-\bar c)x=0$。零次幂时 $x=0$。后继情形中，归纳用于 $(A^*-c)x$，再由 $A$ 与 $A^*$ 对易，

$$
\|(A-\bar c)x\|_B^2
=B(x,(A^*-c)(A-\bar c)x)
=B(x,(A-\bar c)(A^*-c)x)=0 .
$$

正定性给所需等式。对每个 $A$ 同样成立，故共同广义特征空间内的所有向量其实是共同特征向量，矛盾。因此共同特征向量张成 $U$。 [Lean 源码 · 用酉伴随和交换性消去广义特征向量中的幂](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=116#L113)

[Lean 源码](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=116#L106)

### L120 Weight

权 $\kappa$ 为两部分数据。对每个无穷位点 $v$，$\kappa_1(v,h)$ 为 Young 图中高度 $h$ 的列数，$\kappa_2(v)$ 为行列式幂的整数指数。 [Lean 源码 · 逐无穷位点记录列数函数和行列式指数](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=120#L118)

### L124 heckePoly

给定 $q,N$ 与交换环中的标量 $t_j$，定义 Hecke 多项式

$$
P(X)=\sum_{j=0}^N(-1)^j q^{\binom{j}{2}}t_j X^{N-j}.
$$

其第 $j$ 个输入控制次数 $N-j$ 的系数。 [Lean 源码 · 由 Hecke 特征值组成多项式](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=125#L122)

### L131 HasHeckePolyAt

在有限阿代尔群的右正则表示中，要求 $f$ 在分裂位点 $w$ 球形，并存在标量序列 $t_j$ 使 $T_{w,j}f=t_jf$ 对每个 $j$ 成立。由 $q_w,N,t_j$ 按上一定义形成的多项式必须是指定的 $P$。 [Lean 源码 · 固定条件与各系数特征方程](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=133#L129)

### L137 IsEigenform

要求 $f\ne0$，且除去有限多个位点后，每个剩余域基数 $q_w$ 为素数的 $w$ 都分裂，$f$ 在那里具有指定的 Hecke 多项式 $P(w)$。 [Lean 源码 · 在余有限滤子上量化素数范数位点](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=138#L135)

### L142 IsSphericalOff

给定有限位点集 $S$，要求 $f\ne0$，被 $K_0\cap\operatorname{trivialOn}(S)$ 固定，并在每个满足 $w,\bar w\notin S$ 的分裂位点具有 $P(w)$。第一条是非零条件，第二条给整体层，第三条在层之外指定局部特征系统。 [Lean 源码 · 层条件和每个允许分裂位点的方程](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=143#L140)

### L147 HasLabel

在分裂位点 $w$，要求 $f$ 被局部整群约化映射的核固定，因而局部整群对这些向量的作用通过剩余群 $\operatorname{GL}_N(k_w)$。然后要求群代数元 $\sum_x\overline{\Xi(x)}\,x$ 作用到 $f$ 不为零。该式用每个剩余群元素的一个整提升计算，核的固定性保证与选择无关。 [Lean 源码 · 剩余核固定性与带权和的非零性](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=149#L145)

### L153 jumps

对复嵌入 $\sigma$，记 $v$ 为其无穷位点。以 $1\le j\le N$ 编号，令 $\lambda_j=\kappa_2(v)+\sum_{j\le h<N}\kappa_1(v,h)$。定义一个含 $N$ 项的多重集，第 $j$ 项为

$$
\begin{cases}
j-1-\lambda_j,& \sigma=\Phi_v,\\
\lambda_j+N-j,& \sigma\ne\Phi_v.
\end{cases}
$$

Lean 的索引从 $0$ 开始，先计算第二种值 $u$，第一种值就是 $N-1-u$。 [Lean 源码 · 依嵌入方向选择多重集条目](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=155#L151)

### L162 heckePolyEval

给定复向量空间中的序列 $t_i$ 与复数 $X$，取向量值和 $\sum_{i=0}^N(-X)^i q_w^{\binom{i}{2}}t_i$。这里使用从常数项开始的幂序，与 L124 的反向幂序对应。 [Lean 源码 · 以 $(-X)^i$ 倍乘各向量](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=163#L160)

### L170 heckePolyOp

将上一条的 $t_i$ 取成表示空间的自同态 $T_{w,i}$，得 $H_w(X)=\sum_{i=0}^N(-X)^i q_w^{\binom{i}{2}}T_{w,i}$。每次代入 $X$ 给出一个线性算子。 [Lean 源码 · 把向量值多项式用于 Hecke 算子](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=170#L168)

### L174 IsSphericalWith

要求向量 $y$ 在 $w$ 球形，并且每个 $X\in\mathbb C$ 下满足 $H_w(X)y=p(X)y$。该条件使用整个算子多项式的特征函数 $p$。 [Lean 源码 · 检验球形性和所有参数处的特征方程](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=174#L172)

### L182 levelSpace_levelOf_apply

设层子群是约化映射下有限子群 $H$ 的原像，层特征由 $\chi$ 拉回。若 $k\in K_0$ 的约化是 $x\in H$，则 $k$ 在该层中，且拉回特征值为 $\chi(x)$。对层向量 $v$ 应用定义，得 $\pi(k)v=\chi(x)v$。 [约化层的定义](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l117-levelof) · [Lean 源码 · 用约化等式读取层特征](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=183#L182)

### L189 liftResidue

设有限位点族互不相同，且其中任意位点的共轭都未列入。对任一族剩余可逆矩阵 $s=(s_i)$，选一个标准整群元素 $\tilde s$，使其只支撑在这些位点与共轭位点，且在各 $w_i$ 的约化是 $s_i$。存在性来自局部整提升和彼此不交的分裂嵌入。 [带支撑的约化满射](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l154-exists_reducefamily_eq) · [Lean 源码 · 选取存在定理中的整提升](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=189#L187)

### L191 liftResidue_mem_supportedOn

所选 $\tilde s$ 是存在定理给出的带支撑整提升。其第一项条件正是 $\tilde s$ 在给定位点族与共轭之外为 $1$。 [Lean 源码 · 读取所选提升的支撑性质](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source#L191)

### L196 reduceFamily_liftResidue

存在定理的第二项条件逐坐标给出 $\operatorname{reduceFamily}(\tilde s)_i=s_i$，所以约化映射复合选取提升得到恒等。 [Lean 源码 · 读取所选提升的约化性质](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=196#L193)

### L198 apply_liftResidue_eq

若另一个 $k\in K_0$ 也约化为 $s$，则 $k^{-1}\tilde s$ 约化为单位元。按层向量的特征公式，$\pi(k^{-1}\tilde s)v=\chi(1)v=v$。左乘 $\pi(k)$ 得 $\pi(\tilde s)v=\pi(k)v$。 [Lean 源码 · 比较同一约化的两个整提升](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=200#L198)

### L205 levelRep

设 $\phi$ 为群 $S$ 到剩余矩阵群的同态，其像正规化 $H$ 且保持 $\chi$。在有层特征的向量上定义 $s$ 的作用为 $\pi(\widetilde{\phi(s)})$。若 $g$ 在层子群且约化为 $x\in H$，把 $g$ 与 $\widetilde{\phi(s)}$ 的作用交换过去，出现的共轭 $\widetilde{\phi(s)}^{-1}g\widetilde{\phi(s)}$ 的约化是 $\phi(s)^{-1}x\phi(s)$，层特征仍为 $\chi(x)$。因此作用保持该层空间。单位提升约化为 $1$，两个提升的积与乘积的提升有相同约化。由同约化的作用相等，得到单位律和乘法律。 [Lean 源码 · 用正规化保持层并通过约化检验表示公理](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=210#L203)

### L220 isSphericalWith_of_heckeSplit

设 $y$ 球形，且每个 $T_{w,i}y=t_i y$。按定义展开 $H_w(X)y$，代入每条特征方程，把公共向量 $y$ 提出，得到 $\big(\sum_i(-X)^i q_w^{\binom{i}{2}}t_i\big)y$。因此 $\operatorname{heckePolyEval}(t)$ 是所需特征函数。 [Lean 源码 · 在算子多项式中逐项代入特征值](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=221#L220)

### L223 IsSphericalWith.smul

球形向量组成子空间，故 $ay$ 仍球形。$H_w(X)$ 复线性，且线性标量 $a$ 与 $p(X)$ 可交换，故 $H_w(X)(ay)=p(X)(ay)$。 [Lean 源码 · 传递球形和特征方程到标量倍](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=224#L223)

### L226 map_heckePolyOp

设半线性 $L$ 在给定 $y$ 上交织所有支撑于 $w,\bar w$ 的作用。则它交织每个 $T_{w,i}$。对多项式的标量系数应用 $\sigma$，整数 $q_w$ 与负号保持，$X$ 变为 $\sigma(X)$。逐项相加，得 $L(H_w(X)y)=H'_w(\sigma(X))L(y)$。 [Lean 源码 · 对每个 Hecke 项应用交织并传递标量](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=227#L226)

### L232 heckePolyOp_adjoint

设 $y,z$ 在 $w$ 球形，并有对第一变量按 $\sigma$ 半线性的群不变配对 $B$。对 $H_w(X)$ 的每个系数使用 Hecke 伴随公式，得到 $T'_{\bar w,i}$，同时标量经 $\sigma$。因 $q_w=q_{\bar w}$，所得和恰是 $B(y,H'_{\bar w}(\sigma(X))z)$。 [算子在共轭位点的伴随](#l80-heckesplit_adjoint) · [Lean 源码 · 合并成共轭位点的算子多项式](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=235#L229)

### L240 sum_coeff_invOfUnit_smul_eq

设 $Q(0)=1$，且对每个 $U\in\mathbb C$ 有向量值多项式等式 $\sum_{i\in t}U^i b_i=Q(U)\sum_{i\in s}U^i a_i$。对任一复线性泛函 $\ell$ 施加到该式，将其变成标量多项式恒等式，因为复数域无限。在复形式幂级数环中，$Q$ 的常数项为 $1$，故可乘以其逆。取 $r\in s$ 的系数，得到

$$
\ell(a_r)=\sum_{i\in t}[X^r](Q^{-1}X^i)\ell(b_i).
$$

系数经原环到复数的结构映射取值。复线性泛函分离向量，故去掉 $\ell$ 后仍有相同等式。 [Lean 源码 · 用任意线性泛函化为多项式恒等式，再取逆和系数](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=246#L237)

### L248 heckeSplit_mem_of_heckePolyOp

设自同态空间的子空间 $M$ 包含所有 $H_w(X)$。投到商空间后，向量值多项式 $H_w(X)$ 恒为零。用上一条的系数结论取 $Q=1$，得 $j\le N$ 时系数 $(-1)^j q_w^{\binom{j}{2}}T_{w,j}$ 的商像为零。因前面的复数非零，$T_{w,j}\in M$。当 $j>N$ 时，基本双陪集为空，算子为零，同样属于 $M$。 [Lean 源码 · 在商空间抽取系数并处理超过秩的指标](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=251#L248)

### L255 exists_heckeSplit_eq_smul

固定特征函数 $p$，令 $Y$ 是所有满足 $\operatorname{IsSphericalWith}(p)$ 的向量构成的集合。考虑那些在 $Y$ 上等于同一个标量乘恒等作用的线性算子。通过将算子限制为 $Y\to W$ 的函数，此空间是标量倍包含函数的一维或零维空间的逆像，故是子空间。每个 $H_w(X)$ 都在其中，所用标量是 $p(X)$。由 L248，每个 $T_{w,i}$ 也在其中。为各 $i$ 选出一个标量 $t_i$，便有 $T_{w,i}y=t_i y$ 同时对所有 $y\in Y$ 成立。 [Lean 源码 · 用限制映射和标量倍空间抽取共同特征值](/?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean&view=source&end=258#L253)
