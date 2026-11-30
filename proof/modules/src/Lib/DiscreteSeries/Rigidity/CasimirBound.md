# Lie 代数作用、紧 Casimir 与最高权不等式

令 $N$ 为指标数，$\varepsilon_a\in\{1,-1\}$ 标记酉群的符号。用 $E_{ab}$ 表示复矩阵单位，也用同一记号表示它在模上的作用。记 $l=2\lambda$，按 $l_a>l_b$ 选正根，紧根由 $\varepsilon_a=\varepsilon_b$ 选出。记 $\Omega$ 与 $\Omega_K$ 为全部及紧块矩阵单位给出的 Casimir 算子。 [Casimir 求和的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l242-glmodulecasimir)

### L20 IsUnitaryCasimirGe

这个条件要求 $E_{ab}^*=\varepsilon_a\varepsilon_b E_{ba}$，并要求实二次型满足 $\operatorname{Re}\langle y,\Omega y\rangle\ge c_l\|y\|^2$，其中 $c_l=\|\lambda\|^2-\|\rho\|^2$。伴随关系是在整个给定内积空间上的代数恒等式。 [Lean 源码 · 伴随公式和 Casimir 二次型下界](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=21#L18)

### L25 HCParam.casimirKValue

对权 $\nu$ 定义 $c_K(\nu)=\sum_a\nu_a(\nu_a+2\rho_{c,a})$。展开平方即 $\|\nu+\rho_c\|^2-\|\rho_c\|^2$，其中 $2\rho_c$ 为正紧根之和。 [Lean 源码 · 紧 Casimir 值](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=25#L23)

### L33 GlModule.adTwist

给定 $g\in\operatorname{GL}_N(\mathbb C)$，扭转后的 $X$ 作用为 $\rho(gXg^{-1})$。共轭保持乘法与减法，所以将交换子送到两共轭矩阵的交换子。复合线性映射 $\rho$ 因而仍定义 Lie 代数模。 [Lean 源码 · 共轭后应用作用映射](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=34#L31)

### L38 GlModule.word

对指标对列表 $w=((a_1,b_1),\ldots,(a_m,b_m))$，令 $E_w=E_{a_1b_1}\cdots E_{a_mb_m}$，乘积按列表顺序组成线性自同态。空列表给恒等作用。 [Lean 源码 · 对列表中的矩阵单位作用取积](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=38#L36)

### L44 GlModule.filtration

$F_0$ 是所有包含 $x$ 且被各同号 $E_{ab}$ 保持的子空间的交。递归令 $F_{s+1}=F_s+\sum_{a,b}E_{ab}F_s$，在每一步允许再应用一个任意矩阵单位。 [Lean 源码 · 零层的交与后继层的和](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=45#L42)

### L51 GlModule.map_single_mul_single

矩阵乘法中，$E_{ab}E_{cd}$ 的非零项须由中间指标 $b=c$ 产生。故乘积为 $\delta_{bc}E_{ad}$，经 $\rho$ 后成立同样的取值式。 [Lean 源码 · 相乘并判断中间指标](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=52#L51)

### L54 GlModule.apply_eq_sum

矩阵的单位基展开为 $X=\sum_{a,b}X_{ab}E_{ab}$。作用映射复线性，故 $\rho(X)=\sum_{a,b}X_{ab}\rho(E_{ab})$。 [Lean 源码 · 把矩阵单位展开移过线性映射](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=55#L54)

### L57 GlModule.apply_apply_eq_swap_add_bracket

由 Lie 代数模公理，$[\rho(X),\rho(Y)]=\rho(XY-YX)$。移项并作用在 $x$ 上，得 $\rho(X)\rho(Y)x=\rho(Y)\rho(X)x+\rho(XY-YX)x$。 [Lean 源码 · 用括号公理交换两个作用](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=58#L57)

### L60 GlModule.commute_E_sum_E_mul_mul_E

设 $\varepsilon_a=\varepsilon_b$，且 $E_{ab}$ 与 $D$ 对易。对 $\sum_{c,d}f(\varepsilon_c,\varepsilon_d)E_{cd}DE_{dc}$ 取与 $E_{ab}$ 的交换子。中间的 $D$ 无贡献，两端用

$$
[E_{ab},E_{cd}]=\delta_{bc}E_{ad}-\delta_{ad}E_{cb}.
$$

于是 $c=b$ 和 $c=a$ 的两项相消，$d=a$ 和 $d=b$ 的两项相消。这里 $f(\varepsilon_a,\varepsilon_d)=f(\varepsilon_b,\varepsilon_d)$，第二坐标也同理。 [Lean 源码 · 展开交换子后按指标抵消](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=63#L60)

### L65 GlModule.commute_E_casimirK

取 $D=1$，并令 $f$ 是两符号相同的指示函数。上一式的和即 $\Omega_K$，因此每个紧矩阵单位都与 $\Omega_K$ 对易。 [双端交换子相消](#l60-glmodulecommute_e_sum_e_mul_mul_e) · [Lean 源码 · 代入同号指示函数](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=66#L65)

### L68 GlModule.casimirK_one_adTwist

全符号取 $1$ 时，扭转 Casimir 的展开中的 $E_{ij}E_{k\ell}$ 系数是

$$
\sum_{a,b}g_{ia}(g^{-1})_{bj}g_{kb}(g^{-1})_{a\ell}
=\delta_{i\ell}\delta_{kj}.
$$

因此求和仍为 $\sum_{i,j}E_{ij}E_{ji}$。这里矩阵单位的积写在模的作用算子中，收缩使用的是原矩阵的 $gg^{-1}=1$。 [Lean 源码 · 共轭矩阵的系数收缩](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=71#L68)

### L73 GlModule.filtration_mono

后继层的第一项为 $F_s$，故 $F_s\subseteq F_{s+1}$。沿自然数的次序迭代得到整个滤过单调。 [Lean 源码 · 由相邻层包含推出单调性](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L73)

### L75 GlModule.self_mem_filtration

$F_0$ 的定义中每个参与相交的空间都包含 $x$。由单调性，$x$ 属于任意一层。 [Lean 源码 · 从零层传递到任意层](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L75)

### L79 GlModule.E_mem_filtration_succ

若 $y\in F_s$，则 $E_{ab}y$ 落在后继层定义中的求和项 $E_{ab}F_s$，故属于 $F_{s+1}$。 [Lean 源码 · 嵌入指定矩阵单位的像空间](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=80#L79)

### L82 GlModule.E_mem_filtration

同号 $E_{ab}$ 保持 $F_0$，因为它保持定义交集中的每个空间。归纳假设它保持 $F_s$。对 $E_{cd}y$ 且 $y\in F_s$，交换两单位作用后得到 $E_{cd}E_{ab}y+[E_{ab},E_{cd}]y$。第一项仍在 $E_{cd}F_s$，交换子产生的矩阵单位作用也都在 $F_{s+1}$。于是 $E_{ab}$ 保持下一层的全部生成项。 [Lean 源码 · 对层数归纳并交换矩阵单位](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=85#L82)

### L89 GlModule.casimirK_eq_smul_of_mem_filtration

若 $\Omega_Kx=cx$，则特征空间 $\ker(\Omega_K-c)$ 含 $x$。每个紧单位作用与 $\Omega_K$ 对易，所以保持该特征空间。由 $F_0$ 的最小性，整个 $F_0$ 在该特征空间内。 [紧 Casimir 的对易性](#l65-glmodulecommute_e_casimirk) · [Lean 源码 · 用特征空间检验交集](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=91#L89)

### L95 GlModule.generatedBy

将符号恒取 $1$ 后，零层对全部矩阵单位稳定。任意 $\rho(X)$ 是这些作用的线性组合，故也保持此零层。把作用限制到这个最小稳定空间，得到由 $x$ 生成的 Lie 代数模。 [Lean 源码 · 验证稳定性并限制作用](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=96#L93)

### L98 GlModule.casimirK_generatedBy

若 $\Omega x=cx$，用符号全为 $1$ 的零层特征空间结论得 $\Omega y=cy$ 对生成空间中的每个 $y$ 成立。生成模的 Casimir 是原算子的限制，因为其中每个矩阵单位的作用都是限制。故它在生成模上是 $c$ 倍恒等映射。 [零层特征空间](#l89-glmodulecasimirk_eq_smul_of_mem_filtration) · [Lean 源码 · 忘掉子空间类型后比较](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=99#L98)

### L110 abs_twoRho_le

$2\rho_r(a)$ 是满足关系 $r$ 且位置在 $a$ 两侧的指标数之差。两项都在 $[0,N]$，所以差的绝对值至多为 $N$。 [Lean 源码 · 用有限指标集控制计数](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L110)

### L112 twoRho_neg

将 $l$ 换成 $-l$ 会交换两个严格比较，故同一关系 $r$ 下的计数差变号。 [Lean 源码 · 展开计数并反转不等号](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L112)

### L114 card_lt_add_card_gt_add_one

若 $l$ 单射，有限指标集拆成 $l_j<l_i$ 的指标、$l_j>l_i$ 的指标以及单点 $\{i\}$。三块互不相交且覆盖全体，故前两块基数之和再加 $1$ 等于 $N$。 [Lean 源码 · 取不交并再插入 $i$](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=116#L114)

### L120 two_mul_paramAddRho

由上一步，总根数差与 $N-1$ 同奇偶。间隙条件使 $l_i$ 同样与 $N-1$ 同奇偶，故 $l_i+2\rho_i$ 为偶数。于是整数除法定义的 $\mu_i=\operatorname{paramAddRho}(l)_i$ 满足精确等式 $2\mu_i=l_i+2\rho_i$。 [Lean 源码 · 用奇偶性消去整数除法](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=121#L118)

### L123 two_mul_lowestKType

记 $u_i=2\rho_{c,i}$、$v_i=2\rho_{n,i}$。所有正根分为紧与非紧两类，所以 $2\rho_i=u_i+v_i$。由 $\Lambda_i=\mu_i-u_i$ 和 $2\mu_i=l_i+u_i+v_i$ 得 $2\Lambda_i=l_i+v_i-u_i$。 [Lean 源码 · 将根计数按同号和异号拆开](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=126#L123)

### L130 abs_lowestKType_le

假设各 $|l_i|\le L$。由 $2\Lambda_i=l_i+v_i-u_i$ 和 $|u_i|,|v_i|\le N$，得 $2|\Lambda_i|\le L+2N$，从而 $|\Lambda_i|\le L+N$。 [根计数的上界](#l110-abs_tworho_le) · [Lean 源码 · 估计最低权各坐标](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=131#L128)

### L133 HCParam.HasGap.mono

若 $h'\le h$，原间隙条件 $|l_a-l_b|\ge 2h$ 对每个异号对蕴涵 $|l_a-l_b|\ge 2h'$。单射性和奇偶条件继承，得到阈值 $h'$ 的间隙条件。 [Lean 源码 · 缩小间隙阈值](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L133)

### L137 HCParam.HasGap.signs_one

把符号全改为 $1$ 得紧形式。权坐标保持单射且仍满足奇偶性，异号对条件此时量化的是空集。 [Lean 源码 · 紧形式的间隙条件](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=137#L135)

### L139 HCParam.HasGap.neg

取负保持坐标单射，模 $2$ 的同余以及任意两坐标差的绝对值，因此 $-l$ 具有同一间隙。 [Lean 源码 · 取负后验证三项条件](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L139)

### L141 lowestKType_neg

把 $l$ 换成 $-l$ 后，$2\Lambda_i=l_i+v_i-u_i$ 右边每项都变号。由整数乘 $2$ 的单射性，最低权也变号。 [反转根计数](#l112-tworho_neg) · [Lean 源码 · 比较加倍后的最低权](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source#L141)

### L150 HCParam.IsKHighest.of_E_eq_smul

假设对同号且 $l_b\le l_a$ 的 $(a,b)$，$E_{ab}x$ 在 $a=b$ 时为 $\nu_ax$，在 $a\ne b$ 时为零。取 $a=b$ 得权方程，取 $l_b<l_a$ 得所有紧提升算子消去 $x$，两者给出 $K$ 最高权条件。 [Lean 源码 · 对角与严格比较的两种代入](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=151#L150)

### L153 GlModule.casimir_eq_diag_add_twoRho_add

设 $l$ 的坐标互异，$r$ 为对称关系。把 $\Omega_r$ 的非对角项按对 $\{(a,b),(b,a)\}$ 分组，并取 $l_a<l_b$。用 $[E_{ba},E_{ab}]=E_{bb}-E_{aa}$，该对的贡献化为 $2E_{ab}E_{ba}+E_{bb}-E_{aa}$。保留对角项后得到

$$
\Omega_r=2\!\!\sum_{\substack{r(a,b)\\l_a<l_b}}\! E_{ab}E_{ba}
+\sum_{r(a,a)} E_{aa}^2 +\sum_a 2\rho_r(a)E_{aa}.
$$

每个 $E_{aa}$ 的根系数正好是 $r$ 所选较低坐标的数目减去较高坐标的数目。 [Lean 源码 · 对交换指标的 involution 配对求和](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=158#L153)

### L163 HCParam.IsKHighest.casimirK_eq_smul

对同号关系使用上述分解。若 $x$ 的 $K$ 最高权为 $\nu$，则 $l_a<l_b$ 时右侧的提升算子 $E_{ba}$ 消去 $x$。剩余两项由 $E_{aa}x=\nu_ax$ 求值，合起来给 $\Omega_Kx=c_K(\nu)x$。 [交换子配对公式](#l153-glmodulecasimir_eq_diag_add_tworho_add) · [Lean 源码 · 代入最高权及提升算子的条件](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=165#L163)

### L169 IsUnitaryCasimirGe.inner_casimir

利用 $E_{ab}^*=\varepsilon_a\varepsilon_bE_{ba}$ 把第一个单位作用移到内积另一边，逐项得到

$$
\langle x,\Omega_r x\rangle
=\sum_{r(a,b)}\varepsilon_a\varepsilon_b\,\|E_{ba}x\|^2.
$$

因而紧项非负，非紧项非正。 [Lean 源码 · 用伴随关系将各项变为平方范数](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=170#L169)

### L174 HCParam.IsKHighest.casimir_bound

设间隙条件与酉二次型条件成立，$x\ne0$ 是权 $z=\Lambda+\nu$ 的 $K$ 最高向量。分解 $\Omega$ 为紧项与非紧项，并在非紧项中按 $-l$ 的顺序使用交换子配对。非紧的平方范数项带负号，且根和由 $v=2\rho_n$ 变为 $-v$。结合紧 Casimir 的最高权值，除以 $\|x\|^2$ 后得

$$
\frac14\sum_a\big(l_a^2-(u_a+v_a)^2\big)
\ \le\ \sum_a z_a(z_a+u_a-v_a),
\qquad u=2\rho_c.
$$

利用 $2\Lambda=l+v-u$ 展开右边，每坐标为 $\big(l_a^2-(v_a-u_a)^2\big)/4+\nu_a(\nu_a+l_a)$。移项后平方 $(v_a-u_a)^2$ 可舍去，$|u_a+v_a|\le N$ 来自全关系的根数差上界。以较宽的常数 $N^2$ 逐项估计，得 $\sum_a\big(N^2+\nu_a(\nu_a+l_a)\big)\ge0$，即 $\|\nu\|^2+2\langle\nu,\lambda\rangle\ge-N^3$。 [紧 Casimir 值](#l163-hcparamiskhighestcasimirk_eq_smul) · [Lean 源码 · 比较 Casimir 二次型](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=181#L174) · [Lean 源码 · 加倍最低权与平方项的估计](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=185#L182)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean&view=source&end=185#L174)
