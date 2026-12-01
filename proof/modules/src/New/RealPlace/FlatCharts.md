# 局部坐标的纤维质量及近点的尺度

## 近点与逐层权重

### L21 Size.mem_vecsOfSize_of_heisenbergElem

第 $a$ 层 Heisenberg 元作用于 $e_a^*$，相对原向量增加余空间向量 $v$ 和 $e_a$ 方向的 $\beta-\tau h(v,v)$。其更早的对偶坐标都为零，所以再左乘 $\mathcal N_{<a}$ 的元，刚才两个部分的坐标仍保持。若整列差除以单位 $u$ 后有大小 $i$，分别读出这两个部分，得 $v/u$ 和 $(\beta-\tau h(v,v))/u$ 的相同大小界。 [Lean 源码 · 展开 Heisenberg 列并剔除较早层的作用](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=26#L19)

### L28 Level.isNear_mul_iff

若 $\xi\in Q_j$，则 $\{u\xi:u\in Q_j\}=Q_j$。所以左陪集 $Q_j(\xi g)$ 与 $Q_jg$ 相同，两者与盒子相交的条件相同。 [Lean 源码 · 在三角子群内换左乘见证](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=29#L28)

### L31 Level.IsNear.of_floorGroup_mul

若 $xg$ 在第 $i$ 层近且 $j\le i$，那么 $Q_i\subseteq Q_j$，故 $xg$ 也在第 $j$ 层近。若 $x\in H_j\subseteq Q_j$，由近点条件在 $Q_j$ 下的左不变性可知 $g$ 在第 $j$ 层近。 [Lean 源码 · 层包含及左移不变性](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=33#L31)

### L35 Level.measurableSet_isNear

近点集等于 $Q_j$ 乘盒子。$Q_j$ 由矩阵项等式定义为闭集，而盒子紧。在拓扑群中闭集与紧集的这个乘积仍闭，故可测。 [Lean 源码 · 把近点识别为闭集乘紧集](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=37#L35)

### L41 Level.upperMeasure_isNear_le

设每个双曲层的近点质量界为 $V$。固定基点 $c$，要估计上段测度下使 $gc$ 在第 $\varrho+2$ 层近的群元 $g$ 的质量。若 $l=\varrho+1$，上段测度是 $\mu_H$，其相应集合质量至多 $1$。在更高层，上段是单位点测度，质量也至多 $1$。 [Lean 源码 · 顶层及空卷积的起点](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=45#L39)

对较低的 $l$，将上段写成较高上段与 $\theta_l$ 的卷积。较高因子几乎处处在 $H_{l+1}$。若它乘到 $\sigma c$ 后使之在顶层近，前面的近点结论表明 $\sigma c$ 已在第 $l+1$ 层近。故外层只需在这组 $\sigma$ 上积分，质量至多 $V$。内层由归纳至多 $V^{n-l-1}$，相乘给 $V^{n-l}$，其中 $n=\varrho+1$。 [Lean 源码 · 由支撑限制外层，再乘逐层质量界](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=51#L46)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=51#L41)

### L53 Level.isOpen_floorValues

设 $w$ 见证 $c\in\mathfrak g_a(x,xy)$。当 $c$ 变化时，只替换 $w$ 的第 $a$ 个对偶坐标为新值。较早对偶坐标仍为零。两组球条件都是连续坐标变换下的开条件，所以在 $(x,y,c)$ 的某个邻域内，新向量仍是见证。这说明联合取值关系开。 [Lean 源码 · 连续改变一个对偶坐标](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=55#L53)

### L57 Level.floorValues_mul

对 $\xi\in Q_{a+1}$，将见证 $w$ 换为 $\xi w$，同时将 $x$ 换为 $\xi x$。两份局部坐标都保持。因为较早对偶坐标为零，三角结构保住第 $a$ 坐标及这些零坐标。这样得到同一个可取值，反向用 $\xi^{-1}$。 [Lean 源码 · 搬运见证并保持低层对偶坐标](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=61#L57)

### L63 Level.volume_floorValues_ne_zero_ne_top

可取值集合开且包含 $0$，因为零向量满足两条球条件。因此体积正。所有见证都在 $x\overline{\mathcal B}$ 内，其指定坐标落在该紧集的连续像中。紧集体积有限，故可取值集合的体积也有限。 [Lean 源码 · 开集正质量与紧集上界](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=66#L63)

### L68 Level.floorWeight_succ

从前 $a$ 层的乘积到前 $a+1$ 层，恰多出第 $a$ 层的体积的 $s$ 次幂。 [Lean 源码 · 拆掉新增的乘积因子](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=70#L68)

### L72 Level.floorWeight_ne_zero_and_ne_top

每个可取值集合的体积正且有限，所以其自然数次幂也正且有限。有限个这样的量相乘仍正且有限。 [Lean 源码 · 每个因子和乘积的取值范围](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=73#L72)

### L76 Level.floorWeight_mul_left

若 $\xi\in Q_j$，对 $a<j$ 也有 $\xi\in Q_{a+1}$，故左移 $x$ 时所有较早层的可取值集合都保持。逐项比较体积乘积，得权不变。 [Lean 源码 · 对所有乘积因子使用可取值不变性](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=77#L75)

### L80 Level.invWeight_mul

定义中的近点条件和权都在 $Q_j$ 左移下保持，因此近点上的倒数以及其余处的零值都保持。 [Lean 源码 · 将两种不变性用于倒数权](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=81#L79)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=83#L80)

### L84 measurable_floorWeight

可取值关系是开集，故可测。对其中的最后一个坐标取切片测度，对 $(x,y)$ 得可测函数。取自然数幂和有限乘积仍可测。 [Lean 源码 · 切片测度的可测性](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=85#L83)

### L87 Level.measurable_invWeight

权函数的倒数可测，再乘近点集的指示函数，仍可测。 [Lean 源码 · 倒数和可测指示函数](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=88#L87)

## 纤维界

### L92 Gauge.measurableSet_vecsOfSize

每个标量大小集 $B_j$ 紧且可测。向量大小条件是有限坐标都落在这个集合中的积条件，所以可测。 [Lean 源码 · 紧坐标集合的有限积](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=93#L92)

### L95 Gauge.mem_vecsOfSize_of_floorBasis_mulVec

设 $F_bx$ 有大小 $j$。作用 $F_b^*J$。基矩阵伴随与 Gram 矩阵各有大小 $1$，两次相乘各增加至多 $2$，故结果有大小 $j+4$。在标准分块 Gram 矩阵 $F_b^*JF_b$ 中，双曲块交换配对坐标，正交归一块为恒等。因此结果只是 $x$ 的坐标重排，给出 $x$ 的同一大小界。 [Lean 源码 · 用层基的 Gram 恒等式恢复坐标](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=99#L95)

### L103 Gauge.HasFibreBound

在第 $b$ 层基下，用保测的坐标图 $k((p,w),z)$ 描述测度 $q$。固定坐标 $p$ 和正交归一坐标 $w$ 采用各自的体积测度，$z$ 采用可写成可数个有限测度之和的纤维测度 $\zeta$。从坐标图输出的指定项可读回 $p,w$，向原空间推前所得测度为 $q$。对固定 $p,w$，大小 $j+4$ 的截集在纤维上的测度至多为 $\mu(p)$，其中 $\mu$ 可测且 $\int\mu(p)\,dp\le M$。 [Lean 源码 · 坐标图、推前和纤维上界](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=106#L101)

### L108 Gauge.setLIntegral_le_of_hasFibreBound

要估计 $\Phi$ 在原空间大小 $j$ 的非负积分。用保持测度的坐标图拉回。若 $F_bx$ 有大小 $j$，上一条给坐标大小至多 $j+4$，而此处 $\Phi(F_bx)\le G(p,w)$。因此固定 $p,w$ 后，对纤维取积分至多 $G(p,w)\mu(p)$。再对 $w$ 积分用上界 $K$，最后对 $p$ 积分用 $M$。得到所求的 $MK$。 [Lean 源码 · 按三个坐标积分并利用大小限制](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=118#L108)

### L123 Gauge.hasFibreBound_floorQuadric_of_le

用平坦坐标表示该层二次曲面。固定第一对双曲坐标中自由的 $t$、其余双曲坐标的一半和正交归一坐标 $w$。纤维变量是双曲坐标的另一半和斜共轭变量。若一个纤维非空，选一个基点，其他纤维点都减去此点。这个平移保持纤维 Haar 测度。 [Lean 源码 · 平坦坐标与纤维的平移](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=131#L120)

平坦坐标的公式中，固定的 $w$ 的二次项及曲面的共同值在相减时抵消，其余双曲项在纤维变量上是线性的。保留原来的固定双曲坐标，把平移后的变量放进纯双曲零曲面，所得变化坐标是原来的坐标差。它们由大小 $j+4$ 升至多一层，成为大小 $j+5$。固定坐标本身也满足此界。以这份零曲面纤维的质量作 $\mu(p)$，它与 $w$ 无关。用积测度对 $p$ 积分，就是假设在零曲面大小截集上的质量，至多 $M$。 [Lean 源码 · 差落到零曲面的大小截集](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=131#L125)

### L135 Gauge.hasFibreBound_floorQuadric

平坦坐标中除第一对外的双曲对数在 $[m,m+\varrho]$。所以可以将尺度的零曲面质量条件用于上一引理，大小取 $j+5$，得到 $M=\Lambda^{99n(j+6)}$。 [Lean 源码 · 用度量的纯双曲零曲面界](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=136#L133)

### L141 Gauge.hasFibreBound_floorVolume

层基把坐标积测度送成层体积。按固定坐标、正交归一坐标和剩余坐标重排，对剩余坐标只需用大小条件的坐标积盒作界。积分掉固定坐标后，所有非正交归一坐标都各贡献至多 $\operatorname{vol}(B_{j+4})\le\Lambda^{j+5}$。其数目至多 $2+2(m+\varrho)\le20n$。故总质量至多 $\Lambda^{20n(j+5)}\le\Lambda^{99n(j+6)}$。 [Lean 源码 · 对非正交归一坐标使用积盒](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=148#L138)

### L153 Gauge.lintegral_heisenbergMeasure_le

设 $\Phi(\nu(v,\beta))\ne0$ 时，存在较早层幺幂元 $\nu'$，使 $(\nu'\nu(v,\beta)^{-1}-I)e_a^*/u$ 有大小 $j$，并且 $\Phi(\nu(v,\beta))\le C\Psi(v/u)$，其中 $\Psi$ 非负可测。将 $\eta_a$ 写成 $v,\beta$ 的积测度在 $\nu(v,\beta)$ 下的推前。逆元的两项坐标为 $-v$ 和 $\operatorname{skewPart}(\tau h(v,v))-\beta$。对逆元使用前述列大小界，得 $u^{-1}v$ 有大小 $j$，而逆元的第二坐标减去 $\tau h(v,v)$ 再除以 $u$，也有大小 $j$。 [从 Heisenberg 列读取坐标大小](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l21-sizemem_vecsofsize_of_heisenbergelem) · [逆元坐标](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l211-heisenbergelem_inv) · [Lean 源码 · 由支撑条件读出大小](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=165#L150)

固定 $v$，设 $S$ 为允许的斜共轭坐标集合。对 $\beta_1,\beta_2\in S$，逆元中的共同二次项抵消，故 $(\beta_1-\beta_2)/u\in B_{j+1}$。斜分解将 $S\times S$ 的两个差，其中一个乘大小为 $1$ 的 $\tau\delta^{-1}$，再与另一个组合。除以 $u$ 后所得元素在 $B_{j+3}$，于是斜共轭测度的差集引理给纤维质量上界

$$
\operatorname{md}(u)^{1/2}\operatorname{vol}(B_{j+3})^{1/2}
\le \operatorname{md}(u)^{1/2}\Lambda^{j+2}.
$$

用 $v=uw$ 换元还产生 $\operatorname{md}(u)^{k+1+2(\varrho-a-1)}$。这两个模数因子相乘是 $\operatorname{floorModulus}(a,u)$。由 $\Phi\le C\Psi(w)$、$w$ 的大小截集以及其上 $\Psi$ 的积分界 $M$，所求积分至多 $C\operatorname{floorModulus}(a,u)\Lambda^{j+2}M\le CK$。 [斜共轭测度的差集引理](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l176-placeskewmeasure_le_of_sub_mem) · [Lean 源码 · 换元、纤维质量和比较](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=173#L159)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=173#L153)

### L175 Gauge.setLIntegral_orthonormalPart_le

层基的 Gram 矩阵在正交归一块为恒等，所以在图坐标 $x$ 中，$F_{\mathrm{orth}}^*JF_bx$ 正是 $w$ 坐标。将纤维积分界用于 $G(p,w)=\mathbf 1_{B_{j+4}^{\,\iota}}(w)\phi(w)$。拉回的积分域已保证 $w$ 在该截集内，且对每个 $p$，$G$ 的积分至多 $K$。于是结论为 $MK$。 [Lean 源码 · 在正交归一坐标应用纤维积分界](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=181#L175)

### L183 Gauge.measurableSet_positionsOfSize

位置集可测。再与连续映射 $x\mapsto (x-I)/g_0$ 对坐标紧集 $B_1$ 的原像取交，得到大小受限的位置集，仍可测。这里 $g_0$ 为层的尺度单位元。 [Lean 源码 · 盒中的位置集和紧集原像](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=184#L183)

### L188 Gauge.conj_mul_inv_close_to_one

设 $h$ 在盒中，$g_0$ 是层单位元，且位置 $x,y$ 均满足 $(x-I)/g_0,(y-I)/g_0$ 有大小 $1$。由 $y=I+g_0((y-I)/g_0)$ 得 $y$ 有大小 $3$，所以 $hy$ 至多有大小 $5$，其逆至多有大小 $9$。另一方面 $(x-y)/g_0$ 是两个大小 $1$ 的矩阵之差，大小至多 $2$，左乘 $h$ 后至多 $4$。由恒等式

$$
\frac{hx(hy)^{-1}-I}{g_0}
=h\frac{x-y}{g_0}(hy)^{-1}
$$

给出最终的大小界 $4+9+1=14$。 [Lean 源码 · 矩阵乘积与逆的大小](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=192#L186)

### L196 Gauge.orbitPoint_mem_vecsOfSize

由 $\sigma g$ 在第 $b+1$ 层近，取 $\xi\in Q_{b+1}$ 使 $k=\xi\sigma g$ 落在盒中。轨道点在保留的层坐标上与 $\sigma^{-1}\xi^{-1}f_{b+1}=gk^{-1}f_{b+1}$ 相同，在其余坐标为零。$k$ 的大小为 $1$，所以 $k^{-1}$ 有大小 $5$。若 $g$ 有大小 $i$，则 $gk^{-1}$ 有大小 $i+6$。$f_{b+1}$ 为坐标向量，取相应列和截去坐标都保持此界。 [Lean 源码 · 用轨道坐标比较引理取矩阵列](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=199#L194)

### L203 Gauge.exists_hasMatSize_of_isNear

对 $g$ 的近点见证取分解 $s=\sigma\nu$，其中 $\sigma\in H_j$，$\nu$ 为第 $j$ 层以下的幺幂部分。令 $s'=\sigma\nu\sigma^{-1}$，仍属同一幺幂子群，且 $s'(\sigma g)=sg$ 落在盒中。长为 $j$ 的 Weyl 元素 $w_p$ 与 $\sigma$ 交换。因为 $\sigma\in Q_j$，$w_p^{-1}(\sigma g)$ 继承 $w_p^{-1}g$ 的第 $j$ 层近点条件。将头部大小引理应用于 $\sigma g$，便分别得到 $\sigma g$ 和 $\sigma w_p^{-1}g$ 的大小界 $60n^2,99n^2$。 [头部大小引理](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l168-sizehasmatsize_of_ishead) · [Lean 源码 · 分解近点见证并交换 Weyl 元素](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=209#L201)

### L215 Gauge.hasMatSize_sub_one_of_floorValues

设 $j\le\varrho$，$p,q$ 为某个起始尺度上的长度 $j$ 的头，$w_p^{-1}x$ 与 $w_q^{-1}xy$ 都在第 $j$ 层近。若 $j>0$，假设起始尺度大小 $10n$ 的标量除以 $g_0$ 后，在目标尺度有大小 $1$。对每个 $a\ge j$，假设 $\mathfrak g_a(x,xy)$ 含单位 $c$，使 $c^{-1}$ 在目标尺度有大小 $1$。取 $u,v\in\mathcal U$，使 $A=ux$ 与 $B=vxy$ 在盒内，且 $D=(B-A)/g_0$ 在目标尺度有大小 $2$。令 $s=vu^{-1}$，它属于全幺幂群。由 $s^{-1}B=Ay$，

$$
\frac{y-I}{g_0}=A^{-1}\left(D-\frac{I-s^{-1}}{g_0}B\right).
$$

为估计 $(I-s^{-1})/g_0$，对每个对偶层指标 $a$ 构造前面坐标为零、当前坐标为 $1$ 的向量 $w$，要求 $w$ 和 $(w-sw)/g_0$ 都有大小至多 $6$。 [Lean 源码 · 矩阵恒等式与逐层消元条件](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=223#L211)

若 $a<j$，取 $w=u e_a^*$，使 $sw=v e_a^*$。对 $x,xy$ 分别应用头部对偶列的大小界。尺度比较假设使两列除以 $g_0$ 都有目标尺度下的大小 $1$，故 $w$ 和 $(w-sw)/g_0$ 均有大小至多 $2$。 [头部对偶列的大小](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l158-sizehead_entries_mem_ofsize) · [Lean 源码 · 较早层用头部估计](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=229#L223)

若 $a\ge j$，取给定可取值单位 $c$ 和见证 $w_0$。令 $r=x^{-1}w_0$，$t=(xy)^{-1}w_0$。$r$ 和 $(r-t)/g_0$ 在盒向量集内。选 $w=c^{-1}u w_0=c^{-1}Ar$。三角矩阵 $u$ 保持此前的零坐标和当前的 $c$，而 $c^{-1}$ 将当前坐标归一为 $1$。$w$ 有大小至多 $4$，且

$$
\frac{w-sw}{g_0}=c^{-1}\left(B\frac{r-t}{g_0}-Dr\right)
$$

有大小至多 $6$。逐层回代引理于是给 $(I-s^{-1})/g_0$ 的大小界 $10+20\varrho$。再右乘 $B$、与 $D$ 相减和左乘 $A^{-1}$，得到 $19+20\varrho\le99(\varrho+1)$。 [逐层回代引理](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l115-sizehasmatsize_one_sub_inv) · [Lean 源码 · 较后层用可取值见证](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=233#L229)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FFlatCharts.lean&view=source&end=233#L215)
