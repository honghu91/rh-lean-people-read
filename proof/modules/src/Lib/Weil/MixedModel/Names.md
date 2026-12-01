# 在有限分裂位嵌入 Schrödinger 数据

记 $1_S$ 为在 $S$ 上整的有限向量的指示函数，$P^S$ 为 $S\cup\bar S$ 上的真空投影。局部替换算子记为 $\Psi\otimes f$。 [局部替换算子的定义](#l19-spaceheisenbergcomb "从这组定义或引理的第一条中文小节开始")

当 $S\cap\bar S=\varnothing$ 时，$S$ 上的 Schwartz–Bruhat 函数有标准整盒的有限 Schrödinger 平移展开。有限真空投影在系数表示中逐坐标保留标准整部。 [数学证明 · 局部 Schwartz–Bruhat 函数的有限展开](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l218-spaceexists_schrodingercomb_eq) · [数学证明 · 投影的系数公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l157-spaceprojon_val)

### L19 Space.heisenbergComb

给定有限支撑的复系数 $c_y$。对每个 $y$，先取 $P^S f$，再以 $y$ 在 $S\cup\bar S$ 上的分量作 Heisenberg 位移。乘 $c_y$ 后求有限和，得到作用在数据上的连续线性算子。对系数赋值本身也是线性的。 [Lean 源码 · 将有限支撑系数送到平移算子的和](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=20#L17)

### L24 Space.name

对函数 $\Psi$，用 Schrödinger 平移系数映射的线性广义逆选择 $c_y$。当 $\Psi$ 在该映射的像中时，选出的系数确实给出 $\Psi$ 的平移展开。再将这些系数送入 Heisenberg 算子和。这一定义在线性意义下还适用于全函数空间，后文用内积证明对有展开的函数不依赖系数选择。 [Lean 源码 · 复合广义逆与算子和](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=24#L22)

### L32 Space.integrated_name

实 Fock 数据的积分操作由实 Heisenberg 平移组成，每项与纯有限平移交换。有限真空投影也只由有限平移构成，故与该实积分操作交换。局部替换是这些操作的有限线性组合，因此可同实数据积分换序。 [Lean 源码 · 由实有限作用交换推出两种替换换序](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=33#L30)

### L35 Space.name_projOn

每项局部替换一开始就取 $P^S f$。因 $P^S$ 幂等，再预先投影一次不会改变替换结果。 [Lean 源码 · 用 $P^SP^S=P^S$](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source#L35)

### L37 Space.smul_name

从 $\Psi$ 取平移系数的广义逆是线性的，系数到算子和也是线性的。故整体乘以 $c$，等于用 $c\Psi$ 作局部替换。 [Lean 源码 · 按线性标量相容性化简](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source#L37)

### L41 Space.projOn_name_vacElem

若 $T$ 和 $S\cup\bar S$ 不交，$T\cup\bar T$ 也和它不交。因而 $P^T$ 与所有参与 $S$ 局部替换的 Heisenberg 平移交换。它也与 $P^S$ 交换，并固定原真空，故固定 $\Psi\otimes v$。 [Lean 源码 · 从互不相交的有限支集推出投影固定性](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=42#L39)

### L44 Space.localInner_boxIndicator_mulVec

计算 $1_S(x)$ 与 $1_S(gx)$ 的局部内积。积分域要求 $x$ 在 $S$ 外整，因此第一个指标进一步要求 $x$ 处处整。令 $a$ 在 $S$ 处与 $g$ 相同，在其余位点取单位矩阵。在第一个指标非零时，第二个指标恰好要求 $ax$ 处处整。因此该积分是 $\widehat{\mathcal O}^{\,n}\cap a^{-1}\widehat{\mathcal O}^{\,n}$ 的体积。有限乘子的体积公式给出 $|\Delta_{\rm GL}(a)|^{-2}$。 [格交体积公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l156-latticemeasure_inter_eq_glmultiplier) · [Lean 源码 · 将两个指标的积分识别为整格交体积](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=49#L44)

### L54 Space.fourier_boxIndicator

给定平移 $m$、参数 $z$ 与常数 $c$。设 $e_S$ 为在 $S$ 处取一、其余取零的阿代尔幂等元。将新变量取为旧变量 $x$ 加 $e_S m$，既保持 Haar 测度，也保持积分域的条件，即在 $S$ 外整。这使 $1_S(x+m)$ 化为新变量的盒指标。积分域和该指标合起来给出标准整格，被积字符仅配对新变量在 $S$ 上的分量。按整格上的字符积分公式，字符平均等于 $z$ 在 $\bar S$ 上整的指标。外乘的 $1_S(z)$ 再要求其 $S$ 分量整，故总积分为 $c\,1_{S\cup\bar S}(z)$。 [整格上的字符积分](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l66-integral_psi%E2%82%80_stdlattice) · [Lean 源码 · 平移后合并整性条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=60#L51)

### L65 Space.dataInner_heisenbergComb

从这里起假设 $S\cap\bar S=\varnothing$。对两组有限平移系数展开内积，只需比较位移对 $y,y+z$。在数据内积两侧同时施加位移 $-y$。第一项还原为投影数据，第二项化为投影数据经位移 $z$ 后乘复合产生的字符。若 $z$ 在 $S\cup\bar S$ 上整，对应的归一化有限位移固定投影数据，因此内积是相应字符乘 $\langle P^Sf,P^Sf'\rangle$。若 $z$ 在这些位点不整，由投影的自伴性可移到第二项，再由整性指标公式得到内积为零。

同一对 Schrödinger 平移的局部内积可用平移整盒的 Fourier 公式求出。它有相同整性指标，而且留下的字符是局部 Schrödinger 作用在零点的值，与数据平移的字符一致。因此逐对比较后求有限和，得到

$$
\langle \operatorname{HComb}(c)f,\operatorname{HComb}(c')f'\rangle
=\langle \operatorname{SchComb}(c),\operatorname{SchComb}(c')\rangle_S
\langle P^Sf,P^Sf'\rangle .
$$

[整位移固定投影数据](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l122-spacefinheisop_projon) · [投影移位数据的整性指标](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l149-spaceprojon_finheisop) · [Schrödinger 位移的复合律](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l182-schrodingeract_schrodingeract) · [归一化整位移固定整盒](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l188-schrodingeract_boxindicator) · [数学证明 · 平移整盒的 Fourier 积分](#l54-spacefourier_boxindicator) · [Lean 源码 · 比较局部和全局的每对平移项](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=79#L65)

### L81 Space.name_schrodingerComb

若 $\Psi$ 由系数 $c$ 展开，广义逆选取另一个展开 $c'$。二者之差的 Schrödinger 函数为零。对 Heisenberg 算子之差所作用的任意数据 $f$，上面的内积分解给出其与自身的内积为零。数据内积正定，故两个算子在每个 $f$ 上相等。于是可用任何给定展开来计算局部替换。 [Lean 源码 · 用内积判别系数选择无关](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=83#L81)

### L85 Space.name_schrodingerAct_boxIndicator

对整盒指标的单次 Schrödinger 平移，可用仅在该位移处系数为 $1$ 的展开。按上一条换成 Heisenberg 算子和，结果就是对 $P^S f$ 施加对应有限位移。 [Lean 源码 · 选只有一项的平移系数](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=87#L85)

### L91 Space.name_boxIndicator

在上一条取零位移，Schrödinger 侧为原盒指标，Heisenberg 侧的位移为恒等。故 $1_S$ 的替换算子就是 $P^S$。 [Lean 源码 · 将单次平移设为零](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=92#L89)

### L98 Space.ϱ_name

将 $\Psi$ 展开成盒指标的有限平移。对其中每一项，再施加只支撑于 $S\cup\bar S$ 的有限位移。Heisenberg 复合的字符和参数与局部 Schrödinger 平移的复合相同。再用单项替换公式与线性性，得到在数据上平移等价于将局部函数换成 $\operatorname{SchAct}(y)\Psi$。 [Lean 源码 · 用有限展开把等变性逐项归约到平移作用律](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=99#L96)

### L103 Space.dataInner_name

对两个局部 Schwartz–Bruhat 函数各选有限平移展开。替换的结果可用相应 Heisenberg 算子和计算。应用其内积分解，再把两组 Schrödinger 和换回 $\Psi,\Psi'$，得到局部函数内积乘 $\langle P^Sf,P^Sf'\rangle$。 [Lean 源码 · 对两组有限展开应用内积分解](/?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean&view=source&end=105#L101)
