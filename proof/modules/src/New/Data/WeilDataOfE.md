# 圆分扩张中的 Frobenius 与 Weil 数据

沿用 $K=\mathbb Q(\sqrt{-d})$、$E=K(\zeta)$、$\operatorname{ord}(\zeta)=N_1$。写 $\sigma_v$ 为无穷位 $v$ 对应的 $K$-自同构，$v\cdot w$ 为有限素理想 $w$ 沿 $\sigma_v$ 取逆像。有限位点的分解由 Frobenius 的幂控制。关于 Weil 数据，最后用纯虚的 $\sqrt{-d}$ 和相对不同理想的生成元调整有限位点的尺度。 [数学证明 · 无穷位群与不同理想](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l299-parametersreldifferent_spec)

分裂特征标的构造用到 CM 范数的实符号约束。 [数学证明 · 分裂特征标的存在性](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean#l19-nonempty_splittingchar) · [数学证明 · CM 范数与实符号](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l35-exists_eq_principalidele_mul_norm)

构造出的分裂特征标，在一般 idèle 上可由无穷相位和有限赋值计算。 [数学证明 · 分裂特征标的相位与有限部分分解](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l91-upsilon_eq_prod_mul_of_v_eq)

## Frobenius 的计算

### L24 Parameters.galOfPlaceInt

无穷位 $v$ 决定 $E/K$ 的自同构 $\sigma_v$，把该作用限制到 $\mathcal O_E$ 即得这里的环同态。 [Lean 源码 · 整数环上位点自同构的定义](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=24#L22)

### L26 Parameters.coe_galOfPlaceInt

域的自同构保持整性，因而限制为整数环的自同构。将其整数环中的取值再送入域，就是原来自同构的取值。 [Lean 源码 · 将域自同构限制到整数环](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=26#L22)

### L28 自同构作用于有限位点

对无穷位 $v$ 对应的域自同构，沿该自同构收缩一个有限素理想。逆像仍是素理想，且原自同构可逆，所以非零素理想的逆像也非零，给出有限位点。 [Lean 源码 · 用自同构的逆像定义作用](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source#L28)

### L32 Parameters.mem_smul

根据收缩定义，$x\in v\cdot w$ 恰表示 $\sigma_v(x)\in w$。 [Lean 源码 · 素理想逆像的成员条件](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=32#L30)

### L36 Parameters.frobElem

令 $\chi=\chi_K(p)$。取由整数 $\chi p$ 命名的无穷位点，与整数符号 $\chi$ 组成二元组。对 $p\nmid N_1d$ 的素数，$\chi$ 读出 Frobenius 在二次域上的符号，将复共轭的作用分离后，$\chi p$ 读出其剩余的分圆作用。 [Lean 源码 · Frobenius 的两分量](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=36#L34)

### L39 Parameters.isCoprime_N₀_of_not_dvd

因 $N_0\mid N_1$，若素数 $p$ 不整除 $N_1$，也不整除 $N_0$。对素数，这等价于 $p$ 与 $N_0$ 互素，因此也给出整数中的互素条件。 [Lean 源码 · 底模数整除扩张模数](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=40#L38)

### L46 Parameters.frob_ext

令 $p\nmid N_1$，$\phi:\mathcal O_E\to R$，其中 $R$ 特征为 $p$。令 $c$ 是恒等或复共轭，并以 $e=1$ 或 $e=-1$ 分别表示这两种情形。考察等式

$$
\phi(\sigma_v x)=\phi(cx)^{p^n}\qquad(x\in\mathcal O_E).
$$

两边都是环同态，且 $\mathcal O_E=\mathbb Z[c_0,\zeta]$。因此只需检查 $c_0=(1+\omega)/2$ 与 $\zeta$。在 $\zeta$ 上，$c$ 送它到 $\zeta^e$，所以右侧就是 $\phi(\zeta^{e p^n})$。由于 $p$ 与 $N_1$ 互素，指数 $e p^n$ 命名的位点 $u$ 满足 $\sigma_u(\zeta)=\zeta^{e p^n}$。第一个条件就是 $\phi(\sigma_v\zeta)=\phi(\sigma_u\zeta)$。 [Lean 源码 · 只在两个整数环生成元上检查](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=51#L43) · [Lean 源码 · 用圆分特征标识别第一个条件](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=56#L52)

在 $c_0$ 上，$\sigma_v$ 固定它，而 $2c(c_0)-1=e\omega$。因 $2\mid N_1$、$p\nmid N_1$，这里 $p$ 为奇数。二次整数的 Frobenius 公式给出

$$
2\phi(c(c_0))^{p^n}-1=\chi_K(p)^n e\,\phi(\omega).
$$

左侧应等于 $2\phi(c_0)-1=\phi(\omega)$。因 $2$ 在 $R$ 中可逆，对 $c_0$ 的同态等式恰好等价于 $\chi_K(p)^n e\,\phi(\omega)=\phi(\omega)$。和 $\zeta$ 上的等式合起来，就等价于两个同态在整个整数环上相等。 [位点命名与圆分根上的作用](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l206-parametersgalofplace_placeofint_zeta) · [数学证明 · 二次整数上的迭代 Frobenius](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l54-quadfieldeq_map_c₀_pow_iff) · [Lean 源码 · 第二个生成元的等式](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=56#L52)

[Lean 源码](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=56#L46)

### L59 Parameters.frob_iff_eq_frobElem_pow

再设 $R$ 为整环，且 $p\nmid N_1d$。$\phi(\omega)^2=-d$ 非零，故可在第二个条件中消去 $\phi(\omega)$。因为 $p$ 奇、$\chi_K(p)$ 与 $e$ 都为 $\pm1$，所得条件正是 $e=\chi_K(p)^n$。

在特征 $p$ 中，因 $p\nmid N_1$，$X^{N_1}-1$ 的导数在它的根上不为零，所以各圆分因子没有公共根。$\phi(\zeta)$ 是 $\Phi_{N_1}$ 的根。若它的阶是 $N_1$ 的真因子，则它也属于某个真因子对应的圆分多项式，矛盾。所以它的阶仍为 $N_1$。第一个生成元条件于是说 $v$ 的圆分指数为 $e p^n\bmod N_1$。代入 $e=\chi_K(p)^n$，即 $v$ 为整数 $\chi_K(p)p$ 所命名位点的第 $n$ 次幂。将两个条件合起来得到

$$
(v,e)=\bigl(\operatorname{placeOfInt}(\chi_K(p)p),\,\chi_K(p)\bigr)^n.
$$

反过来，这个群等式也给出两个生成元条件。 [Lean 源码 · 保持本原性、消去二次生成元并识别群元素](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=69#L58)

### L77 Parameters.smul_eq_iff_exists_frobElem_pow

设 $w$ 在 $p\nmid N_1d$ 上方，$\pi:\mathcal O_E\to k_w$ 是剩余映射。若 $\sigma_v^{-1}(w)=c^{-1}(w)$，则 $\sigma_v c^{-1}$ 保持 $w$，所以诱导 $k_w$ 的 $\mathbb F_p$-自同构。有限域的所有这类自同构都是 $x\mapsto x^{p^n}$。令它作用在 $\pi(cx)$ 上，得到 $\pi(\sigma_v x)=\pi(cx)^{p^n}$。由上一条，$(v,e)$ 是 Frobenius 元的幂。

反之，Frobenius 幂的等式推出上述剩余域等式。因 Frobenius 幂单射，$\sigma_v(x)$ 在 $w$ 中恰当且仅当 $c(x)$ 在 $w$ 中，得到两个素理想逆像相等。 [Lean 源码 · 从保持素理想得到剩余域作用，并取核作逆推](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=84#L73)

### L88 Parameters.q_eq_pow

设 $f=[k_w:\mathbb F_p]$，已知 $Nw=p^f$，而 $f$ 整除 $n$ 恰等价于第 $n$ 次 Frobenius 作用为恒等。在上面的剩余域公式中取 $v=1$、$c=\mathrm{id}$。第 $n$ 次作用为恒等又等价于 Frobenius 群元素的第 $n$ 次幂是单位元，因此 $f$ 就是这个群元素的阶。 [数学证明 · 剩余次数决定有限域 Frobenius 的阶](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l31-finplaceexists_q_eq_pow) · [Lean 源码 · 比较两种恒等幂的整除条件](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=91#L86)

### L94 Parameters.natCast_notMem_sq

若 $p\in w^2$，通过不同理想的整除准则有 $w\mid\mathfrak D_{E/\mathbb Q}$。又 $N_1d\in\mathfrak D_{E/\mathbb Q}$，所以 $N_1d\in w$。在特征 $p$ 的剩余域中，这说明 $p\mid N_1d$，与假设矛盾。 [数学证明 · 理想平方与不同理想](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l47-dvd_differentideal_of_mem_sq) · [Lean 源码 · 由 $p\in w^2$ 推出矛盾](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=95#L93)

### L100 Parameters.intValuation_p

已知 $p\in w$ 且 $p\notin w^2$，故 $\operatorname{ord}_w(p)=1$。源码所用乘法赋值为 $\exp(-\operatorname{ord}_w)$，所以它在 $p$ 处取 $\exp(-1)$。 [Lean 源码 · 在理想幂中计算赋值](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=101#L97)

### L105 Parameters.exists_smul_eq_or_star

在 Galois 扩张 $E/\mathbb Q$ 中，Galois 群在 $p$ 上方的位点上传递，故可选一个自同构，其逆像作用把 $w$ 送到 $w'$。该自同构在 $K$ 上的限制为恒等或复共轭。若固定 $K$，它就是某个 $\sigma_v$。若限制为共轭，与 $E$ 的复共轭复合后即固定 $K$，所以 $w'$ 是某个 $v\cdot w$ 的共轭。 [Lean 源码 · 素理想上的传递性与在底域上的两种限制](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=110#L103)

## 惰性素数与完全分裂的素数

### L112 Parameters.not_dvd_N₁_mul_d_of_inert

若 $\chi_K(p)=-1$，则 $p\ne d$，因为 $\chi_K(d)=0$。也有 $p\nmid N_1$，因为整除 $N_1$ 的素数的 $\chi_K$ 值为 $1$。所以素数 $p$ 不整除 $N_1d$。 [Lean 源码 · 用两个不同的特征标值排除两类因子](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=113#L112)

### L119 Parameters.smul_eq_iff_inert

若 $\chi_K(p)=-1$，Frobenius 元为 $(\operatorname{placeOfInt}(-p),-1)$。固定 $w$ 对应第二分量为 $1$。一个幂的第二分量为 $1$ 恰当且仅当指数为偶数，所以 $v$ 需为第一分量的某个偶次幂，反之也成立。 [Lean 源码 · 在分解群条件中取第二分量为 $1$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=120#L117)

### L124 Parameters.smul_eq_star_iff_inert

将 $w$ 送到其共轭对应第二分量为 $-1$。同一个 Frobenius 元的幂只有在指数为奇数时具有该第二分量，故 $v$ 恰是 $\operatorname{placeOfInt}(-p)$ 的某个奇次幂。 [Lean 源码 · 在分解群条件中取共轭分量](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=125#L122)

### L129 Parameters.q_eq_inert

在直积群中，一个元素的阶是两个分量的阶的最小公倍数。此处第二分量 $-1$ 阶为 $2$，故若第一分量的阶为 $o$，则 $Nw=p^{\operatorname{lcm}(o,2)}$。 [Lean 源码 · Frobenius 阶和直积的最小公倍数](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=130#L127)

### L137 Parameters.chiK_eq_one_of_modEq_one

若 $p\equiv1\bmod N_1d$，则它模 $d$ 也为 $1$。$\chi_K$ 是模 $d$ 的特征标，在剩余类 $1$ 处为 $1$。 [Lean 源码 · 对 $d$ 降模](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=137#L136)

### L139 Parameters.not_dvd_N₁_mul_d_of_modEq_one

若素数 $p\mid N_1d$，把 $p\equiv1\bmod N_1d$ 再降到模 $p$，将得到 $0\equiv1\bmod p$，矛盾。 [Lean 源码 · 将同余降到假定整除模数的 $p$](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=140#L139)

### L144 Parameters.frobElem_eq_one

由 $p\equiv1\bmod N_1d$，Frobenius 元的第二分量是 $\chi_K(p)=1$，第一分量是模 $N_1$ 取类 $1$ 所对应的单位位点。所以整个元素是单位元。 [Lean 源码 · 分别计算 Frobenius 的两个分量](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=145#L143)

### L151 Parameters.smul_ne_star

如果 $v\cdot w=\bar w$，则 $(v,-1)$ 必是 Frobenius 元的幂。但 Frobenius 是单位元，任一幂的第二分量都为 $1$，矛盾。 [Lean 源码 · 单位 Frobenius 没有共轭分量](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=152#L149)

### L154 Parameters.smul_eq_self_iff_eq_one

$v$ 固定 $w$ 等价于 $(v,1)$ 是 Frobenius 元的幂。这里 Frobenius 为单位，故等价于 $v=1$。 [Lean 源码 · 固定位点的条件归结为单位群元素](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=155#L154)

### L158 Parameters.q_eq_of_modEq_one

Frobenius 是单位元，阶为 $1$，把这个阶代入 $Nw=p^{\operatorname{ord}(\mathrm{Frob}_p)}$ 得 $Nw=p$。 [Lean 源码 · 代入阶为 $1$ 的范数公式](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=158#L157)

### L164 Parameters.star_mem_iff

设 $a\bar a=pc$，$(p,c)=1$，且 $w$ 在 $p\equiv1\bmod N_1d$ 上方。因为 $p\in w$ 且 $w$ 为素理想，$a,\bar a$ 至少一个在 $w$。若两者都在，其乘积在 $w^2$。但 $c$ 在 $w$ 处是单位，而 $p$ 的赋值恰为一次，所以 $pc$ 不在 $w^2$。因此二者中恰有一个在 $w$。 [Lean 源码 · 用素理想性及 $p$ 的赋值排除同时整除](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=166#L162)

### L170 Parameters.intValuation_eq_of_mul_star

若 $a\in w$，由上一条 $\bar a\notin w$，故 $\operatorname{ord}_w(\bar a)=0$。而 $\operatorname{ord}_w(pc)=1+0=1$。对 $a\bar a=pc$ 取赋值，得到 $\operatorname{ord}_w(a)=1$，对应乘法赋值 $\exp(-1)$。 [Lean 源码 · 对乘积等式取赋值](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=172#L168)

### L178 Parameters.nonempty_infinitePlace_equiv_finPlace

取任一个 $p$ 上方的有限位点 $w_0$。上面的传递性说明所有 $p$ 上方的位点都出现在 $v\cdot w_0$ 或 $\overline{v\cdot w_0}$。稳定子平凡保证 $v\mapsto v\cdot w_0$ 单射，而没有 $v$ 把 $w_0$ 送到 $\bar w_0$，所以不同 $v$ 对应不同的共轭对。对每对共轭位点，由 $a,\bar a$ 的整除互斥性，恰有其中一个包含 $a$。把 $v$ 映到该成员，便得到无穷位与同时包含 $a$、$p$ 的有限位点的双射。 [Lean 源码 · 从每个共轭对选包含 $a$ 的位点并检查双射](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=183#L176)

## 有限 idèle 与自对偶性

### L192 Parameters.valuation_map_relDifferentGen

设 $f$ 是整数环的单射自同态，$y=\Phi_{N_1}'(\zeta)$。因 $f$ 固定整数系数，有 $f(y)=\Phi_{N_1}'(f(\zeta))$。单射性保持单位根的阶，所以 $f(\zeta)$ 仍是本原 $N_1$ 次根。相对不同理想的生成定理对两个根都适用，故 $(f(y))=(y)$。生成同一主理想的元素在每个有限位点的赋值相同。 [数学证明 · 任一本原根的导数生成相对不同理想](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l299-parametersreldifferent_spec) · [Lean 源码 · 单射保持本原性及主理想](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=196#L189)

### L200 Parameters.α

记 $A=\{w:c_0\in w\}$，令 $e_A$ 为这些位点的幂等指标。在有限 adèle 环中，$e_A$ 与 $1-e_A$ 是互补幂等元。因此 $x\mapsto e_Ax+(1-e_A)$ 是保 $1$ 的乘法映射，将非零的整元 $y$ 的对角单位送成另一个单位。取该单位的逆，就构成有限 idèle $\alpha$。逐位点看，$\alpha_w=y_w^{-1}$ 当 $w\in A$，其余处为 $1$。 [Lean 源码 · 用幂等指标在两组位点上拼接单位](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=202#L198)

### L207 Parameters.inv_α_mem

$\alpha^{-1}$ 的各分量是 $y$ 或 $1$。两者都是整元，所以 $\alpha^{-1}$ 在每个有限位点都整，即属于 $\widehat{\mathcal O}_E$。 [Lean 源码 · 逐位点验证逆 idèle 整性](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source#L207)

### L211 Parameters.v_alpha_mul_relDifferentGen

因为 $c_0+\bar c_0=1$，没有素理想同时包含 $c_0,\bar c_0$。在 $w$ 包含 $c_0$ 的情形，$\alpha$ 用 $y^{-1}$ 而 $\bar\alpha$ 为 $1$，所以 $\alpha\bar\alpha y$ 的分量为 $1$。在 $w$ 包含 $\bar c_0$ 的情形，分量为 $y/\bar y$，由共轭下的主理想不变性，它的赋值也为单位赋值。

若 $w$ 不含两者中的任何一个，假设 $y\in w$。由 $y\mid N_1$ 有 $N_1\in w$。其剩余特征 $p$ 整除 $N_1$，因而整除 $(d+1)/4$。于是 $c_0\bar c_0=(d+1)/4\in w$，由素理想性至少一项属于 $w$，矛盾。因此在该情形 $y$ 是局部单位。综上对每个 $w$，$\alpha\bar\alpha y$ 的分量都是单位。 [相对不同理想的生成元整除圆分模数](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l319-parametersreldifferentgen_dvd_n%E2%82%81) · [Lean 源码 · 比较两组共轭位点以及两者之外的位点](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=217#L209)

### L219 Parameters.N₁_mul_α_mem

$N_1\alpha$ 在 $w\in A$ 处等于 $N_1/y$，在其他位点等于 $N_1$。因 $y\mid N_1$，这两种取值在对应完备化的整数环中都整，故 $N_1\alpha\in\widehat{\mathcal O}_E$。 [Lean 源码 · 将不同理想生成元的整除式用于每个分量](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=220#L219)

### L225 Parameters.instWeilDataE

令 $\omega=\sqrt{-d}$、$y=\Phi_{N_1}'(\zeta)$、$j=-1/\omega$，有限 idèle 取上面的 $\alpha$。构造的 Weil 数据要求 $j$ 纯虚，各指定嵌入的虚部为正，$(1-j^{-1})/2$ 为整元，且有限加性特征对应的整格自对偶。还需取得分裂特征标及其在共轭不动位点的取值。 [Weil 数据的各项条件](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l30-weildata)

**无穷处条件与有限赋值。** 因 $\bar\omega=-\omega$，有 $\bar j=-j$。各指定嵌入在 $K$ 上取原值，所以 $\Phi_v(j)=i/\sqrt d$，虚部为正。再由 $j^{-1}=-\omega$ 得 $(1-j^{-1})/2=c_0$，是整元。有限处 $\alpha\bar\alpha y$ 的分量为单位，因此 $j\alpha\bar\alpha$ 的赋值等于 $(y\omega)^{-1}$ 的赋值。由 $\mathfrak D_{E/\mathbb Q}=(y\omega)$，这正为 $\exp(\operatorname{ord}_w\mathfrak D_{E/\mathbb Q})$，满足自对偶的赋值条件。 [Lean 源码 · 以纯虚元和不同理想检查自对偶及整性](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=243#L238)

**取分裂特征标。** 已有定理要求每个单位根 $\xi\in E$ 都能写成 $\delta/\bar\delta$，其中 $\delta\in\mathcal O_E^\times$ 且 $N_{E/K}(\delta)=1$。令 $m=N_1/4$、$i_0=\zeta^m$，它是四次本原单位根。取 $u=i_0(\zeta-1)$。圆分范数公式给出 $N_{E/K}(\zeta)=1$、$N_{E/K}(\zeta-1)=\Phi_{N_1}(1)=1$。后一等式用到 $N_1$ 同时被 $2,3$ 整除，所以不是素数幂。因而 $N_{E/K}(u)=1$，这个整元是单位。 [Lean 源码 · 将相对范数化为圆分多项式在 $1$ 的值](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=234#L222)

由 $\bar i_0=-i_0$、$\bar\zeta=\zeta^{-1}$，

$$
\bar u=(-i_0)(\zeta^{-1}-1)=\zeta^{-1}u.
$$

$E$ 中的单位根全为 $\zeta^k$。取 $\delta=u^k$，则 $\delta/\bar\delta=\zeta^k$，且 $N_{E/K}(\delta)=1$，等价于所选复嵌入的乘积为 $1$。于是可用分裂特征标存在定理。最后，CM 范数定理给出它在每个 $w=\bar w$ 的一致化元上取值 $-1$，从而得到 $E$ 的 Weil 数据。 [圆分根的幂给出全部单位根](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l239-parametersexists_zeta_pow_eq) · [引用引理 · 从单位根的比取得分裂特征标](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean#l19-nonempty_splittingchar) · [引用引理 · 共轭不动位点的特征标值](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l35-exists_eq_principalidele_mul_norm) · [Lean 源码 · 用 $u^k$ 验证单位根条件](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=243#L233)

[Lean 源码](/?file=src%2FNew%2FData%2FWeilDataOfE.lean&view=source&end=243#L225)
