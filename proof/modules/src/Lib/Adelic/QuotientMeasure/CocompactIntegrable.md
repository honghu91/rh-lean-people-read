# 商空间的分层积分、轨道展开与字符抵消

对离散子群 $\Gamma\subset G$，将 $\Gamma\backslash G$ 上的积分写成在 $G$ 上乘一个沿 $\Gamma$ 轨道和为一的截断。被积函数左 $\Gamma$ 不变时，积分与截断的选择无关。这里依次用这种展开搬移商测度、拆开轨道和，再证明含非平凡相位的商积分消失。 [数学证明 · Weil 展开公式与离散子群的商积分](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean)

[数学证明 · 截断归一与商测度的定义](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FSubgroupIntegral.lean#l46-subgroupqms)

## 推前与分层积分

### L28 exists_integral_quotMeasure_push

设 $\pi:H\to G$ 连续满射，两个群分别有双侧不变 Haar 测度 $\nu,\mu$。离散子群 $\Lambda\subset H$、$\Gamma\subset G$ 满足 $\pi(\Lambda)\subseteq\Gamma$。把 $\Lambda\backslash H$ 的商测度和 $\Gamma$ 的计数测度通过 $(h,\gamma)\mapsto\gamma\pi(h)$ 送到 $G$，所得测度记为 $M$。对非负可测 $f$，它对 $f$ 的积分为

$$
\int_{\Lambda\backslash H}\sum_{\gamma\in\Gamma} f(\gamma\pi(h))\,dh .
$$

被积和左 $\Lambda$ 不变，因为 $\pi(\Lambda)\subseteq\Gamma$。若将 $f$ 的参数右乘 $a\in G$，用满射性选 $b\in H$ 使 $\pi(b)=a$，上述和便改在 $hb$ 上取值。商积分右平移不变，所以 $M$ 右不变。原乘积测度可写成可数个有限测度的和，而推前保持每个分量测度有限，并与可数和交换。因此 $M$ 也可写成可数个有限测度的和。由此类右不变测度与 Haar 测度的比例定理，$M=d\mu$，其中 $d$ 是非负扩展实数。 [数学证明 · 商积分的右平移](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l168-identdistrib_orbitmeasure_mul_right) · [数学证明 · 右不变测度与 Haar 测度成比例](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l205-exists_eq_smul_haar) · [Lean 源码 · 将 $\Gamma$ 计数轨道与推前扩展为右不变测度](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=34#L28)

对左 $\Gamma$ 不变的可测 $F$，重新沿 $\Gamma$ 展开表明 $F\circ\pi$ 在 $\Lambda\backslash H$ 上的分布，与 $F$ 在 $M$ 所诱导的 $\Gamma$ 商测度上的分布相同。由于商测度从固定截断乘底测度而来，后者是原来 $\Gamma\backslash G$ 商测度乘 $d$。对于 Lean 的总定义 Bochner 积分，乘非负扩展实测度系数对应乘实数 $d.\mathrm{toReal}$。故取 $c=d.\mathrm{toReal}$ 即得 $\int_{\Lambda\backslash H}F\circ\pi=c\int_{\Gamma\backslash G}F$。 [引用引理 · 保测展开传递不变函数的分布](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l21-identdistrib_orbitmeasure_of_unfold) · [Lean 源码 · 沿 $\Gamma$ 再取商并对分布相同的函数积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=36#L35)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=36#L28)

### L41 integral_quotMeasure_stages

设 $i:H\to G$ 单射且 $i(\Lambda)=\Gamma$，并且 $(z,h)\mapsto i(h)T(z)$ 将 $m\times\nu$ 推前为 $\mu$。先沿 $\Lambda$ 展开 $\nu$，把 $h$ 写成 $\lambda h_0$，其中 $h_0$ 以 $\Lambda\backslash H$ 的商测度积分。原来的保测乘法成为 $(z,h_0,\lambda)\mapsto i(\lambda)i(h_0)T(z)$。双射 $\lambda\mapsto i(\lambda)$ 将 $\Lambda$ 的计数测度推前为 $\Gamma$ 的计数测度。沿 $\Gamma$ 展开商测度，得到 $F$ 在 $\Gamma\backslash G$ 上的分布等于 $(z,h_0)\mapsto F(i(h_0)T(z))$ 在外层和内层的乘积测度上的分布。因 $F$ 在商上可积，后一个函数也可积。由 Fubini， [双射保持计数测度的证明](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l30-measurepreserving_count)

$$
\int_{\Gamma\backslash G}F
=\int_Z\left(\int_{\Lambda\backslash H}F(i(h_0)T(z))\,dh_0\right)dm(z),
$$

且括号内的函数在 $m$ 下可积。 [Lean 源码 · 逐层展开后用同分布和 Fubini](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=49#L38)

### L54 exists_integral_stages_eq_mul

设 $i:L\times H\to G$ 为闭嵌入，$L,H$ 的 Haar 测度双侧不变。令 $\Gamma=i(\{1\}\times\Lambda)$，$m$ 为 $i(L\times H)$ 在 $G$ 上展开时的轨道测度。闭子群的左作用是适当作用，因此有归一化截断。按上一条分层积分，先在 $G$ 上沿 $L\times H$ 展开，再沿 $H$ 取离散子群 $\Lambda$ 的商。于是

$$
\int_{\Gamma\backslash G}F=\int A(g)\,dm(g),\qquad
A(g)=\int_L\int_{\Lambda\backslash H}F(i(l,h)g)\,dh\,dl .
$$

函数 $A$ 在 $m$ 下可积，并且在 $g$ 左乘 $i(k)$ 后保持。后一点用 $L$ 的右 Haar 不变性、以及 $H$ 的商积分对右乘的保持。 [Lean 源码 · 取闭乘积子群的轨道测度并分层展开](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=72#L54)

假设对每个 $g$ 可取 $k$ 使 $A(i(k)g)=\rho(g)c$。于是 $A(g)=\rho(g)c$。若 $c=0$，结论直接成立。若 $c\ne0$，则 $\rho=A/c$ 在 $m$ 下可积，且 $\rho$ 沿 $i(L\times H)$ 轨道不变。此时 $\int\rho\,dm$ 必非零。否则由 $\operatorname{Re}\rho\ge0$，$\operatorname{Re}\rho=0$ 在 $m$ 下几乎处处成立。这个性质沿轨道稳定，故由轨道展开和 Haar 测度在开集上的正性，它在 $G$ 的一个稠密子集上成立。这与题设 $\operatorname{Re}\rho$ 在某个点的整个邻域内非零矛盾。因而可以统一取 $R$ 为 $\int\rho\,dm$ 在非零时的值，零值时约定 $R=1$。于是对每个满足前提的 $F,c$，都有 $\int_{\Gamma\backslash G}F=Rc$。 [引用引理 · 轨道测度下的稳定性质几乎处处成立则在群上稠密](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l82-dense_of_ae_orbitmeasure) · [Lean 源码 · 用非负实部和稠密性排除零比例](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=76#L73)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=76#L54)

## 按块和轨道展开

### L91 hasSum_integral_of_lintegral

设可数族 $k_y$ 几乎处处强可测，且 $\int\sum_y|k_y|\,d\nu<\infty$。Tonelli 给出 $\sum_y\int|k_y|<\infty$，所以每个 $k_y$ 可积，且积分数列绝对可和。绝对可积的级数可逐项积分，得到 $\sum_y\int k_y=\int\sum_yk_y$，亦即这些积分的级数以右边为和。 [Lean 源码 · 用 Tonelli 取得绝对可和性并交换积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=95#L89)

### L106 integral_tsum_block

设离散群 $\Lambda$ 通过单射 $i$ 识别为 $\Gamma$，作用于可数集 $Y$。给定块 $C$，使对 $y\in C$，$\lambda y\in C$ 当且仅当 $i(\lambda)\in S$，其中 $S\subseteq\Gamma$。记 $D$ 为 $C$ 的所有平移之并，并设 $k_{\lambda y}(i(\lambda)x)=k_y(x)$。对 $\Gamma/S$ 取左陪集代表 $\mathcal R$，将它们通过 $i$ 作用到 $Y$。每个 $y\in D$ 唯一写成 $\gamma y_0$，其中 $\gamma\in\mathcal R$、$y_0\in C$。确实两个表示之商会把 $C$ 中一点仍送到 $C$，故在 $S$ 中，两代表相同。 [Lean 源码 · 用块稳定条件识别可取的群指标为一个陪集](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=122#L109)

给 $\Gamma$ 取计数截断 $\beta_\Gamma$，置 $\beta_S(x)=\sum_{\gamma\in\mathcal R}\beta_\Gamma(\gamma x)$。它沿 $S$ 的和为一，因为 $\gamma s$ 遍历 $\Gamma$。对任意非负可测的标量测试函数 $f$，用上述表示展开左侧和。等变性使 $f(k_{\gamma y_0}(x))=f(k_{y_0}(\gamma^{-1}x))$。令 $x=\gamma x'$，左 Haar 测度不变，于是

$$
\int_G\beta_\Gamma(x)\sum_{y\in D} f(k_y(x))\,d\mu(x)
=\int_G\beta_S(x')\sum_{y_0\in C} f(k_{y_0}(x'))\,d\mu(x').
$$

两侧的和分别在 $\Gamma$ 和 $S$ 的左作用下不变，故这就是两种商空间中，配上指标计数测度后的核分布等式。取 $f=|\cdot|$，可知任一边的绝对积分有限时两边都有限。于是可对核本身交换求和与积分，得到 $\int_{\Gamma\backslash G}\sum_D k_y=\int_{S\backslash G}\sum_C k_y$，也得到将左边逐项积分后的同一式。 [引用引理 · 商积分与截断的选择无关](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l55-identdistrib_orbitmeasure) · [Lean 源码 · 由核的分布等式推出绝对可积和逐项积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=126#L111)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=126#L106)

### L132 integral_tsum_orbit

取 $C=\{y\}$，$D$ 为 $y$ 的轨道，$S$ 为其稳定子在 $\Gamma$ 中的像。等变性直接给出 $k_y$ 左 $S$ 不变，块条件也正是稳定子的定义。若整个 $Y$ 上的绝对积分和有限，限制到 $D$ 仍有限。若 $k_y$ 在 $S$ 商上可积，则从块一侧满足绝对可积条件。两种情形都可用上一条，得到轨道和的 $\Gamma$ 商积分等于单项 $k_y$ 的 $S$ 商积分，且左边可以逐项积分。 [Lean 源码 · 把块选成单点并识别其稳定子](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=136#L128)

## 商积分的消失及紧性

### L148 integral_quotMeasure_eq_zero_of_mean

设 $\Gamma\subset H\subset G$，$H$ 闭，$\Gamma$ 离散，$F$ 连续且左 $\Gamma$ 不变。令 $\kappa$ 为概率测度，每个 $x$ 处有可测的右平移 $j(x,b)\in H$。设这些平移将 $H$ 的 Haar 测度推前为 $d$ 倍，且

$$
\int F(s j(x,b)x)\,d\kappa(b)=a F(sx)
$$

对所有 $s\in H,x\in G$ 成立，其中 $a\ne d$。若 $\int_{\Gamma\backslash G}F\ne0$，则 $F$ 在该商测度下可积。用闭子群 $H$ 的截断作第一次展开，再用 $\Gamma$ 在 $H$ 中的计数截断作第二次展开。第一次的截断按 Haar 逆测度归一，这样乘法仍把截断测度与左 Haar 的乘积送到 $G$ 的 Haar 测度。因此存在 $x$，使

$$
M_x=\int_{\Gamma\backslash H}F(sx)\,ds\ne0.
$$

[引用引理 · 左群作用下的截断乘积测度](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l39-measurepreserving_smul_prod) · [Lean 源码 · 分层展开并选取非零的内层积分](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=158#L148)

固定这个 $x$。右平移与左 $\Gamma$ 作用交换，故它在 $H$ 上的测度因子 $d$ 也适用于左不变函数的商积分。对每个 $b$，$F(s j(x,b)x)$ 的商绝对积分为 $d$ 倍原绝对积分，后者有限。由于 $\kappa$ 是概率测度，乘积上的绝对积分有限，可以交换两次积分。先对 $s$ 积分再对 $b$ 积分得到 $dM_x$，反过来由平均假设得到 $aM_x$。因 $M_x\ne0$，必有 $a=d$，矛盾。因此原商积分为零。 [数学证明 · 保测或缩放映射如何传递商上的分布](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l153-identdistrib_orbitmeasure_comp) · [Lean 源码 · 验证绝对可积并用 Fubini 比较两种乘数](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=165#L159)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=165#L148)

### L169 integral_quotMeasure_eq_zero_of_twist

设 $F(uy)=cF(y)$ 对所有 $y$ 成立，$|c|=1$ 且 $c\ne1$。定义

$$
\psi(s,y)=\operatorname{dist}\bigl(F(suy),cF(sy)\bigr).
$$

令 $H$ 为在 $s$ 变量左乘下固定 $\psi$ 的子群。由连续性，$H$ 是闭子群。$F$ 左 $\Gamma$ 不变，故 $\Gamma\subseteq H$。又 $\psi(us,y)=|c|\psi(s,y)=\psi(s,y)$，因此 $u\in H$。对任意 $s\in H$，$\psi(s,y)=\psi(1,y)=0$，所以 $F(suy)=cF(sy)$。在 $H$ 中取集中于 $u$ 的点质量作为概率平均。右乘 $u$ 将 Haar 测度按一个非负实数 $d$ 缩放。因为 $c$ 在单位圆上且不同于一，必有 $c\ne d$。上一条以 $a=c$ 应用，得到 $\int_{\Gamma\backslash G}F=0$。 [Lean 源码 · 以距离函数构造闭稳定子，再将相位作为平均特征值](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=177#L167)

### L181 integrable_of_cocompact

若 $\Gamma$ 余紧，取一个与每条左 $\Gamma$ 轨道相交的紧集 $K$。连续函数 $F$ 在 $K$ 上有界，又在每条轨道上恒定，故在全空间有界。连续性给出可测性，于是对任何有限测度都可积。 [Lean 源码 · 把紧集上的上界沿轨道传到全空间](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=184#L181)

### L186 cocompact_prod

若紧集 $K,L$ 分别与 $\Gamma$ 和 $\Delta$ 的每条左轨道相交，则紧集 $K\times L$ 与乘积子群 $\Gamma\times\Delta$ 的每条轨道相交。故两个余紧子群的乘积仍余紧。 [Lean 源码 · 取两个紧轨道代表集的乘积](/?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean&view=source&end=187#L186)
