# 真空的 Fourier 展开及整缩放

## 有限模数上的 Fourier 展开

### L19 isAdmissibleComb_name

设 $\mathfrak m$ 是模数理想，$R=\mathcal O_E/\mathfrak m$，$\mathbf m$ 是局部生成它的有限 idèle，$\psi'$ 是 $R$ 上的本原加性特征。把模数上的函数 $\Psi:R^n\to\mathbb C$ 展开为

$$
\Psi(x)=
\sum_{a\in R^n}\Psi(a)\,
\frac{1}{|R|^n}\sum_{b\in R^n}\psi'(-a\cdot b)\psi'(x\cdot b).
$$

内和在 $x=a$ 时等于 $|R|^n$。若 $x\ne a$，本原性保证 $b\mapsto\psi'((x-a)\cdot b)$ 非平凡，于是内和为零。故 Fourier 展开逐点成立。 [引用引理 · 本原加性特征](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l172-modulusprimaddchar_reduction "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 写下 Fourier 展开并用正交性验证](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=39#L25)

设 $v$ 是把 $u$ 投影到模数位点处的真空所得的向量。对每个 $b$ 取一个整提升 $\tilde b$。对 Fourier 项 $\psi'(x\cdot b)$，有限取名算子给出平移后的 $v$，其平移向量为

$$
t_b=\overline{\mathbf 1_{\operatorname{supp}\mathfrak m}\,\mathbf m^{-1}\tilde b}.
$$

另一个因子 $\psi'(-a\cdot b)$ 是有限阶相位，可并入平移项的系数。若整阿代尔 $d$ 满足 $dq\equiv0\bmod\mathfrak m$，则在模数支撑上的位点 $w\nmid q$，$d_w/\mathbf m_w$ 整，因为 $q$ 是当地单位。因此逐位点有 $\bar d\,t_b$ 在 $q$ 外整，所需的平移支撑条件成立。 [引用引理 · Fourier 特征对应投影后的平移](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l182-modulusname_char_eq_translate_projon) · [Lean 源码 · 从模数消去条件验证 $\bar d\,t_b$ 的整性](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=37#L32)

若 $gq\in\mathfrak m$，则 $\mathrm N\mathfrak m=|R|$ 整除 $|\mathrm N_{E/\mathbb Q}(gq)|=\mathrm N(g)q^{[E:\mathbb Q]}$。这里 $\mathrm N(g)$ 是主理想 $(g)$ 的绝对范数，零理想的范数按约定为 $0$。因此 $|R|^n$ 整除 $\mathrm N(g)^nq^{n[E:\mathbb Q]}$，所以内层平均的系数乘 $\mathrm N(g)^n$ 后在 $q$ 外整。它有 $|R|^n$ 项，每项及其任一复共轭的模为 $|R|^{-n}$，模的总和为 $1$。外层系数 $\Psi(a)$ 在 $q$ 外整，且当要求大小界时，其共轭模的总和不超过 $B$。复合两层，得到分母参数 $\mathrm N(g)^n$ 和大小参数 $B$。 [数学证明 · 整除关系控制层外分母](/proof/notes?file=src%2FNew%2FSeesaw%2FIntegralAway.lean#l21-div_mem_integralaway) · [数学证明 · 复合有限组合的规则](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l32-isadmissiblecombbind) · [Lean 源码 · 将范数整除和 Fourier 平均用于分母及大小](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=34#L28)

[Lean 源码](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=39#L19)

## 从秩一真空取得任意秩的缩放

### L43 Parameters.vacuumScale

在共轭生成元定理的秩一标准空间上，选使真空取值整且共轭有界的非零标量，记为 $\kappa_0$。[Lean 源码 · 秩一取值的选择](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=44#L41)

### L49 Parameters.intVacuum

若空间秩为 $n$，定义归一化有限真空 $\theta^\circ=\kappa_0^n\,\mathrm{vac}$。乘方与把 $n$ 个秩一真空取张量积一致。[Lean 源码 · 缩放的定义](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=49#L48)

### L53 Parameters.integralAfter

给定基域整数 $\delta$ 和一组有限位点，取所有满足 $\delta x_i$ 在这些位点逐坐标整的有限阿代尔向量。各局部整数环对加法及取负封闭，故这些向量构成加法子群。 [Lean 源码 · 逐坐标的局部整性](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=55#L51)

### L59 Parameters.standardData

在固定嵌入 $\iota_p$ 下，用 $\delta x$ 在 $p$ 上方整的 Heisenberg 平移 $\rho(\alpha x)\theta^\circ$ 在赋值环上取线性张成。所得模是参数 $\delta$ 的标准有限数据。[Lean 源码 · 标准模的生成元](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=60#L57)

### L63 Parameters.kappa₀_ne_zero

共轭 jet 的生成元定理对秩一标准空间提供一个非零复数 $c$，使 $c\,\mathrm{vac}$ 具有指定的局部整性与复上界。$\kappa_0$ 定义为选出的这个 $c$，故非零。 [引用引理 · 秩一情形的非零缩放及其界](/proof/notes?file=src%2FNew%2FCurve%2FConjugateGenerator.lean#l26-parametersexists_isjetconjugate_generator) · [Lean 源码 · 选择 $\kappa_0$ 并取得非零性](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=63#L41)

### L69 Parameters.intVacuum_finVec_eq_prod

在秩 $n$ 的标准空间中，真空在有限向量 $x$ 上的值是各坐标的秩一真空值的积。把 $\kappa_0^n$ 也写成每个坐标一个 $\kappa_0$ 的乘积，得到

$$
\kappa_0^n\,\mathrm{vac}_V(x)=\prod_i\bigl(\kappa_0\,\mathrm{vac}_1(x_i)\bigr).
$$

[Lean 源码 · 将标准空间真空分解成秩一因子](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=72#L67)

### L77 Parameters.norm_intVacuum_le

对任一固定 $K$ 的复自同构 $\sigma$，将它作用到上述乘积。秩一的缩放结论给出每个因子的共轭模至多 $e^{C N_1^2}$，其中 $C$ 是生成元定理的常数。故整个乘积的共轭模至多 $(e^{C N_1^2})^n$。 [Lean 源码 · 按坐标使用秩一共轭上界并取积](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=80#L74)

### L84 Parameters.norm_intVacuum_le_one

对给定的 $p$ 进嵌入，秩一缩放结论给出每个因子 $\kappa_0\,\mathrm{vac}_1(x_i)$ 的 $p$ 进模至多为 $1$。因此整个乘积的 $p$ 进模至多为 $1$。 [Lean 源码 · 用各坐标的局部整性得到乘积的局部整性](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=86#L82)

### L90 Parameters.norm_dataInner_le

设 $V$ 是标准空间，且 $|f(\operatorname{finVec}(x))|\le M$ 对任意有限向量成立。考虑无穷部分来自对角 $E^n$ 的稠密集合。对其中的点，减去适当的有理向量得到无穷部分为零的点。$\mathcal S(V)$ 的函数在这种有理平移下只乘一个单位模因子，所以在该稠密集上也有 $|f|\le M$。连续性将这个界推广到所有点。内积 $\langle f,f\rangle$ 是商空间上 $|f|^2$ 的归一化积分，故其模至多为 $M^2$。 [引用引理 · 有理平移只改变相位，且内积为商空间平均](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l175-spaceapply_vecatpoint_add "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 在稠密集上归约到有限向量并估计平均](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=95#L90)

### L97 Parameters.exists_intVacuum_ne_zero

若缩放真空在所有有限向量上都为零，由 $\kappa_0\ne0$，未缩放的真空在这些点也都为零。将内积估计用于 $M=0$，得到 $\langle\mathrm{vac},\mathrm{vac}\rangle=0$。但真空的内积已归一为 $1$，矛盾。因此存在有限向量使缩放真空的值非零。 [引用引理 · 真空的单位内积](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l199-spacedatainner_vacelem_vacelem) · [Lean 源码 · 将内积估计用于零上界并取逆否](/?file=src%2FNew%2FCurve%2FIntegralVacuum.lean&view=source&end=98#L97)
