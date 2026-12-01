# 权重同余、超度量一致逼近与 Hecke 特征值

### L40 stoneWeierstrass_ultrametric

设 $X$ 为非空紧空间，$N$ 是超度量域 $k$ 上连续函数空间的子模。设对每个 $a\in X$，有 $d\in N$ 在所有乘子取值与 $a$ 相同的点上与 $\varphi$ 一致。反设精度 $\epsilon>0$ 无法达到。令 $B$ 为范数至多 $1$ 的乘子环，考虑其中使 $w\varphi\in N+\overline B(0,\epsilon)$ 的 $w$。闭球受 $B$ 乘法保持，所以这是理想。因为单位不在理想中，它包含于某极大理想 $\mathfrak m$。令 $Z=\bigcap_{f\in B\setminus\mathfrak m}\{x:|f(x)|=1\}$，这是闭集。

若 $|g|\le r$ 于 $Z$ 且 $r>0$，可取 $f\notin\mathfrak m$ 使 $\|fg\|\le r$。在 $Z$ 上用乘子 $1$。在外部每一点，取一个该点模小于 $1$ 的乘子，升幂到乘积的模至多 $r$。正半径的闭球在超度量域中也开，所以各点条件给开覆盖。取有限子覆盖后相乘，模至多 $1$ 的其他因子保留各处的界，极大理想为素理想，故乘积仍在其外。

若 $Z$ 非空，取 $x_0\in Z$。任一乘子 $u$ 的差 $v=u-u(x_0)$ 若在 $Z$ 上不恒零，则在某 $y\in Z$ 取得正的最大模 $|v(y)|$。上段给 $f\notin\mathfrak m$ 使 $\|fv\|\le |v(y)|$。于是 $w=fv/v(y)\in B$。若 $w\in\mathfrak m$，则 $f-w$ 在理想之外却在 $y$ 为零，矛盾。若 $w\notin\mathfrak m$，它又在 $x_0$ 为零，也矛盾。所以所有乘子在 $Z$ 上恒定，可用假设取 $d\in N$ 与 $\varphi$ 在 $Z$ 上一致。若 $Z$ 空，此要求自动成立。最后对 $\varphi-d$ 用上述紧性结论，得 $f\notin\mathfrak m$ 且 $\|f(\varphi-d)\|\le\epsilon$。因 $fd\in N$，这使 $f\varphi\in N+\overline B(0,\epsilon)$，与 $f$ 在极大理想外矛盾。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=71#L40)

### L80 mem_uniformClosure_weylRep_coeff

设 $k$ 是含 $\mathbb Q_\ell$ 的超度量代数闭域，连续 $z$ 的矩阵条目都落在有限扩张 $L$ 中，且连续函数 $\varphi$ 经过 $z$ 分解。若 $[k:\mathbb Q_\ell]=m$ 有限，取 $x^{m+1}=\ell$，域范数的赋值给 $(m+1)v_\ell(N(x))=m$，与赋值为整数矛盾。故 $k$ 在 $L$ 上也无限维，可取 $L$ 线性无关的 $N$ 个 $v_j$。用这些元构造下三角求值数组，在第 $j$ 行的允许位置填 $v_j$，其余填零。对多项式 $F$ 定义连续函数 $E(F)$，先按 $z(\gamma)$ 作行代换，再在此数组上求值。

令 $\kappa_d(\tau,h)=(N+1)^{4(N-h)}+\mathbf1_{h=1}d_\tau$。取在这些图权重下得到的 $E(F)$ 张成的子模。乘以一个高度一的行变量使相应 $d_\tau$ 加一，所以这些行变量的 $E$ 值是子模的乘子。它们读出每行矩阵条目以 $v_j$ 为系数的线性组合；由于条目在 $L$ 中，若两点上所有这些乘子取值相同，$v_j$ 的线性无关性给两点的 $z$ 相同。对每个 $\gamma$，将标准 tableau 多项式乘积用 $z(\gamma)^{-1}$ 作行代换，再缩放，使它在给定纤维取值 $\varphi(\gamma)$。行代换保留图权重，缩放合法，因为原 tableau 的各三角子式在指定数组上均有非零对角因子。因此超度量逼近引理给出一致逼近。

用 Schur 基与行列式幂的张成公式把这些函数写成 Weyl 矩阵系数，末权 $\kappa_d(\tau,N)$ 编进行列式指数。对固定 $\tau$，置 $B=N+1$ 和 $y_j=\sum_{j<h<N}(\kappa_d(\tau,h)+1)$。若 $i<j<N-1$，尾和 $y_j$ 至多 $N(B^{4(N-j-1)}+1)$，而 $y_i\ge B^{4(N-j)}$，故 $y_j<y_i/B^2$。$j=N-1$ 时尾和为零，同样满足该不等式。对总次数不超过 $B^2$ 的不同指数向量，字典序首个差异处的权重差至少为对应的 $y_i$，后续各项合计的抵消严格小于它。由此权重 $-y_j$ 自由，完成所要求的系数逼近。 [超度量一致逼近](/proof/notes?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean#l40-stoneweierstrass_ultrametric) · [行代换保持图权重](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean#l38-rowsubst_mem_nabla) · [Schur 基与行列式幂的张成公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l66-nabla_le_span_nablabasis_mul_detpow) · [自由整数权重的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l66-freeints) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=122#L80)

### L130 padicComponents

每个无穷位置 $v$ 取 weightEmbedding 所诱导的有限位置分量，再沿其选定的局部域嵌入逐项读入 $\overline{\mathbb Q}_\ell$。这些连续群同态的乘积给 padicComponents，连续性由各分量的连续性。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=133#L130)

### L137 padicModel

在 $(g,i)$ 处取向量 $M\rho_{\kappa'}(z(g)^{-1})\iota(f(g))$ 的第 $i$ 坐标。矩阵乘向量对加法线性，$\iota$ 将标量作用搬到目标域，故得到所述半线性映射。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=139#L137)

### L141 padicComponents_embFin

沿 $\iota$ 搬运权重表示的矩阵。对每个位置，由局部域嵌入在有理元素上的取值公式，有理点的对应分量就是 padicComponents 取出的值。于是两边矩阵及向量逐项相同。 [权表示与系数映射](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l117-map_weightrep) · [局部域嵌入在域元素上的取值](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l81-adeleextension_algebramap) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=144#L141)

### L146 exists_padic_field_of_form_values

取 $K_f\cap\operatorname{rightStab}(f)$ 为级，双陪集有限。令 $L$ 由各权重嵌入的像及有限个所选陪集代表上的全部形式坐标生成。嵌入像代数且有限生成，代表坐标的像也都代数，因此该合成扩张有限。任意 $g$ 写成有理点、所选代表及级元素的乘积；右稳定性除去级元素，左变换律把值写成权重矩阵乘代表的值。weylRep_entry_mem 保证所用矩阵条目在 $L$，所以全部值在 $L$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=157#L146)

### L162 norm_eq_one_of_continuous

紧性使 $|\psi|$ 在某个 $a$ 取得正的最大值。比较 $a$ 与 $ag$、$ag^{-1}$，利用范数乘法性消去 $|\psi(a)|$，给 $|\psi(g)|\le1$ 及其倒数 $\le1$，故等于 $1$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=164#L162)

### L168 norm_coeff_le_of_mul_monic

首一性给 $\|R\|_{\rm Gauss}\ge1$，而每个 $D_i$ 的模不超过 $\|D\|_{\rm Gauss}$。用非阿基米德 Gauss 范数的乘法性，得 $|D_i|\le\|DR\|_{\rm Gauss}\le\eta$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=172#L168)

### L176 Attached.tendsto_charpoly_coeff

以任意半径 $\eta>0$ 的目标系数闭球验证收敛。特征多项式的系数是矩阵条目的多项式，故连续；表示在 $x$ 的充分小邻域中使该系数落在目标闭球。将这个邻域条件与附着性给出的 Frobenius 系数近似条件相交。在交中的每个数据上，两个闭球的半径都是 $\eta$，且由超度量性换到球内的中心不改闭球。因此得到所需的系数收敛。 [局部 Frobenius 滤子](/proof/notes?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean#l58-mostfrobeniiat) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=182#L176)

### L186 Attached.trace_eq

等式 $j(x)=j'(y)$ 使 L176 的过滤子相同。极限唯一给两特征多项式各系数相等，从而多项式相等。其根之和等于矩阵迹，故两迹相等。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=189#L186)

### L196 InducesPlacePair

计算 $\iota\circ\Phi_v\circ\mathrm{conj}$ 所诱导的有限位置，定义条件为所得位置等于 $w$ 或其共轭 $\bar w$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source#L196)

### L198 inducesPlacePair_mk

设 $\sigma$ 诱导有限位 $w$。该无穷位所选代表 $\Phi$ 是 $\sigma$ 或 $\bar\sigma$。将它与域共轭复合，前者诱导 $\bar w$，后者诱导 $w$，因为复嵌入将域共轭送到复数共轭。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=200#L198)

### L202 padicComponents_atSplit

padicComponents 的 $\tau$ 分量只取其诱导的位置。若该位置是 $w$ 或 $\bar w$，因诱导位置在 $\ell$ 上便违反假设。故由 atPlace_atSplit_of_ne，该分量为恒等矩阵，局部域嵌入保持它。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=204#L202)

### L206 InducesPlacePair.atPlace_eq_one

局部域嵌入在矩阵和矩阵单位群上单射，因此该 $v$ 分量等于 $1$ 推出诱导位置分量等于 $1$。位置为 $w$ 时即得结论，位置为 $\bar w$ 时用 Gf.atPlace_star_eq_one_iff。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=209#L206)

### L214 exists_padicModel_hecke_contraction

对基本 Hecke 陪集代表在 $w$ 插入转置矩阵，记为 $s_U$。在所有 $\rho_\kappa(z(s_U))$ 的条目与额外的 $1$ 中选模最大的 $Y$，置 $a=-Y^{-1}$，所以 $a$ 非零。若 $w\nmid\ell$，这些权矩阵全是恒等矩阵，故 $Y=1$。算子 $T$ 在 $(g,i)$ 处将各平移值 $\varphi(gs_U,b)$ 乘相应权矩阵项再求和，最后乘 $a$ 和 Hecke 系数公式中的整数因子。归一化后每项仍受原上界约束，超度量不等式及整数因子保持这个界。若 $j>N$，系数公式的整数因子为零。若 $j\le N$，将第 $j$ 系数所对应的秩 $N-j$ Hecke 算子展成陪集和。局部交织假设把每个平移的 $\kappa'$ 权矩阵经 $M$ 转成 $\kappa$ 权矩阵。于是该和在模型上恰等于原模型乘 $a\iota(P_j)$。 [Hecke 多项式的系数公式](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean#l15-coeff_heckepoly) · [Hecke 算子的陪集展开](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l181-heckegl_eq_sum) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=232#L214)

### L244 padicModel_mem_uniformClosure

设 $K$ 为开层级，$\theta$ 在单位元附近恒为一。假设当 $d\in K$ 在 $T$ 的 $p$ 进分量都为一时，该元素固定 $f$ 且 $\theta(d)=1$。先按有限双陪集代表 $c$ 分解。对求值点 $g$，每个传送元给出一个 $k\in K$，使 $ck$ 是 $g$ 的有理左平移。模型在有理左平移下不变，因为 $f$ 的有理等变性与权矩阵的逆互相抵消。于是模型在 $g$ 的值可写为 $R(c,k)\Phi(c,k)$。其中 $R$ 在 $T^c$ 上取权矩阵并乘 $\iota(\theta(k))$，$\Phi$ 在 $T$ 上取权矩阵作用于 $\iota(f(ck))$ 后乘 $\iota(\theta(k^{-1}))$。对传送元求和并除以该双陪集稳定子阶数，再按矩阵坐标展开，即将原模型写成有限个 $L(\Phi)$ 的和，其中 $L$ 是由 $R$ 和传送者给出的线性组装算子。

这两个局部函数连续，因为角色在单位附近恒定且形式有开稳定子。$R$ 在紧群 $K$ 上有一致正的范数上界。若 $k,k'$ 给出相同的 $T$ 分量，则 $d=k^{-1}k'$ 在 $T$ 分量为一，核假设使 $f$ 和 $\theta$ 的相关值相同，故 $\Phi$ 经过该矩阵族分解。局部域嵌入的像位于有限扩张中。由自由权 Weyl 系数的逼近，把 $\Phi$ 的每个坐标逼近到 $\epsilon$ 除以 $R$ 的界的精度。乘以 $R$ 并沿有限传送集合求和时，由超度量不等式，$L$ 所组装的误差仍至多 $\epsilon$。

对每个逼近系数，把权表示按 $T$ 和 $T^c$ 写成张量积。在 $T$ 上用自由权重的系数，在 $T^c$ 上保留原权。以系数的行泛函和指定坐标基向量构造 $T$ 上的秩一映射，在 $T^c$ 上用恒等映射，得交织矩阵 $M$。用同一逼近系数的列向量和 $T^c$ 的基向量作为在代表 $c$ 构造 deltaForm 的输入。该形式满足 $K,\theta$ 的变换律；将其传送集合求和式代入模型，并用有理等变性逐项抵消，所得正是 $L$ 作用在此逼近系数上的函数。它由 $h_D$ 属于指定张成空间。有限求和、除以稳定子阶数及取一致闭包相容，故原模型属于该闭包。 [双陪集的传送集合](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l64-exists_transporter) · [模型在有理点的权矩阵](/proof/notes?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean#l141-padiccomponents_embfin) · [自由权 Weyl 系数的逼近](/proof/notes?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean#l80-mem_uniformclosure_weylrep_coeff) · [Schur 项的张量积公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l174-schur_apply_eq_prod) · [用传送集合构造层形式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l99-deltaform) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=294#L244)
