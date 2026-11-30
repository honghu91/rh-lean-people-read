# 权重同余、超度量一致逼近与 Hecke 特征值

### L40 stoneWeierstrass_ultrametric

若某个 $\epsilon>0$ 无法达到，令 $B$ 为范数至多 $1$ 的乘子环，把所有使 $w\varphi$ 属于 $N$ 加上半径 $\epsilon$ 闭球的 $w$ 收入理想。闭球在 $B$ 乘法下稳定，此理想因假设为真，取包含它的极大理想 $\mathfrak m$。令 $Z=\{x:|f(x)|=1\text{ 对所有 }f\in B\setminus\mathfrak m\}$。若 $|g|\le r$ 于 $Z$，其中 $r>0$，则总能选 $f\notin\mathfrak m$ 使 $\|fg\|\le r$。在 $Z$ 外可逐点把一项范数小于 $1$ 的 $f$ 提到足够高的幂，在 $Z$ 上直接用界。由超度量性这些条件给开覆盖，条件在乘子相乘时合并，紧性给一个乘子。取 $Z$ 中的基点 $x_0$，若 $Z$ 空则取任一点。每个乘子 $u$ 在 $Z$ 上与其在 $x_0$ 的值相同：否则 $v=u-u(x_0)$ 在 $Z$ 的某点 $y$ 取得正的最大模。取 $f$ 使 $\|fv\|\le |v(y)|$，则 $w=fv/v(y)\in B$。若 $w\in\mathfrak m$，则 $f-w\notin\mathfrak m$ 却在 $y$ 为零。故 $w\notin\mathfrak m$，但它在 $x_0\in Z$ 为零，也矛盾。由假设选 $d\in N$ 使 $\varphi-d=0$ 于 $Z$。应用上述紧性结论得 $f\notin\mathfrak m$ 使 $f\varphi=fd+f(\varphi-d)$ 落入定义理想的条件，矛盾。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=71#L40)

### L80 mem_uniformClosure_weylRep_coeff

先由任意高次 $\ell$ 的根及范数的赋值关系排除 $k/\mathbb Q_\ell$ 有限，故可在 $k$ 选 $N$ 个对 $L$ 线性无关的 $v_j$。以它们作 Young 图变量的代入值，构造连续函数 $E(F)$：在矩阵 $z(\gamma)$ 处作行代换，再对此代入求值。取由图权重 $\kappa_d(\tau,h)=(N+1)^{4(N-h)}+\mathbf1_{h=1}d_\tau$ 的这些函数张成的子模。乘一次单项行变量把相应的 $d_\tau$ 加一，故相关矩阵坐标的线性组合是乘子。由于矩阵条目在 $L$，这些乘子在两点同值可用 $v_j$ 的线性无关性推出两点的 $z$ 相同。对每个 $\gamma$，将标准 tableau 多项式乘积用 $z(\gamma)^{-1}$ 作行代换并适当缩放，得到在该纤维取常数值 $\varphi(\gamma)$ 的子模元素。缩放分母是若干三角行列式求值的乘积，各对角因子非零。L40 给一致逼近。最后用 nabla_le_span_nablaBasis_mul_detPow 把 $E(F)$ 写成 Weyl 矩阵系数，末权为 $\kappa_d(\tau,N)$。此处指数 $y_j=\sum_{j<h<N}(\kappa_d(\tau,h)+1)$ 的非末零项按指标递减，相邻正项间隔由底数的四次幂控制。对同一总次数的两组多重指标，在字典序首个差异处，该指数贡献严格压过后续项，因而满足 FreeInts。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=122#L80)

### L130 padicComponents

每个无穷位置 $v$ 取 weightEmbedding 所诱导的有限位置分量，再沿其选定的局部域嵌入逐项读入 $\overline{\mathbb Q}_\ell$。这些连续群同态的乘积给 padicComponents，连续性由各分量的连续性。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=133#L130)

### L137 padicModel

在 $(g,i)$ 处取向量 $M\rho_{\kappa'}(z(g)^{-1})\iota(f(g))$ 的第 $i$ 坐标。矩阵乘向量对加法线性，$\iota$ 将标量作用搬到目标域，故得到所述半线性映射。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=139#L137)

### L141 padicComponents_embFin

用 map_weightRep 沿 $\iota$ 搬运权重表示的矩阵。对每个位置使用 adeleExtension_algebraMap，将有理点在该分量的像辨认为 padicComponents，于是矩阵乘向量两边同值。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=144#L141)

### L146 exists_padic_field_of_form_values

取 $K_f\cap\operatorname{rightStab}(f)$ 为级，双陪集有限。令 $L$ 由各权重嵌入的像及有限个所选陪集代表上的全部形式坐标生成。嵌入像代数且有限生成，代表坐标的像也都代数，因此该合成扩张有限。任意 $g$ 写成有理点、所选代表及级元素的乘积；右稳定性除去级元素，左变换律把值写成权重矩阵乘代表的值。weylRep_entry_mem 保证所用矩阵条目在 $L$，所以全部值在 $L$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=157#L146)

### L162 norm_eq_one_of_continuous

紧性使 $|\psi|$ 在某个 $a$ 取得正的最大值。比较 $a$ 与 $ag$、$ag^{-1}$，利用范数乘法性消去 $|\psi(a)|$，给 $|\psi(g)|\le1$ 及其倒数 $\le1$，故等于 $1$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=164#L162)

### L168 norm_coeff_le_of_mul_monic

首一性给 $\|R\|_{\rm Gauss}\ge1$，而每个 $D_i$ 的模不超过 $\|D\|_{\rm Gauss}$。用非阿基米德 Gauss 范数的乘法性，得 $|D_i|\le\|DR\|_{\rm Gauss}\le\eta$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=172#L168)

### L176 Attached.tendsto_charpoly_coeff

以目标系数的半径 $\eta>0$ 的闭球验证趋近。特征多项式各系数是矩阵条目的多项式，故连续；表示在 $x$ 附近的挠动使相应系数留在该闭球。把这项邻域条件和 Attached 给出的 Frobenius 多项式近似条件合在过滤子中。对每个满足两条件的三元组，用超度量闭球换中心得到所需系数界。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=182#L176)

### L186 Attached.trace_eq

等式 $j(x)=j'(y)$ 使 L176 的过滤子相同。极限唯一给两特征多项式各系数相等，从而多项式相等。其根之和等于矩阵迹，故两迹相等。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=189#L186)

### L196 InducesPlacePair

计算 $\iota\circ\Phi_v\circ\mathrm{conj}$ 所诱导的有限位置，定义条件为所得位置等于 $w$ 或其共轭 $\bar w$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source#L196)

### L198 inducesPlacePair_mk

对 $\Phi$ 的所选代表用 $\Phi$\_eq_or：它等于 $\sigma$ 或 $\bar\sigma$。与域共轭复合时，前者诱导 $\bar w$（placeOfEmb_comp_star），后者诱导 $w$，用复共轭和 CM 共轭的相容性。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=200#L198)

### L202 padicComponents_atSplit

padicComponents 的 $\tau$ 分量只取其诱导的位置。若该位置是 $w$ 或 $\bar w$，因诱导位置在 $\ell$ 上便违反假设。故由 atPlace_atSplit_of_ne，该分量为恒等矩阵，局部域嵌入保持它。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=204#L202)

### L206 InducesPlacePair.atPlace_eq_one

局部域嵌入在矩阵和矩阵单位群上单射，因此该 $v$ 分量等于 $1$ 推出诱导位置分量等于 $1$。位置为 $w$ 时即得结论，位置为 $\bar w$ 时用 Gf.atPlace_star_eq_one_iff。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=209#L206)

### L214 exists_padicModel_hecke_contraction

对基本 Hecke 陪集代表在 $w$ 插入转置矩阵，记为 $s_U$。在所有 $\rho_\kappa(z(s_U))$ 的条目与额外的 $1$ 中选模最大的 $Y$，取 $a=-Y^{-1}$。若 $w\nmid\ell$，由 L202 所有这些矩阵为恒等，故 $Y=1$。算子 $T$ 在 $(g,i)$ 处将各平移值 $\varphi(gs_U,b)$ 乘相应矩阵条目、求和，再乘 $a$ 及 Hecke 系数公式中的整数因子。归一后每个加权项仍有原逐点上界，整数倍及有限和由超度量性保界。将 Hecke 多项式的第 $j$ 系数用 heckeGL_eq_sum 在陪集秩 $N-j$ 处展开。交织假设让每个平移的 $\kappa'$ 权重矩阵经 $M$ 转成 $\kappa$ 权重矩阵；于是逐点和式就是 $a\iota(P_j)$ 倍原模型。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=232#L214)

### L244 padicModel_mem_uniformClosure

用 exists_transporter 按有限双陪集代表 $c$ 分解，取有限的输送元及其给出的级元素 $k$。在 $K$ 上把模型分解成 $T^c$ 的权重矩阵 $R(c,k)$ 和 $T$ 的权重向量 $\Phi(c,k)$，两者用相反的角色因子 $\theta(k)$、$\theta(k^{-1})$；其乘积由形式的有理点变换律及 padicComponents_embFin 给回原模型。枚举输送元，除以对应自同构群的非零阶，并对矩阵坐标求和，得到由这些局部向量经线性映射 $L$ 组装的表达式。因为角色在单位附近恒定、形式有开稳定子，所用函数连续。$R$ 在紧级上有一致正的界，$\Phi$ 由核上稳定性假设只依赖 $T$ 的矩阵分量。各局部嵌入条目落在有限扩张，用 L80 以精度 $\epsilon$ 除以该界逼近每个坐标，再经 $L$ 用超度量和式得到误差至多 $\epsilon$。对每个逼近的 Weyl 系数，将全权重按 $T$ 和 $T^c$ 分解为张量积，在 $T^c$ 使用原权重。用系数向量和恒等因子的张量构造交织矩阵 $M$，并以 deltaForm 在该代表上取相应向量；角色和权重均符合 $h_D$。把这些定义代入 $L$ 得这项正是 $h_D$ 保证属于张成空间的模型。最后按输送元求和与取闭包相容。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean&view=source&end=294#L244)
