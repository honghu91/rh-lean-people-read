# 有限坐标、紧框架与 theta 喷射共轭

### L17 finiteImage

把 $\gamma\in E^I$ 逐坐标对角嵌入有限阿代尔，再乘 Weil 数据指定的 idèle $\alpha^{-1}$。所得坐标为 $\operatorname{finiteImage}(\gamma)_i=\alpha^{-1}\gamma_i$，因此标准整格的条件等价于原坐标落在 $\alpha\widehat{\mathcal O}_E$。 [Lean 源码 · 对角嵌入后除以尺度](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=17#L15)

### L21 IsTightFrame

给有限族 $(w_i)$、自然数重数 $m_i$ 和自然数 $M$。首先要求 $\alpha^{-1}w_i$ 都有限整。其次，在 CM 型的嵌入坐标中，以 $w_i$ 的嵌入向量作列，要求加权外积之和满足

$$
\sum_i m_i\,\Phi_\sigma(w_i)\overline{\Phi_\tau(w_i)}=M\delta_{\sigma,\tau}.
$$

这就是带重数的紧框架条件。 [Lean 源码 · 有限整性和复矩阵恒等式](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=22#L19)

### L24 IsTightFrame.repeat_vectors

把指标 $i$ 换成 $(i,j)$，其中 $j$ 跑遍 $\{0,\ldots,m_i-1\}$，每个新指标权重取 $1$。每份复制保持整性。对固定 $i$ 的新指标求和恰得到原来的 $m_i$ 倍贡献，所以紧框架等式中的 $M$ 保持一致。 [Lean 源码 · 把依赖和拆成逐个重数的求和](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=25#L24)

### L30 Space.VacuumExpansion

对给定 $F$、自然数 $N$ 和 $\delta\in E$，这组数据选非空有限指标集 $J$、有限平移 $x_j$ 与公共自然数乘数 $m$。各 $\delta x_j$ 整，且 $|J|=N^{2fn}$，其中 $f$ 为无穷位数、$n$ 为秩。设 $v_0$ 为真空，$T_x$ 为有限 Heisenberg 平移，其阿代尔向量的有限分量用 $\alpha$ 缩放。要求对每个复线性泛函 $\ell$，

$$
\sum_{j\in J}m\,\ell(T_{x_j}v_0)\,T_{-x_j}F
=|J|\ell(F)\,v_0.
$$

该恒等式用有限平移表示对任意泛函的真空重建。 [有限 Heisenberg 平移的向量](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l40-finvec) · [Lean 源码 · 指标、整性、基数及正交重建](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=36#L27)

### L40 Space.IsJetConjugate

设 $T_t(f)$ 是形式幂级数形式的 theta 喷射。条件要求将 $T_t(f)$ 的系数经 $\sigma$ 后，等于 $T_{t'}(f')$ 中按 $\pi^{-1}$ 重命名无穷位点变量得到的级数。空间坐标的索引使用恒等映射。 [Lean 源码 · 系数映射及逆置换重命名](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=42#L38)

### L44 Space.constantCoeff_jetSeries

取喷射的多重指标全为零。尺度因子和零阶阶乘都等于 $1$，单项式 $1$ 的 Fock 向量是真空。积分插入实真空就是 $\operatorname{projReal} f$，故余下的 theta 泛函值为 $\theta(\operatorname{projReal} f)$。 [喷射幂级数的定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean#l32-spacejetseries) · [Lean 源码 · 取常数项并化简](/?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean&view=source&end=45#L44)
