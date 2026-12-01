# 扭转的 L 值族及其整数插值

### L30 Data.Pair.exists_isIntegralMeasure

给定分歧对 $p=(\nu,z)$，构造取值函数 $F$、指标集 $K\subseteq\{0,1\}$ 和 $m$，使 $F(1)\ne0$。固定扭转模数后，$F(\vartheta)$ 由有限个 $\vartheta(u_a)$ 的线性组合给出，其系数在模数以外的素数处整。扩大模数但保持特征和局部数据时，$F$ 的变化由新位点的 Euler 因子给出。真正扭转满足

$$
F(\vartheta)=F(1)\,\mathrm N(Q)^m\,\operatorname{ratio}(\vartheta)^{m+1}.
$$

[Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=34#L23) · [整插值的定义](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l25-datatamecharisintegralmeasure)

若 $z>1$，取 $F$ 为整代数部分，$K=\{0\}$、$m=0$。整代数部分的引理给出整插值与非零性。扩大模数会在新位点和共轭位点删去 Euler 因子。两处的特征值互为逆，故变化因子为 $\prod_{\epsilon=\pm1}(1-y^\epsilon/q_v^z)$。整代数部分的表达也直接给出相对于平凡扭转的比。 [整代数部分的整插值](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l94-datapairisintegralmeasure_intalgpart) · [整代数部分的非零性](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l137-datapairintalgpart_ne_zero) · [Lean 源码 · $z>1$ 的分支](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=49#L35)

若 $z=1$，使用秩二的行列式周期 $\Lambda(\vartheta)$。类和的整性及类自同构群阶的整除性给出共同乘子 $M_k N$，使 $M_k N\Lambda(\vartheta)$ 在固定模数下按整系数类和插值。取 $F(\vartheta)=|M_k N\Lambda(\vartheta)|^2$。有限特征的复共轭为其逆，故取模平方后仍有整插值。周期的添位点公式与其复共轭相乘，给出 $K=\{0,1\}$ 的 Euler 因子。周期的 $L$ 值公式给出 $m=1$，即比值另乘 $\mathrm N(Q)$ 且取 $L$ 值比的平方。平凡扭转的周期非零。 [插值的模平方仍满足整性](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l31-datatamecharisintegralmeasurenorm_sq) · [行列式周期的添位点公式](/proof/notes?file=src%2FNew%2FColumns%2FChainValuation.lean#l55-detperiod_insert) · [Lean 源码 · $z=1$ 的周期和整插值](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=72#L50) · [Lean 源码 · Euler 因子和比值](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=80#L73)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=80#L30)

### L82 coprime_q_of_isAuxiliary

每个辅助位点 $w$ 的范数 $q_w$ 为素数。若 $q_w$ 整除 $\ell D.gProd D.N$，则由范数属于素位点而会使 $w$ 落入排除集。故每个 $q_w$ 与该乘积互素，乘起来分别得到与 $\ell$ 以及与 $D.gProd D.N$ 的互素性。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=85#L82)

### L89 tameCharOfAuxiliary

把模数包含于辅助集 $I$ 的权零温和特征连同 $I$ 写成项目的 $D.\mathrm{TameChar}$。非分歧条件来自原特征，层范数互素条件来自上一命题。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=90#L87)

### L92 invAvatar_eq_of_artinMap_eq

若 Artin 映射把有限 idèle $x$ 送到 $g$ 在阿贝尔化中的像，权零特征的 $\ell$ 进化身在 $g$ 上，等于其基变换的有限部分在 $x$ 上求值后经 $\iota_\ell$ 嵌入。取逆即得 $\tau.\mathrm{invAvatar}(g)=\iota_\ell(\tau_{\rm bc}(x))^{-1}$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=95#L92)

### L97 exists_tameChar_invAvatar_eq

给定辅助集 $I$ 和来自 $U(1)$ 的 Galois 特征 $\psi$。把其 idèle 提升限制到酉群，并经 $\iota_\ell^{-1}$ 传回复数。该特征在有理酉点和模数以外的单位上平凡，在 $I$ 处只依赖剩余类，故通过给定模数的酉群商，构造出权零温和特征。取其逆，使逆化身经 Artin 映射求值等于原 idèle 提升。两 Galois 特征都通过阿贝尔化，而 Artin 映射到阿贝尔化满射，故两特征相同。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=106#L97)

### L111 exists_isFamily

固定分歧对、扭转符号 $s$ 及避开 $\ell$ 的选定分歧位点 $w$。由整插值定理，对每个辅助集 $I$ 把 $F$ 写成有限和。每个酉群求值点可写为某个 idèle $y_a$ 除以其共轭。利用 Artin 对应，将有限和写成下式，其中可任取 Artin 像在 Galois 群中的代表元，因为特征通过阿贝尔化。

$$
\operatorname{val}(I,\chi)
=\sum_a \iota_\ell(c_a)\,\chi\bigl(\operatorname{Artin}(y_a)^{-s}\bigr).
$$

因为 $I$ 的范数与 $\ell$ 互素，所有 $c_a$ 在 $\ell$ 处整。当 $\chi$ 为温和特征的逆 avatar 时，$\operatorname{val}$ 正是相应的 $F$ 值。空集平凡特征给 $F(1)\ne0$。 [Lean 源码 · 构造 Galois 侧的插值](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=131#L108)

令 $\nu_{k,\epsilon}$ 为原 Hecke 特征的 $\epsilon$ 次幂加绝对值扭转 $|\cdot|^{-(z-k)}$ 所得代数特征的化身。添加新位点时，将 Euler 因子按相应符号识别为 $1-\nu_{k,\epsilon}(\phi)\chi(\phi)^{\pm1}$。若所有测试组合的赋值至多 $c$，用乘积的赋值界得 $\operatorname{val}$ 的增量至多 $8c$。在选定位点 $w$，温和生成元在阿贝尔化中的类由一个局部单位的 Artin 像给出，其剩余类生成整个剩余域单位群。分歧条件保证 $\nu_{k,\epsilon}$ 在该惯性元上的值是非平凡的 $(\mathrm Nw-1)$ 次单位根，故它与 $1$ 之差的赋值至多 $v_\ell(\mathrm Nw-1)$。 [不同单位根之间的距离](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean#l44-norm_natcast_le_norm_sub_of_pow_eq_one) · [Lean 源码 · Euler 因子和惯性预算](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=149#L132)

最后，对真正扭转，$\operatorname{val}$ 与平凡点的比为 $\mathrm N(I)^m\operatorname{ratio}(\tau,s)^{m+1}$。$\mathrm N(I)$ 在 $\ell$ 处为单位，所以若 $\operatorname{val}$ 只比平凡点多 $c$ 的赋值，则 $(m+1)v_\ell(\iota_\ell(\operatorname{ratio}(\tau,s)))\le c$。因 $m+1\ge1$ 且 $c\ge0$，得到所需的比值界。 [Lean 源码 · 从插值值返回比值](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=153#L150)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=153#L111)
