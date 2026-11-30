# 扭转的 L 值族及其整数插值

### L30 Data.Pair.exists_isIntegralMeasure

给定分歧对 $p=(\nu,z)$，构造取值函数 $F$、指标集 $K\subseteq\{0,1\}$ 和 $m$，使 $F(1)\ne0$。固定扭转模数后，$F(\vartheta)$ 由有限个 $\vartheta(u_a)$ 的线性组合给出，其系数在模数以外的素数处整。扩大模数但保持特征和局部数据时，$F$ 的变化由新位点的 Euler 因子给出。真正扭转满足

$$
F(\vartheta)=F(1)\,\mathrm N(Q)^m\,\operatorname{ratio}(\vartheta)^{m+1}.
$$

[Lean 源码 · 命题](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=34#L23) · [整插值的定义](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l25-datatamecharisintegralmeasure)

若 $z>1$，取 $F$ 为整代数部分、$K=\{0\}$、$m=0$。其整插值及非零性由整代数部分的引理给出。扩大模数会在新位点和共轭位点删去 Euler 因子。两处的特征值互为逆，故变化因子为 $\prod_{\epsilon=\pm1}(1-y^\epsilon/q_v^z)$。代数部分的表达也直接给出相对于平凡扭转的比。 [Lean 源码 · $z>1$ 的分支](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=49#L35)

若 $z=1$，用秩二的行列式周期 $\Lambda(\vartheta)$。类和的整性与类自同构群阶的整除性给共同乘子 $M_k N$，使 $M_k N\Lambda(\vartheta)$ 在固定模数上由整系数类和插值。取 $F(\vartheta)=|M_k N\Lambda(\vartheta)|^2$。有限特征的复共轭等于其逆，因此取范数平方后仍是整插值。周期的添位点公式与其共轭相乘给 $K=\{0,1\}$ 的 Euler 因子。而周期的 $L$ 值公式给 $m=1$，即比值中另乘 $\mathrm N(Q)$、$L$ 值比平方。平凡扭转的周期非零。 [Lean 源码 · $z=1$ 的周期和整插值](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=72#L50) · [Lean 源码 · Euler 因子和比值](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=80#L73)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=80#L30)

### L82 coprime_q_of_isAuxiliary

每个辅助位点 $w$ 的范数 $q_w$ 为素数。若 $q_w$ 整除 $\ell D.gProd D.N$，则由范数属于素位点而会使 $w$ 落入排除集。故每个 $q_w$ 与该乘积互素，乘起来分别得到与 $\ell$ 以及与 $D.gProd D.N$ 的互素性。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=85#L82)

### L89 tameCharOfAuxiliary

把模数包含于辅助集 $I$ 的权零温和特征连同 $I$ 写成项目的 $D.\mathrm{TameChar}$。非分歧条件来自原特征，层范数互素条件来自上一命题。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=90#L87)

### L92 invAvatar_eq_of_artinMap_eq

若 Artin 映射把有限 idèle $x$ 送到 $g$，权零特征的 $\ell$ 进 avatar 在 $g$ 上，等于把其基变换的有限部分在 $x$ 上求值后经 $\iota_\ell$ 嵌入。逆 avatar 再取逆，得到 $\tau.\mathrm{invAvatar}(g)=\iota_\ell(\tau_{\rm bc}(x))^{-1}$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=95#L92)

### L97 exists_tameChar_invAvatar_eq

给定辅助集 $I$ 和来自 $U(1)$ 的 Galois 特征 $\psi$。把其 idèle 提升限制到酉群，并经 $\iota_\ell^{-1}$ 传回复数。该特征在有理酉点和模数以外的单位上为平凡，在 $I$ 处也只依赖剩余类。因而它通过给定模数的酉群商，构造出权零温和特征。取合适的逆，使它的逆 avatar 经 Artin 映射求值等于原 idèle 提升。Artin 映射的满射性给两 Galois 特征相同。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=106#L97)

### L111 exists_isFamily

固定一个分歧对、扭转符号 $s$ 及避开 $\ell$ 的指定分歧位点 $w$。由整插值定理，对每个辅助集 $I$ 把 $F$ 写成有限和。每个酉群求值点可用一个 idèle $y_a$ 的共轭商表示。用 Artin 对应，将有限和写成

$$
\operatorname{val}(I,\chi)
=\sum_a \iota_\ell(c_a)\,\chi\bigl(\operatorname{Artin}(y_a)^{-s}\bigr).
$$

因为 $I$ 的范数与 $\ell$ 互素，所有 $c_a$ 在 $\ell$ 处整。当 $\chi$ 为温和特征的逆 avatar 时，$\operatorname{val}$ 正是相应的 $F$ 值。空集平凡特征给 $F(1)\ne0$。 [Lean 源码 · 构造 Galois 侧的插值](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=131#L108)

令 $\nu_{k,\epsilon}$ 为把原 Hecke 特征按符号 $\epsilon$ 扭转，并加上 Euler 指数 $z-k$ 得到的 Galois 特征。添加新位点时，每个 Euler 因子化为 $1-\nu_{k,\epsilon}(\phi)\chi(\phi)^{\pm1}$。因此若每种组合的赋值至多 $c$，有限乘积使 $\operatorname{val}$ 的赋值最多增加 $8c$。在指定分歧位点 $w$，温和生成元来自剩余域单位群的生成元，$\nu_{k,\epsilon}$ 在它上的值是非平凡的 $(\mathrm Nw-1)$ 次单位根。根之差的赋值至多 $v_\ell(\mathrm Nw-1)$。 [Lean 源码 · Euler 因子和惯性预算](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=149#L132)

最后，对真正扭转，$\operatorname{val}$ 与平凡点的比为 $\mathrm N(I)^m\operatorname{ratio}(\tau,s)^{m+1}$。$\mathrm N(I)$ 在 $\ell$ 处为单位，所以若 $\operatorname{val}$ 只比平凡点多 $c$ 的赋值，则 $(m+1)v_\ell(\iota_\ell(\operatorname{ratio}(\tau,s)))\le c$。因 $m+1\ge1$ 且 $c\ge0$，得到所需的比值界。 [Lean 源码 · 从插值值返回比值](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=153#L150)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FValueFamilies.lean&view=source&end=153#L111)
