# 共轭配对的计数与扭转多项式

### L19 card_le_torsion_of_isotropic

设 $y$ 是题设余循环，有一个单位坐标 $y(g_0)_i$，且 $\gamma$ 和其共轭逆元都按标量 $s$ 作用，$s-1,s+1$ 都是单位。取 $\tau=[g_0,\gamma]\in H$。由 $y(\gamma)=0$ 和余循环公式，$y(\tau)=(1-s)y(g_0)$，故同一坐标仍为单位。于是 $y(\tau)$ 的矩阵作用生成所有 $(O/I)^n$：用第 $i$ 列的矩阵单位可把那个单位坐标送到任一指定坐标，再利用 $\rho(G)$ 张成全部矩阵。 [Lean 源码 · 得到有单位坐标的交换子](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=32#L14)

对每个对偶同态 $x_w$，比较陪集 $zH$ 上的共轭等式在 $zb$ 和 $zb(k\tau k^{-1})$ 的取值，再比较由 $\gamma$ 共轭得到的等式。用 $H$ 上表示平凡、$x_w$ 的共轭规则以及余循环恒等式展开差。组合后消去单位 $(s-1)(s+1)$，对 $b\in H$ 得

$$
x_w(b)\bigl(t\,\rho(k)y(\tau)\bigr)
=x_w(\tau^c)\bigl(\chi(k^c)t\,\rho(k^c)^{-1}y(b^c)\bigr).
$$

因此 $x_w(\tau^c)$ 决定 $x_w$ 在 $H$ 上的全部值。再比较 $U$ 内元素与 $\gamma$ 的交换子值，因为交换子属于 $H$ 且 $s-1$ 是单位，就确定 $x_w$ 在 $U$ 上的值。题设的区分条件表明 $w\mapsto x_w(\tau^c)$ 单射。 [Lean 源码 · 共轭等式与单射](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=53#L33)

在上式取 $b=\tau^c$，比较 $k$ 和 $kg$，其中 $\rho(g)=\alpha I$、$\rho((g^c)^{-1})=\alpha'I$。两个比较式给 $x_w(\tau^c)$ 杀掉 $(\alpha-\chi(g^c)\alpha')$ 乘 $y(\tau)$ 的全部矩阵像，所以它通过该标量的乘法余核。有限阿贝尔群的对偶基数等于原群，而有限模的标量乘法余核和核的基数相同。故 $|W|$ 至多 $(O/I)^n$ 中被 $\alpha-\chi(g^c)\alpha'$ 消去的元素数。 [Lean 源码 · 标量挠性与基数](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=53#L42)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=53#L19)

### L64 exists_sharp_fitting_poly

固定扭转参数的目标点 $y_0$。对多项式环上的参数扭转，用有限坐标定理将 Selmer 模写成有限坐标上被关系模 $R$ 消去的向量。$R$ 包含 $\ell^M$ 倍的整个坐标模，且同一个呈示适用于任何目标环及任何参数代入。把 $R$ 在 $y_0$ 处专门化，在离散赋值环上选方阵关系，使行列式赋值等于该关系模的余长度。每行都能从多项式关系中提升，取这些提升的行列式为 $F$。于是 $v(F(y_0))$ 等于该点 Selmer 长度。 [Lean 源码 · 有限呈示和选取行列式](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=82#L61)

在任意其它目标环和参数 $y$ 上，这些行仍是有效关系，所以 Selmer 模的坐标嵌入它们组成的方阵在模 $\ell^M$ 上的核。离散赋值环上的行列式界给该核长度至多 $v(F(y))$。因此同一个 $F$ 在所有参数处给上界，并在选定点达到上界。 [Lean 源码 · 任意参数下的行列式界](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=86#L80)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=86#L64)

### L88 dvd_one_add_mul_pow_sub_one

设 $u^{\ell^k}=1$，令 $v=1+t(u-1)$。在模 $\ell$ 中，$\ell^k$ 次幂是 Frobenius 的迭代，所以 $(u-1)^{\ell^k}\equiv0$，从而 $(v-1)^{\ell^k}$ 也被 $\ell$ 整除。再由 Frobenius 得 $v^{\ell^k}-1\in \ell O$。若 $b-1$ 被某个正次 $\ell$ 幂整除，则二项式展开 $b^\ell-1$ 至少再增加一个 $\ell$ 因子。迭代到 $N\ge k+M$，得到 $\ell^M\mid v^{\ell^N}-1$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=95#L88)
