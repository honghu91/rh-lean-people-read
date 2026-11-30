# 共轭配对的计数与扭转多项式

### L19 card_le_torsion_of_isotropic

设 $A=(O/I)^n$，$\rho(G)$ 张成全部矩阵，$U$ 在 $A$ 上作用平凡，正规子群 $H\subseteq U$ 在对合 $c$ 下稳定且包含所有 $[g,\gamma]$。设 $z,z^c\in U$。余循环 $y$ 有一个单位坐标 $y(g_0)_i$，而 $\gamma$ 和 $(\gamma^c)^{-1}$ 都按标量 $s$ 作用，$s-1,s+1$ 都是单位，且 $\chi(\gamma)=\chi(\gamma^c)=1$、$y(\gamma)=0$。取 $\tau=[g_0,\gamma]\in H$。因 $\rho(\tau)$ 在 $A$ 上平凡，余循环公式给出 $y(\tau)=(1-s)y(g_0)$，故第 $i$ 个坐标仍为单位。用第 $i$ 列的矩阵单位将这一坐标送到任一指定坐标，再用 $\rho(G)$ 的张成条件，得 $\rho(k)y(\tau)$ 随 $k$ 变化张成 $A$。 [Lean 源码 · 得到有单位坐标的交换子](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=32#L14)

对固定的 $w,k$，记 $D(b,a)$ 为用标量 $a$ 在 $zb$ 与 $zb(k\tau k^{-1})$ 处取配对两侧之差，再将这两个差相减。由陪集 $zH$ 上的共轭配对条件，$D(b,a)=0$。在 $H$ 上表示平凡，用 $x_w$ 的共轭规则和 $y$ 的余循环恒等式展开 $D(b\gamma b\gamma^{-1},rs)-D(b,rs(s+1))+D(1,rs^2)$。固定项相消，含 $x_w(k\tau k^{-1})$ 和 $x_w(b^c)$ 的项也相消，余下两项的公共标量是 $r(s-1)(s+1)$。它随 $r$ 遍历 $O$，故对 $b\in H$ 和任意 $t,k$ 有

$$
x_w(b)\bigl(t\,\rho(k)y(\tau)\bigr)
=x_w(\tau^c)\bigl(\chi(k^c)t\,\rho(k^c)^{-1}y(b^c)\bigr).
$$

由于 $\rho(k)y(\tau)$ 张成 $A$，$x_w(\tau^c)$ 决定 $x_w$ 在 $H$ 上的全部值。对 $g\in U$，将共轭规则用于 $g=[g,\gamma](\gamma g\gamma^{-1})$，得到 $x_w(g)((s-1)m)=x_w([g,\gamma])(sm)$。因 $s-1$ 为单位且交换子属于 $H$，这便确定 $x_w$ 在 $U$ 上的值。题设给出在 $U$ 上的限制可区分各指标，故 $w\mapsto x_w(\tau^c)$ 单射。 [Lean 源码 · 共轭等式与单射](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=53#L33)

在上式取 $b=\tau^c$，比较 $k$ 和 $kg$，其中 $\rho(g)=\alpha I$、$\rho((g^c)^{-1})=\alpha'I$。两个比较式给 $x_w(\tau^c)$ 杀掉 $(\alpha-\chi(g^c)\alpha')$ 乘 $y(\tau)$ 的全部矩阵像，所以它通过该标量的乘法余核。有限阿贝尔群的对偶基数等于原群，而有限模的标量乘法余核和核的基数相同。故 $|W|$ 至多 $(O/I)^n$ 中被 $\alpha-\chi(g^c)\alpha'$ 消去的元素数。 [Lean 源码 · 标量挠性与基数](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=53#L42)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=53#L19)

### L64 exists_sharp_fitting_poly

固定扭转参数的目标点 $y_0$。由原表示模 $\ell^M$ 及各扭转指数的局部常值性，可取共同的单位元邻域，使多项式参数代入后的表示在该邻域上模 $\ell^M$ 平凡。有限坐标定理将相应 Selmer 模写成被关系模 $R$ 消去的坐标向量，且 $R$ 包含 $\ell^M$ 倍的整个坐标模。将 $R$ 在 $y_0$ 处专门化，在离散赋值环上选一个方阵，其行属于专门化关系模，同时存在一个子模，其在坐标模内的零化子恰为该关系模，且其长度不小于行列式赋值。此子模包含在 $y_0$ 的 Selmer 坐标模中，所以行列式赋值也至多为 Selmer 长度。逐行提升到多项式关系，取提升矩阵的行列式为 $F$。 [Selmer 模的有限坐标定理](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l267-exists_corepresenting_coords) · [从关系模选取方阵](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l160-exists_matrix_addval_det_le_length) · [Lean 源码 · 有限呈示和选取行列式](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=82#L61)

在任意目标离散赋值环和任意参数 $y$ 上，这些行仍是有效关系，所以 Selmer 模的坐标嵌入该方阵在模 $\ell^M$ 上的核。核的长度至多为 $v(F(y))$。这个不等式也适用于 $y_0$，与该点的反向不等式合起来给出等号。 [行列式赋值控制核的长度](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l136-length_ker_le_addval_det) · [Lean 源码 · 任意参数下的行列式界](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=86#L80)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=86#L64)

### L88 dvd_one_add_mul_pow_sub_one

设 $u^{\ell^k}=1$，令 $v=1+t(u-1)$。在模 $\ell$ 中，$\ell^k$ 次幂是 Frobenius 的迭代，所以 $(u-1)^{\ell^k}\equiv0$，从而 $(v-1)^{\ell^k}$ 也被 $\ell$ 整除。再由 Frobenius 得 $v^{\ell^k}-1\in \ell O$。若 $b-1$ 被某个正次 $\ell$ 幂整除，则二项式展开 $b^\ell-1$ 至少再增加一个 $\ell$ 因子。迭代到 $N\ge k+M$，得到 $\ell^M\mid v^{\ell^N}-1$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=95#L88)
