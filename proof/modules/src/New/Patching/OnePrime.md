# 单个辅助素数上的转移与一阶算子

### L15 exists_line_stabilizer_log

设剩余域大小为 $q$，$m\mid q-1$，并取单位 $u$，使其约化生成 $\mathbb F_q^\times$。在有限群 $\Gamma=\mathrm{GL}_N(\mathbb F_q)$ 中取第一坐标直线的稳定子 $H$。对 $h\in H$，第一对角项就是它在该直线上的标量，因而乘法相容。将这个标量的离散对数模 $m$，得到 $a:H\to\mathbb Z/m\mathbb Z$，并使约化生成元的对数为 $1$。稳定子的局部原像就是对应的块抛物层。 [Lean 源码 · 构造直线角色](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=32#L11)

对转移角色 $\operatorname{Ver}(a)$，令 $d(z)$ 为它在 $\operatorname{diag}(z,1,\ldots,1)$ 上的值。对角矩阵的各坐标通过置换共轭移到第一坐标，所以转移在对角矩阵上给 $d(\det g)$。初等换行矩阵的加法参数群是剩余特征的幂阶群，和 $m$ 互素，故转移在这些矩阵上平凡。由于对角矩阵和初等换行矩阵生成 $\Gamma$，转移处处通过行列式。pro-Iwahori 的约化是幺幂三角矩阵，第一对角项和行列式都为 $1$，故两个角色在它上面平凡。 [Lean 源码 · 通过行列式分解及局部原像](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=46#L33)

令 $\gamma=\operatorname{diag}(\bar u,1,\ldots,1)$。中心标量 $\bar u I$ 的转移对数，一方面为 $N\,d(\bar u)$，另一方面，每个陪集贡献同一个 $1$，故为 $[\Gamma:H]=1+q+\cdots+q^{N-1}$。模 $m$ 有 $q=1$，所以 $N\,d(\bar u)=N$。乘以 $(N-1)!$ 即得 $N!\operatorname{Ver}(a)(\gamma)=N!$，这里用加法记号。 [Lean 源码 · 中心标量的转移与陪集计数](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=50#L47)

[Lean 源码](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=50#L15)

### L61 weightedSum

设有限群的作用为 $\rho$，$c:\Gamma\to\mathbb Z/m\mathbb Z$ 是角色。对整数值函数 $f$，定义 $W_c(f)=\sum_{g\in\Gamma} f(c(g))\rho(g)$。整数权按环的加法作用解释，故逐项相加给 $W_c(f+f')=W_c(f)+W_c(f')$。 [Lean 源码 · 角色加权的群和](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=61#L59)

### L64 mul_weightedSum

将 $\rho(g)$ 乘到群和的左边，再以 $h'=gh$ 重排求和。此时 $c(h)=c(h')-c(g)$，故 $\rho(g)W_c(f)=W_c(f(\,\cdot-c(g)))$。 [Lean 源码 · 按左乘置换重排有限和](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=65#L63)

### L72 map_eq_of_weights_modEq

若两整权函数 $f,g$ 逐点模 $m$ 同余，就有整数值函数 $h$ 使 $f-g=mh$。对加法映射 $B$ 取像，再经使 $m=0$ 的环同态 $\sigma$，得到 $\sigma(Bf)-\sigma(Bg)=m\sigma(Bh)=0$。 [Lean 源码 · 逐点取差的整除见证](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=74#L70)

### L81 one_prime_first_order

设有限群 $\Gamma$ 有子群 $H$，记全群和为 $\mathcal N=\sum_g\rho(g)$。写 $r_\eta$ 为 $\eta\in\Gamma/H$ 的代表，$T=\sum_\eta\rho(r_\eta)$，$U=\sum_\eta\rho(r_\eta^{-1})$。对 $x,g\in\Gamma$，分解 $gx=r_{gxH}w(g,x)$，其中 $w(g,x)\in H$。对 $H$ 的整数权 $f$，由 $(\eta,p)\mapsto r_\eta p x^{-1}$ 给

$$
T\!\left(\sum_{p\in H}f(p)\rho(p)\right)\!\rho(x^{-1})
=\sum_{g\in\Gamma}f(w(g,x))\rho(g).
$$

设 $B$ 是题设的权到算子的加法映射，令 $v$ 把模 $m$ 类取为整数代表。构造 $F=T B(-v)U$，在指定子环内。 [Lean 源码 · 陪集分解和一阶算子的选取](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=100#L90)

**群作用产生可控的余项。** 由 $\sum_{p\in H}\rho(p^{-1})\Psi\rho(p)=n$，且 $B(1)$ 被 $H$ 固定，陪集分解给 $\mathcal N\Psi B(1)=n\,T B(1)$。左乘 $L$ 后，右边为零，而 $L\mathcal N=|\Gamma|L$。因为乘 $|\Gamma|$ 可消去，得到 $L\Psi B(1)=0$。展开 $F(\rho(g)-1)$ 时，用 $\Gamma/H$ 上由 $g$ 给出的置换重新编号。右移 $B$ 的权，把权差模 $m$ 化为常数 $v(a(w(g,r_\eta)))$。因此乘 $n$ 并取 $\sigma$ 后，余项为 $\sigma(\mathcal N Z_g)$，其中

$$
Z_g=\Psi B(1)\sum_\eta v(a(w(g,r_\eta)))\rho(r_\eta^{-1}).
$$

它满足 $LZ_g=0$。 [Lean 源码 · 余项公式与消去条件](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=107#L98)

**得到角色与转移的一阶关系。** 对 $H$ 上的 $a$ 加权再用陪集代表左右求和，模 $m$ 后得到全群的 $\operatorname{Ver}(a)$ 加权。因为每个 $g$ 的系数按陪集累加，正是转移定义中的 $\sum_\eta a(w(g,r_\eta))$。选二次整权 $f(x)=-v(x)(v(x)+k)$，有 $f(x-k)-f(x)\equiv2kx\pmod m$。于是第一个加权关系给

$$
2k\,\sigma(F\,\operatorname{ac}(t))
=-\sigma(W_{\operatorname{Ver}(a)}(2kv)\operatorname{ac}(t')).
$$

第二个关系把右侧换成 $-\sigma((\rho(\gamma)-1)W_{\operatorname{Ver}(a)}(2kv)r)$。左乘 $\rho(\gamma)$ 等于在权中平移 $-\operatorname{Ver}(a)(\gamma)$，所以相减只留常数权 $-2k\operatorname{Ver}(a)(\gamma)$。代入 $k\operatorname{Ver}(a)(\gamma)=k$，连同外面的负号，得到 $2k\,\sigma(\mathcal N r)$。 [Lean 源码 · 转移和二次权的有限差分](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=118#L108)

[Lean 源码](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=118#L81)
