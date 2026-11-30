# 群代数里的陪集函数与算子

### L17 spanOn

给 $D\subseteq G$，取群代数 $k[G]$ 中基向量 $[d]$（$d\in D$）的 $k$-线性张成，定义为 `spanOn D`。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source#L17)

### L23 asAlgebraHom_eq_sum_support

群代数元素由其有限支集上的基展开 $a=\sum_g a_g[g]$ 给出。表示的代数延拓将 $[g]$ 送到 $\pi(g)$，故 $a$ 作用为有限和 $\sum_g a_g\pi(g)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=24#L23)

### L28 cosetFn

让 $k[G]$ 作用于陪集 $G/K$ 上的自由模。$[g]$ 将基向量 $[K]$ 送到 $[gK]$，因此 $a\cdot[K]$ 在陪集 $q$ 处的系数为 $\sum_{g\,:,gK=q}a_g$，和只需取 $a$ 的有限支集。这就是 `cosetFn`。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source#L28)

### L32 fixedToEigen

给 $\iota:H\to G$、$J\subseteq H$ 和 $\chi:J\to k$，要求 $a$ 在每个 $k$-线性表示 $\pi$ 中把 $K$-固定向量送到 $J$ 的 $\chi$ 等型空间，$J$ 通过 $\iota$ 作用。默认 $J=\iota^{-1}(K)$ 且 $\chi=1$。因 $a\mapsto\pi(a)v$ 线性，目标等型空间为子模，这个条件对零、加法和标量乘法封闭，故定义的是子模。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=34#L32)

### L39 Model.cosetSum

把 $a$ 的系数先按陪集累加。再用给定的 $\psi:G/K\to W$ 对所得有限支集函数作线性组合，结果为 $\sum_g a_g\psi(gK)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source#L39)

### L41 single_one_mem_levelSpace

在 $G/K$ 上的置换表示中，$k\in K$ 满足 $kK=K$，所以固定集中在 $K$ 的基向量。这给出所需的层空间成员关系。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=42#L41)

### L46 spanOn.exists_mem_of_cosetFn_ne_zero

对张成 $D$ 的任一生成元 $[d]$，其陪集函数只在 $dK$ 上有支集。对给定陪集 $q$，若无 $d\in D$ 满足 $dK=q$，在 $q$ 处取系数这一线性映射会消去每个生成元，故消去它们的线性包。反过来，$a$ 在 $q$ 的陪集系数非零就保证存在这样的 $d$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=47#L46)

### L49 spanOn.mul

两边都是有限线性组合。展开乘积时，每个基向量乘积为 $[g][g']=[gg']$，这里 $g\in D$、$g'\in D'$。假设 $gg'\in D''$，于是每一项以及整个和均属 $\operatorname{spanOn}(D'')$。源码先用 `span_mul_span`，再用 `span_mono`。 [Lean 源码](/?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean&view=source&end=50#L49)
