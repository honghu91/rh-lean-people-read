# 标记三元组的共轭不变性

### L17 ratConj_eigenReflection

在复嵌入下，$zyz^{-1}$ 的矩阵是 $y$ 的矩阵经 $z$ 共轭，特征多项式因而不变。`eigenReflection` 使用同一多项式和同一编号根来构造插值多项式。矩阵多项式求值与共轭交换，得到等式。标记条件为假时，所用常多项式为 $1$，也满足该等式。 [根所对应的标记反射](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l58-eigenreflection) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=19#L17)

### L21 isSignedFrame_mul_iff

若 $xg$ 是符号 $\ell$ 的框架，对它用 `IsSignedFrame.mul`，左乘有理矩阵 $z$ 并右乘 $g^{-1}\in\operatorname{GU}$，得到 $\iota(z)x$ 对应共轭后的符号。反向左乘 $z^{-1}$、右乘 $g$，两次共轭互逆。 [有理矩阵与酉相似元改变符号标架](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l105-issignedframemul) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=23#L21)

### L25 finsum_countTerm_eq_sum

把同一轨道的代表元代入两种 `countTerm`。若签名条件失败，两项均为零。若签名成立，带权项等于权为 $1$ 的项乘 $w(P,\mu)$。因此前者的支集包含在后者的有限支集内，可以对后者的支集有限集逐项求和。 [轨道计数项的定义](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l163-countterm) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=27#L25)

### L32 isReflection_eigenReflection

可分性使编号根 $\lambda_i$ 两两不同，取基使复矩阵 $y$ 对角化为 $\operatorname{diag}(\lambda_i)$。Lagrange 插值多项式在编号 $i$ 的根上取 $1$，在其他根上取 $-1$。因此第 $i$ 个标记反射在此基下为 $2E_{ii}-1$，它满足反射定义，且换基保持这一性质。

反之，将与 $y$ 交换的反射写作 $J=uw^{\mathsf T}-1$，有 $w^{\mathsf T}u=2$。因对角根不同，交换关系对任意 $a\ne b$ 给 $u_a w_b=0$。由内积为 $2$，有一个 $i$ 使 $u_i w_i\ne0$，从而 $u_a=w_a=0$ 对所有 $a\ne i$ 成立，且 $u_i w_i=2$。所以 $J+1=2E_{ii}$。左乘对角矩阵等于再乘 $\lambda_i$。各 $2E_{jj}-1$ 两两不同，故 $J$ 等于编号 $j$ 的反射当且仅当 $i=j$。换回原基得到两项结论。 [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=45#L32)

### L47 heckeAlgebra.heckeCosetFn_conj

商陪集函数按定义右 $K$ 不变。将 Hecke 元素施于陪集 $K$ 的基向量，所得陪集组合的系数正是该商陪集函数。`fixedToEigen` 条件使这个向量也被 $K$ 的左平移固定，故其系数函数左 $K$ 不变。连续用两种不变性，得到在 $x^{-1}gx$ 和 $g$ 的值相同。 [固定向量映到特征向量的条件](/proof/notes?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean#l32-fixedtoeigen) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=48#L47)

### L50 heckeAlgebra.mem_GUPlus_of_ne_zero

由 `spanOn.exists_mem_of_cosetFn_ne_zero`，该陪集含一个支撑元素 $d\in\operatorname{GU}^+$，于是 $g=dk$，其中 $k\in K$。由 `mem_GUPlus_of_mem_levelGU`，$k\in\operatorname{GU}^+$。该集合在乘法下封闭，故 $g$ 也属于它。 [陪集取值非零给出支撑代表](/proof/notes?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean#l46-spanonexists_mem_of_cosetfn_ne_zero) · [层子群包含于正酉相似群](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l214-mem_guplus_of_mem_levelgu) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=52#L50)

### L54 countTerm_mk

任取输入三元组 $(xK,y,\mu)$。定义中选的轨道代表由某个 $z\in\operatorname{GL}_n(E)$ 把它移到 $(\iota(z)xK,zyz^{-1},\mu)$。选定的陪集代表可写作 $\iota(z)xk$，其中 $k\in K$。于是定义中计算的逆自同构为
$$
\gamma(zyz^{-1},\iota(z)xk)=k^{-1}\gamma(y,x)k.
$$
由 L47，Hecke 函数值保持。矩阵共轭也保持特征多项式及标记。由 L17，签名矩阵经 $z$ 共轭而变，L21 使相应框架条件与原条件等价。因此定义中无论是否满足签名条件，都可以在原三元组计算该值。 [Hecke 陪集函数的共轭不变性](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l47-heckealgebraheckecosetfn_conj) · [标记反射的共轭公式](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l17-ratconj_eigenreflection) · [符号标架条件的等价性](/proof/notes?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean#l21-issignedframe_mul_iff) · [Lean 源码](/?file=src%2FLib%2FShimura%2FTransfer%2FMarkedPairs.lean&view=source&end=60#L54)
