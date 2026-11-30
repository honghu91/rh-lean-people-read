# 用短基计算正定 Hermitian 类数上界

### L14 Space.card_classes_le

设 $E$ 是 CM 域，有 $f$ 个无穷位点。正整数 $N$ 属于微分理想，$K_0$ 是秩 $n$ 的标准正定 Hermitian 格的稳定子。要估计双陪集 $\Gamma\backslash G_f/K_0$ 的大小。秩零时只有一个类。以下设 $n\ge1$，令 $R=6N(fn)^2$。 [Lean 源码 · 类数不等式及前提](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=16#L11)

**为每个类记录两个整矩阵。** 取代表 $g$，由短基引理取 $Y_g\in\mathrm{GL}_n(E)$，使 $A_g=g^{-1}Y_g$ 的有限 adelic 矩阵元全整，且各复嵌入下 $Y_g$ 的矩阵元绝对值至多为 $R$。令 $G_g=Y_g^*Y_g$。对 $A_g^{-1}$ 的各个矩阵元用微分理想给出的有理逼近，选 $X_g\in M_n(E)$，使 $A_g^{-1}-X_g$ 有限处全整，且 $|\Phi_\tau((X_g)_{ij})|\le(2f)^2N$。因 $g$ 酉，$G_g=A_g^*A_g$，所以 $G_g$ 是整矩阵。另一方面，

$$
A_gX_g=I-A_g(A_g^{-1}-X_g)
$$

也是有限处全整，故 $G_gX_g=A_g^*(A_gX_g)$ 为整矩阵。以 $(G_g,G_gX_g)$ 作为该类的两个矩阵。 [引用引理 · 格中的短基](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l101-spaceexists_short_basis_stdspace) · [引用引理 · 用微分理想作 adelic 逼近](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l116-exists_rat_near_of_mem_differentideal) · [Lean 源码 · 选择短基、逼近及验证矩阵整性](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=29#L17)

**同一对矩阵确定同一个类。** 若 $G_g=G_h$ 且 $G_gX_g=G_hX_h$，由 Gram 矩阵可逆得 $X_g=X_h$。因此

$$
A_h A_g^{-1}=A_hX_h+A_h(A_g^{-1}-X_g)
$$

有限处整，交换 $g,h$ 得其逆也整。又 $G_g=G_h$ 表明 $\gamma=Y_hY_g^{-1}$ 为有理酉矩阵。于是 $A_hA_g^{-1}=h^{-1}\gamma g$ 属于标准最大紧层，所以 $g,h$ 在同一双陪集。 [Lean 源码 · 由两个矩阵相同推出有理酉变换及整变换](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=37#L34)

**计数。** 由矩阵乘积的逐项三角不等式，$G_g$ 的每个共轭矩阵元至多为 $nR^2\le R^3$，而 $G_gX_g$ 的至多为 $n^2R^2(2f)^2N\le R^3$。两个矩阵有 $2n^2$ 个整坐标。若两组坐标不同，至少一个坐标差为非零代数整数，由其范数至少为 $1$，必有一个复嵌入下该坐标差的模至少为 $1$。因此以各复坐标的最大模为范数，所有点之间的距离至少为 $1$。以它们为中心的半径 $1/2$ 的开球互不相交，且都落在半径 $R^3+1/2$ 的球里。实维数为 $4fn^2$，比较体积得点数至多 $(1+2R^3)^{4fn^2}$。用注入性即得类数界。 [Lean 源码 · 逐项复范数界](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=33#L30) · [引用引理 · 分离的整坐标计数](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l287-fillingencard_integral_le)

[Lean 源码](/?file=src%2FNew%2FCore%2FClassCountBound.lean&view=source&end=37#L14)
