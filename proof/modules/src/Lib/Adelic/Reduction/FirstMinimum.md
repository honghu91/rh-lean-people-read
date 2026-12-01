# 阿代尔坐标与格的第一极小值

记 $X$ 为 Hermitian 空间 $V$ 的框架，$\xi_X=X^{-1}\xi$ 为向量在此框架中的阿代尔坐标。它的有限部分逐项整时，$\xi$ 属于基格 $L_V$。以 $\|\xi\|_V$ 记其无穷坐标的欧氏范数，$\lambda(V)$ 为用 $1$ 截断的第一极小值。 [向量坐标、格和高度](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l67-spacearchcoords "从这组定义或引理的第一条中文小节开始")

与第一极小值相比，Minkowski 第二定理给出整个短基的长度乘积界。 [数学证明 · 通过替换单列取得长度乘积界](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l161-minkowski_second)

## 坐标与格变换

### L18 stdForm_dotProduct_fst

标准 Hermitian 形式在无穷位 $v$ 的矩阵是符号对角矩阵 $J_s$。取阿代尔的无穷分量是环同态，保持共轭与有限和。故 $\bar a^{\mathsf T}J_{\rm std} b$ 在 $v$ 的分量就是 $\bar a_v^{\mathsf T}J_s b_v$。 [Lean 源码 · 逐项提取无穷位的配对](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=19#L18)

### L21 eq_zero_of_vecAtPoint_fst

若有理向量 $a$ 的框架坐标在一个无穷位为零，在该位左乘可逆框架 $X_v$，得到 $\Phi_v(a)=0$。每个坐标的域嵌入都单射，故 $a=0$。 [Lean 源码 · 在给定位点乘回原框架](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=22#L21)

### L24 move_vecAtPoint

用 $g$ 移动框架后，新框架为 $Xg$。其逆为 $g^{-1}X^{-1}$，因此新坐标是旧坐标再左乘 $g^{-1}$。 [Lean 源码 · 移动框架的坐标公式](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=25#L24)

### L27 exists_smul_mem_baseLattice

给定 $\xi$，其框架坐标是有限个阿代尔，每个阿代尔的有限部分仅在有限多处不整。共同清分母引理给出一个非零自然数 $N$，使 $N\xi$ 的有限框架坐标均整，因而进入 $L_V$。 [有限族阿代尔的共同清分母](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l99-exists_forall_mul_mem_%C3%B4) · [Lean 源码 · 对有限坐标同时清分母](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=28#L27)

### L30 le_firstMinimum_iff

$\lambda(V)$ 是集合 $\{1\}\cup\{\|y\|_V:y\in L_V,\ y\ne0\}$ 的下确界。此集合非空且以 $0$ 为下界。因此 $l\le\lambda(V)$ 等价于 $l\le1$ 且 $l$ 不超过每个非零格向量的长度。 [Lean 源码 · 用下确界刻画第一极小值的下界](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=31#L30)

### L33 firstMinimum_le

在上一条取 $l=\lambda(V)$，即得对每个非零 $y\in L_V$ 有 $\lambda(V)\le\|y\|_V$。 [Lean 源码 · 取下界为第一极小值本身](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=34#L33)

### L37 firstMinimum_le_one

因为定义下确界的集合含有 $1$，所以 $\lambda(V)\le1$。 [Lean 源码 · 第一极小值的截断上界](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source#L37)

### L42 mem_and_norm_le_of_vecAtPoint

设 $\xi_X=N k\eta_Y$，且在每个无穷位 $\|k_v\|_{\rm op}\le c$。若 $Nk_f$ 各项整且 $\eta\in L_W$，则 $Nk_f(\eta_Y)_f$ 的每项是整环中乘积的有限和。因此 $\xi\in L_V$。在每个无穷位，$\|(\xi_X)_v\|\le Nc\|(\eta_Y)_v\|$。平方后对所有 $v$ 求和，再开方，得到 $\|\xi\|_V\le Nc\|\eta\|_W$。 [Lean 源码 · 分别计算有限整性与无穷范数](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=48#L39)

### L54 exists_smul_mulVec_mem_latticeBall

由紧集清分母引理，紧集 $\Omega$ 中的有限矩阵可用同一个正整数 $c$ 清分母。也可直接用开覆盖说明，每个矩阵都落在某个 $N^{-1}$ 倍整矩阵的开集中，取有限子覆盖内分母的共同倍数即可。设 $x=g^{-1}\mathrm{ratEmbed}(\gamma)g'$，$x_f\in\Omega$，各无穷位算子范数至多 $R$。由移动坐标公式，$c\gamma y$ 在移动框架 $Vg$ 的坐标是 $cx$ 作用于 $y$ 在 $Vg'$ 的坐标。用 L42，若 $y\in L_{Vg'}$，则 $c\gamma y\in L_{Vg}$，且其长度至多 $cR\|y\|_{Vg'}$。 [紧集上的共同清分母](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l89-exists_natcast_smul_mem_of_iscompact) · [Lean 源码 · 为紧集清分母并代入范数估计](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=62#L50)

## 定号性与正的下界

### L65 form_eq_zero_of_norm_mul_lt_one

若 $a,b\in L_V$，其有限框架坐标整，故 $h(a,b)=\bar a^{\mathsf T}Jb$ 在所有有限位点整，是代数整数。每个无穷位的 $J_s$ 为符号矩阵，算子范数至多 $1$，所以

$$
|\Phi_v(h(a,b))|
\le \|a_v\|\|b_v\|\le\|a\|_V\|b\|_V .
$$

若右端小于 $1$，则每个复嵌入下的绝对值都小于 $1$，因为共轭嵌入给相同的绝对值。非零代数整数的绝对范数是正整数，所以只能有 $h(a,b)=0$。 [由各嵌入的大小推出代数整数为零](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l18-eq_zero_of_norm_%CF%86) · [Lean 源码 · 先证配对整，再用各嵌入的范数界](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=70#L64)

### L72 eq_zero_of_isotropic_of_definite

若所有符号相同，在任一无穷位有 $h(\xi,\xi)_v=\pm\sum_i|(\xi_X)_{v i}|^2$。若 $h(\xi,\xi)=0$，和中的每项都为零，在该位的整个框架向量为零。由坐标的单射性得 $\xi=0$。秩零时结论直接成立。 [Lean 源码 · 同号平方和为零时逐项为零](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=75#L72)

### L79 one_le_firstMinimum

在定号空间，若格中非零 $y$ 的长度小于 $1$，由配对的界应用到 $a=b=y$ 得 $h(y,y)=0$，而定号性迫使 $y=0$。所以非零格向量长度都至少为 $1$，下确界也至少为 $1$，并且因截断等于 $1$。 [Lean 源码 · 结合短向量配对为零与定号性](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=81#L77)

### L85 firstMinimum_pos

对 $X_f$ 的有限矩阵项选共同清分母整数 $N\ge1$，并取 $C=\max(1,N\max_v\|X_v\|_{\rm op})$。若 $0\ne y\in L_V$，则 $Ny$ 的标准有限坐标为 $NX_f(y_X)_f$，因此整，且 $Ny\ne0$。标准空间正定，故 $1\le\|Ny\|_{\rm std}$；另一方面坐标估计给出 $\|Ny\|_{\rm std}\le C\|y\|_V$。于是 $\|y\|_V\ge1/C$。由于 $C\ge1$，用第一极小值的下确界刻画，得到 $\lambda(V)\ge1/C>0$。 [Lean 源码 · 将原格送入标准正定格再取下界](/?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean&view=source&end=90#L83)
