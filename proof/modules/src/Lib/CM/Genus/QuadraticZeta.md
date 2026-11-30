# 局部有界性与虚二次域的类群

## 由局部绝对值判断代数性

### L17 isAlgebraic_of_padic

**命题。** 若 $x\in\mathbb C$ 满足对所有域同构 $\jmath:\mathbb C\to\overline{\mathbb Q}_2$ 都有 $|\jmath(x)|_2\le C$，则 $x$ 在 $\mathbb Q$ 上代数。

**证明。** $\mathbb Q_2$ 中满足 $|y|_2>C$ 的集合包含某个开球。每个开球都有不可数个元素，而 $\mathbb Q$ 上的代数数至多可数，故可从该球取超越元 $y$。若 $x$ 也超越，将有理系数多项式分别在 $x,y$ 取值，得到 $\mathbb Q[X]$ 到两个域的单射。两个代数闭域有相同基数，由可数环的嵌入扩张引理，可取同构 $\jmath$ 使 $\jmath(x)=y$。这与共同的绝对值上界矛盾。 [Lean 源码 · 超越元的选择和同构扩张](/?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean&view=source&end=24#L15) · [嵌入扩张的证明](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l38-exists_ringequiv_extend)

## 素判别式与平方类

设 $d$ 为余 $7$ 模 $8$ 的素数，$K=\mathbb Q(\sqrt{-d})$。它的判别式为 $-d$，微分理想由 $\sqrt{-d}$ 生成。

### L34 QuadField.eq_d_of_span_eq_sq

设 $p$ 为素数且 $(p)=C^2$。由范数乘法性，$N(C)^2=N((p))=p^2$，所以 $N(C)=p$。$C$ 是范数为 $p$ 的素理想，且其平方是 $(p)$，所以 $p$ 在 $K$ 中分歧。等价地 $C$ 整除微分理想；Lean 在这里直接使用由 $(p)=C^2$ 推出整除微分理想的引理。取范数得到 $p\mid d$，由二者都是素数得 $p=d$。 [微分理想的生成元](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l134-quadfielddifferent_eq_span_and_adjoin_c%E2%82%80) · [Lean 源码 · 理想整除转为范数整除](/?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean&view=source&end=37#L34)

### L43 QuadField.classGroup_sq_bijective

**命题。** $\mathcal O_K$ 的理想类群上平方映射是双射。

**证明。** 设非零整理想 $I$ 的类平方为单位类，写 $I^2=(\alpha)$、$m=N(I)>0$。虚二次域中 $\alpha\overline\alpha=m^2$。如有需要将 $\alpha$ 换成 $-\alpha$，使 $\beta=\overline\alpha+m\ne0$。令 $J=(\beta)I$。由 $\alpha\beta=m\overline\beta$ 得

$$
J^2=(\alpha\beta^2)=(m\beta\overline\beta)=(N(J)).
$$

[Lean 源码 · 在原理想类中改选代表](/?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean&view=source&end=53#L43)

写 $N(J)=s^2 r$，其中 $r$ 无平方因子。由理想的唯一分解，$(s)$ 整除 $J$；令 $J=(s)B$，则 $B^2=(r)$。对 $p\mid r$，$(p)$ 和 $(r/p)$ 互素。因其乘积为平方理想，$(p)$ 本身为平方理想，由上一条只能有 $p=d$。于是 $r=1$ 或 $r=d$，而 $(d)=(\sqrt{-d})^2$。唯一分解使 $B$ 等于 $(1)$ 或 $(\sqrt{-d})$，所以 $J$ 和 $I$ 都为主理想。平方映射的核平凡，故在有限类群上为双射。 [Lean 源码 · 互素分解及消去平方理想](/?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean&view=source&end=61#L54)

[Lean 源码](/?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean&view=source&end=61#L43)

## Euler 乘积

### L63 QuadField.eulerProd_one_eq_zeta_mul

**命题。** 对实数 $s>1$，$K$ 的平凡特征 Euler 乘积等于 $\zeta(s)\widetilde L(s,\chi_d)$，其中 $\chi_d$ 是模 $d$ 的二次特征标。

**证明。** 二次特征标非主，因此 $\widetilde L=L$。因乘积在 $s>1$ 绝对收敛，可按有理素数 $p$ 合并 $K$ 的素理想因子。若 $\chi_d(p)=1$，有两个范数为 $p$ 的素理想，因子为 $(1-p^{-s})^{-2}$。若 $\chi_d(p)=-1$，有一个范数为 $p^2$ 的素理想，因子为 $(1-p^{-2s})^{-1}=(1-p^{-s})^{-1}(1+p^{-s})^{-1}$。若 $\chi_d(p)=0$，$p=d$ 分歧，只有一个范数为 $p$ 的素理想，因子为 $(1-p^{-s})^{-1}$。三种情形的因子均为 $(1-p^{-s})^{-1}(1-\chi_d(p)p^{-s})^{-1}$。逐个因子相乘即得。 [Lean 源码 · 按有理素数分组](/?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean&view=source&end=72#L63) · [Lean 源码 · 分裂、惰性与分歧的比较](/?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean&view=source&end=76#L73) · [引用引理 · 剩余域大小](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l92-quadfieldq_eq_iff_legendresym_ne_neg_one)

[Lean 源码](/?file=src%2FLib%2FCM%2FGenus%2FQuadraticZeta.lean&view=source&end=76#L63)
