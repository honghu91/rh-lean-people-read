# 通过伴随矩阵交换 Weil 对偶群

记 $V,W$ 的标准形式为 $\epsilon_V,\epsilon_W$，秩为 $n_V,n_W$。设 $V'$ 的符号与 $V$ 相反。取有限整单位 $c$，满足 $\bar c c=-1$，记 $u=(1,c\alpha/\bar\alpha)$，其中 $\alpha$ 是有限模型的尺度。 [坐标变换的 idèle](#l18-flipidele)

## 坐标变换与 Weil 表示

### L18 flipIdele

给定整有限 idèle 单位 $c$ 和符号 $t\in\{1,-1\}$，取一个全 idèle。其无穷分量恒为 $t$，有限分量为 $c\alpha/\bar\alpha$，其中 $\alpha$ 是有限模型的尺度。各因子可逆，所以这确实给全阿代尔环的一个单位。 [Lean 源码 · 将无穷符号与有限尺度组合成 idèle](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=19#L16)

### L26 flipCoords

在 adelic 坐标中先共轭转置，再逐坐标乘对应的符号和有限尺度。在实部分，转置后的符号与取共轭配合，使实 Heisenberg 的配对保持，Gaussian 也因坐标只被置换并乘单位模标量而保持。在归一化的有限坐标中，对应变换是 $B(x)=c\bar x^{\mathsf t}$。由于有限单位与共轭都保持整数环，$B$ 及其逆保持整格。配对满足

$$
\overline{B(y)}\mathbin{\cdot}B(x)
=-\overline{\bar y\mathbin{\cdot}x}.
$$

因此取 $x=y$ 给出范数形式取负，有限加性特征则因 $\psi_0(-\bar z)=\psi_0(z)$ 保持不变。与原 adelic 坐标的有限尺度 $\alpha$ 比较时，共轭使尺度变为 $\bar\alpha$，故原坐标上的倍数带有 $\alpha/\bar\alpha$。这些分别给出坐标等价对真空、Heisenberg 配对和整格的条件。 [坐标等价需要验证的条件](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l24-std) · [引用引理 · 有限加性特征在共轭下的取值](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l39-psi%E2%82%80_star) · [Lean 源码 · 实、有限和 adelic 坐标的相容性](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=34#L24)

### L39 flipCoords_apply

若 $X$ 是 $\operatorname{Hom}(W,V')$ 的 adelic 矩阵，坐标变换逐项将 $X_{ji}$ 换成 $\bar X_{ji}$，并乘第 $i$ 个 $W$ 符号、第 $j$ 个 $V$ 符号和 $u$。因此转回矩阵记法就是

$$
\phi(X)=u\,\epsilon_W X^*\epsilon_V .
$$

[Lean 源码 · 逐项等式与矩阵表示](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=40#L36)

### L45 flipCoords_map_omega

令 $g\in U(V)(\mathbb A)$、$h\in U(W)(\mathbb A)$。反号空间 $V'$ 使用同一个幺正矩阵。在交换后的矩阵空间上作用为 $X\mapsto gXh^{-1}$。由 $\epsilon_W(h^{-1})^*=h\epsilon_W$ 和 $g^*\epsilon_V=\epsilon_Vg^{-1}$ 得到

$$
\phi(gXh^{-1})
=u\,\epsilon_W(h^{-1})^*X^*g^*\epsilon_V
=h\,\phi(X)\,g^{-1}.
$$

所以坐标映射从交换后的矩阵空间到原空间并交织群作用。数据沿该映射拉回，把原空间的 Weil 算子转到交换后的空间。为计算归一化乘子，有限处用饱和矩阵的乘子在转置及重编号下的相容性，无穷处用对应主子式的行列式在同样操作下不变。剩余变化由取逆并反转符号的 Weil 乘子公式给出。由 $\det(h\,\cdot\,g^{-1})=(\det h)^{n_V}(\det g)^{-n_W}$，拉回后的原 Weil 算子等于交换后 Weil 算子乘 $\upsilon(\det g)^{n_W}\upsilon(\det h)^{-n_V}$。 [沿坐标映射拉回 Weil 算子](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l80-std%CF%89_map) · [引用引理 · 反号与 Weil 乘子](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l200-weilmultiplier_neg) · [Lean 源码 · 群作用交织、有限转置与实主子式](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=56#L42)

### L60 flipSpace

将有理 Hermitian 矩阵 $J_V$ 换成 $-J_V$，并将坐标框架乘 $\bar u$，这里取源码固定的范数 $-1$ 单位。无穷处 $u=1$，所以新形式的符号恰好全部反转。有限处 $\bar u u=-1$，它抵消 $J_V$ 前的负号，使有限标准形式仍为单位阵。因此新框架满足所构造空间的 Gram 等式。 [Lean 源码 · 相反符号空间及框架的 Gram 等式](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=63#L58)

## theta 泛函与多项式

### L68 exists_pairTheta_flip

设交换后的目标框架 $x_{V'}$ 满足 $x_{V'} l=\bar u x_V$。为比较 theta 泛函，先检查有理格。原矩阵空间上的有理矩阵 $Y$ 取伴随后，以

$$
Y\longmapsto J_V^{-1} Y^* J_W
$$

这给出交换后空间的有理矩阵，因为两边的 Hermitian 形式均定义于 $E$。更具体地，令 $Z=x_W^{-1}Yx_V$ 为原来的标准坐标。由框架关系 $x_{V'}l=\bar u x_V$ 与 L39 的坐标式，得 $x_{V'}l\phi^{-1}(Z)x_W^{-1}=x_V\epsilon_V Z^*\epsilon_W x_W^{-1}$。两边的 Gram 等式将右端化为 $J_V^{-1}Y^*J_W$。这正表明先取 $\phi^{-1}$ 再作用 $(1,l)$，就把原有理格的标准坐标送到交换后的有理格。由真空归一化的 theta 泛函唯一性，两边泛函相差模为 $1$ 的常数 $z_0$。 [引用引理 · 保持有理格的坐标变换给出 theta 泛函的比例](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l115-stdexists_theta_omega_map) · [Lean 源码 · 核对伴随下的有理格和框架](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=75#L65)

用上一节的 Weil 交织公式，将作用 $(g,h)$ 送到交换后的作用。交织因子与原核的特征标相乘，合成为新核的特征标 $b^{-1}\upsilon^{n_W}$、$a^{-1}\upsilon^{n_V}$，其中 $\upsilon$ 在这些表达式中限制到一维酉群。额外的 $(1,l)$ 只贡献常数 $(b^{-1}\upsilon^{n_W})(\det l)$。所以换向等式中的常数为该值除以 $z_0$，模仍为 $1$，且与 datum、两个变量及 $a$ 无关。 [Lean 源码 · 合并特征标并给出模一常数](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=79#L76)

[Lean 源码](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=79#L68)

### L83 flipPoly

按给定符号 $t,s$ 定义复多项式代换。它把变量 $X_{\tau,i,j}$ 送到 $(-t_j)s_i X_{\tau,j,i}$，保持无穷嵌入指标 $\tau$ 与系数，只交换矩阵指标并乘符号。由多项式代数的自由性质，变量取值唯一延拓到所有多项式的复代数同态。 [Lean 源码 · 对每个变量作带符号的转置](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=84#L81)

### L86 realMap_flipCoords_polyVector

Fock 多项式向量是多项式在全纯坐标上的取值乘 Gaussian。拉回保持 Gaussian。令 $t'=-t$ 为新目标的符号。结合两侧全纯坐标的定义，坐标拉回将 $X_{\tau,i,j}$ 送到 $(-t'_j)s_i X_{\tau,j,i}=t_js_i X_{\tau,j,i}$。对每个坐标，原来符号与新符号恰好相反，所以切换全纯坐标时的共轭与坐标映射里的共轭相消，只留下上述实符号。由多项式求值的加法和乘法规律，这个变量等式扩展到任意 $P$，得到其 Fock 向量被送到 $\operatorname{flipPoly}(t',s)(P)$ 的 Fock 向量。 [按符号定义全纯坐标](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l40-holcoord_eq) · [Lean 源码 · 带符号转置的变量代换和 Fock 向量等式](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=89#L81)
