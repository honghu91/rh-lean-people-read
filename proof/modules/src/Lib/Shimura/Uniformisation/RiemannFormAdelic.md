# 周期映射、整模型与 adelic Riemann 形式

### L20 BallBase

`BallBase n` 以 $\mathrm{Fin}(\#n-1)$ 为坐标集，每个坐标在 $\mathbb C$ 中，得到复向量空间 $\mathbb C^{\#n-1}$。这里下标数采用自然数截断减法。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source#L20)

### L24 BallFibre

`BallFibre` 的第一部分是一个复数与 `BallBase n`，第二部分则对每个 $v\ne v_0$ 取一个 $n$ 坐标复向量，所有这些因子取直积。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source#L24)

### L29 smul_re_im

在 $\mathbb C$ 中 $a=\operatorname{Re}a+(\operatorname{Im}a)i$。将此等式用于标量作用，加性和标量乘法的结合律给出 $az=(\operatorname{Re}a)z+(\operatorname{Im}a)(iz)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source#L29)

### L34 IsPeriodMap.finrank_eq_abelianDim

$Q$ 是实线性同构，故 $V$ 的实维数等于 $(E\otimes_{\mathbb Q}\mathbb R)^n$ 的实维数。后者为 $2\#n$ 乘以 $E$ 的无穷处数，前者为 $2\dim_{\mathbb C}V$。除以 $2$ 即得 `abelianDim`。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=35#L34)

### L37 IsPeriodMap.ratConj_eq

记 $Z$ 为 $z$ 在 $v_0$ 下的复矩阵。取任意列向量 $u$，把它读作每个无穷处上分量均为 $u$ 的实向量。对 $Q$ 的周期关系施加 $R^{-1}F$，并取 $v_0$ 分量。由 $FQ=R\,\mathrm{realVecAction}(z)$，对作用 $i\ell$ 后的向量所得为 $iZ\ell u$。另一方面，$F$ 复线性，故也可先作 $F$ 再乘 $i$，这在 $R$ 一侧由周期关系变成 $iJZu$。消去 $i$ 并对所有 $u$ 比较得 $Z\ell=JZ$，右乘 $Z^{-1}$ 即得 `ratConj` 的等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=40#L37)

### L44 IsPeriodMap.complexMul

对 $c=(c_v)_v$，在实向量空间上逐无穷处乘 $c_v$，用 $Q$ 传到 $V$，得到连续实线性映射 $M_c$。乘法逐处与周期关系中的算子交换，因为该算子在 $v_0$ 是复矩阵 $i\ell$，在其余处是 $i$。故 $M_c$ 与 $V$ 上的乘 $i$ 交换。由 `smul_re_im` 和实线性，它与任意复标量作用交换，成为连续复线性映射。逐处乘法保持零、加法、单位与乘法，且共轭传递这些恒等式，因此 $c\mapsto M_c$ 是题述环同态。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=47#L44)

### L54 Model

`Model` 在 $\operatorname{Spec}R$ 上给出基对象 $Z$，以及对每个有限指标集 $i$ 的覆盖空间 $W_i$，指标取自非零因子和正酉相似变换的成对数据。它指定允许的有限 adelic 元集合 $s_i$，要求 $1\in s_i$，并对每个水平陪集 $q$ 给出支 $W_i\to Z$。对固定 $j$ 和正相似变换 $g$，在所有充分大的 $i$ 上，$g\in s_i$，并有 $W_i\to W_j$ 使 $q\in s_j$ 的支预合成后为 $gq$ 对应的支。每个 $i$ 的有限覆盖变换群作用于 $W_i$，每个覆盖变换都通过某个水平群元素对 $s_i$ 中的支作左平移。单位陪集对应的支被要求是此作用下的 Galois 覆盖。

结构还给出乘法映射 $m_\alpha:Z\to Z$。带标记的模点满射到各 $W_i$ 的复点，经单位陪集的支后两点相同当且仅当它们在所给水平由一个 $z$ 同构。在允许的 $g$ 上，经过 $g$ 对应的支再应用 $m_\alpha$，等于先在模点上作用 $(g,\alpha)$ 再经单位支。$Z$ 相对维数为 $d$ 且光滑、固有，各 $W_i$ 相对射影且约化。

若 $g$ 允许，$z$ 的特征多项式可分，模点的反射为指定的本征反射，且作用后的点经 $z$ 在水平上同构于原点，要求两支在该点的切空间关系给出 `localTerm` 指定的切多项式。最后，对安全处所 $w$，若 $\mathfrak p$ 包含 $w$ 的底层理想的像且所有相关 Hecke 同源都允许，写 $q_w=p^f$，$r(A)$ 为剩余域上线性子空间 $A$ 的维数。此时要求由这些 Hecke 支给出 `CongruenceRelation`，其第 $A$ 项系数为 $(-1)^{r(A)}q_w^{\binom{r(A)}2}$，Frobenius 指数为 $(\#n-r(A))f$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=83#L54)

### L89 polarisationForm

设 $y_v,z_v$ 为 $y,z$ 的第 $v$ 分量。取
$$
\sum_v 2\,\operatorname{Re}\bigl(\Phi_v(\xi) z_v^{\mathrm H}\Phi_v(\beta)y_v\bigr).
$$
对 $y$ 展开矩阵乘积与求和，得加性及实齐次性。对 $z$ 也一样，因为复共轭对实标量线性，取实部和有限求和均实线性。于是 `LinearMap.mk₂` 把它装成实双线性形式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=91#L89)

### L95 PeriodMap

数据包含矩阵 $\beta$、连续实线性同构 $Q$ 及格 `classLattice` 上的 `LatticeForm` $B$。要求 $\beta,g$ 满足 `IsFrameFor`，$Q$ 满足 $\ell$ 的 `IsPeriodMap`，$B$ 的实部对称，$B$ 的 Riemann 形式沿 $Q$ 拉回为 $\operatorname{polarisationForm}(\beta)$，并满足 `IsPosRiemann`。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=101#L95)

### L105 ψf_unit_eq_one

固定 $a$ 使 $\psi_f(a)=1$。作为 $\widehat{\mathbb Z}$ 上的连续函数，$u\mapsto\psi_f(ua)$ 在所有整数上都等于 $1$，因为加法角色满足 $\psi_f(ma)=\psi_f(a)^m$。由 `dense_Ô`，该函数恒为 $1$，从而 $\psi_f(\nu a)=1$。反向将同一推论应用于 $\nu a$ 及 $\nu^{-1}$，便得到 $\psi_f(a)=1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=108#L105)

### L110 polarisationForm_toRealVectors

对 $y,z$ 的 $E$ 有理分量，`toRealVectors` 在每个 $v$ 施加 $\Phi_v$。因此形式的第 $v$ 项是 $2\operatorname{Re}\Phi_v(\xi z^{\mathrm H}\beta' y)$。由 `trace_eq_sum_Φ`，在 CM 域中每对共轭嵌入的和正是两倍实部，故求和等于 $\operatorname{Tr}_{E/\mathbb Q}(\xi z^{\mathrm H}\beta'y)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=112#L110)

### L116 fourierChar_polarisationForm

由 `polarisationForm_toRealVectors` 和 `ψf_eq`，左边等于 $\psi_f$ 对 $\xi z^{\mathrm H}\beta' y$ 的有限 adele 像的取值。把 $y,z,\beta'$ 映到有限 adelic 环。由 $g^{\mathrm H}\beta'g=aI$ 得 $\beta'=a(g^{-1})^{\mathrm H}g^{-1}$。代入并把左侧的共轭转置并入 $g^{-1}z$，得到角色的自变量 $a\xi(g^{-1}z)^{\mathrm H}(g^{-1}y)$。两个列向量正是 `frameCoords`，故两边相同。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean&view=source&end=121#L116)
