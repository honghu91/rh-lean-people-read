# 分裂位点的 Hecke 多项式转移

设 $w$ 是分裂位点，剩余域为 $k_w$，$q=|k_w|$。源、目标秩分别为 $n,m$，写 $m=n+h$。对有限域子空间 $U$，记

$$
c_X(U)=(-X)^{\dim U}q^{\binom{\dim U}{2}},
\qquad T_q(d,X)=\prod_{a=0}^{d-1}(1-q^aX).
$$

$q$ 二项式引理给出 $\sum_{U\le W}c_X(U)=T_q(\dim W,X)$。 [数学证明 · 有限域上的 $q$ 二项式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l38-q_binomial_submodule) · [Hecke 系数与 $q$ 二项式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l32-heckepolycoeff "从这组定义或引理的第一条中文小节开始")

基本双陪集上的整性条件由剩余核的包含关系给出，球面展开则用这些核给陪集编号。 [整性与剩余核](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l109-v_mul_inv_le_one_iff) · [球面 Hecke 求和](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l181-heckegl_eq_sum)

## 估计与球面展开

### L16 maximum_principle

设 $u$ 的值有上界，$A=\sum_i|a_i|<\ell$，且 $\ell u(g)\le\sum_i|a_i|u(r(g,i))$。若定义域非空，令 $M=\sup_g u(g)$，则对每个 $g$ 有 $\ell u(g)\le A M$。因为 $\ell>A\ge0$，取上确界得 $\ell M\le A M$，故 $M\le0$，从而所有 $u(g)\le0$。空域没有需要验证的点。 [Lean 源码 · 取上确界并用严格系数界](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=19#L14)

### L26 FinPlace.q_eq_sqrt_sq

$q_w$ 是非负整数。在实数中有 $(\sqrt{q_w})^2=q_w$，将等式嵌入复数域即得。 [Lean 源码 · 归约到非负实数的平方根](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source#L26)

### L28 CharUnramifiedAt.apply_locFullIdele

在 $w$ 不分歧的 Hecke 特征标在局部单位上取值为 $1$。将非零的 $x$ 写成 $\pi_w^{v_w(x)}u$，则局部 idèle 取值为均匀化元取值的 $v_w(x)$ 次幂。由于乘法赋值为 $v(x)=\exp(-v_w(x))$，指数等于 $-(v(x)).\log$。 [不分歧特征在局部 idèle 上的取值](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean#l23-charunramifiedatapply_locidele_eq_zpow) · [Lean 源码 · 代入有限部分的局部公式](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=30#L28)

### L32 heckePolyOp_eq_sum

对球面向量 $v$，每个基本双陪集算子的作用可以用右陪集代表求和，因为右乘最大紧群不改变 $v$。基本双陪集按对应剩余域子空间 $U$ 的维数分组，在每组乘上 Hecke 多项式系数，权重恰是 $c_X(U)$。在 $w$ 的分裂坐标下可用转置的 `basicCosetRep`；共轭位点的酉群坐标是逆转置，于是在 $\bar w$ 侧用相应的逆代表。这给出前后两个有限和。 [Lean 源码 · 球面双陪集展开及共轭位点的逆元](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=37#L32)

### L39 HeckeChar.norm_atUnif

Hecke 特征标的取值在单位圆上。均匀化元对应 idèle 的取值也在单位圆，因此模长为 $1$。 [Lean 源码 · 单位圆的模长](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source#L39)

### L43 isSphericalWith_trivialHecke

若 $v$ 被所有有限群元素固定，它首先被最大紧群固定。球面展开中的每一个代表都将 $v$ 送回 $v$。因此 Hecke 多项式的作用是 $\sum_{U\le k_w^n}c_X(U)$ 乘 $v$。将 $q$ 二项式引理用于全空间，所得标量就是 $T_q(n,X)$。 [Lean 源码 · 使用固定性与全空间的 $q$ 二项式](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=45#L41)

### L49 CharUnramifiedAt.det_maxCompactAt_eq_one

$g$ 若在 $w$ 对应的局部最大紧子群，其行列式 idèle 可用 $w$ 处局部单位表示。其余支撑由酉条件与共轭位点确定。因 $a$ 的基变换在 $w$ 不分歧，在这个单位上取值为 $1$，所以 $a(\det g)=1$。 [Lean 源码 · 支集上的行列式与局部单位](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=51#L49)

## Weil datum 上的两个 Hecke 和

### L61 sum_heckePolyCoeff_smul_pairWeil

设 datum $f$ 在 $w$ 处是真空，两特征标 $a,b$ 的基变换在该位点不分歧。令 $\alpha=a.\mathrm{frobValue}(n,w)$、$\beta=b.\mathrm{frobValue}(m,w)$。这些数是单位圆上的值乘非零的剩余域因子，所以 $\alpha,\beta\ne0$。记 $A$ 为局部整矩阵的剩余类。 [均匀化元因子的定义](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FUniformiserScalar.lean#l10-autcharfrobvalue)

在分裂坐标下，真空部分给整矩阵的指标。对一个基本陪集代表施加 Weil 作用时，先检查变换后的矩阵是否仍为整。按基本代表的格描述，目标侧的检查等价于 $U\subseteq\ker(A^{\mathsf T})$，源的逆代表侧等价于 $U\subseteq\ker A$；两侧在源码中分别通过转置与共轭坐标得到这一条件。行列式的角色经不分歧公式给出 $\alpha^{\dim U}$ 或 $\beta^{\dim U}$，其中包含相应秩的范数平方根因子。乘原系数 $c_X(U)$ 后，恰为 $c_{\alpha X}(U)$ 或 $c_{\beta X}(U)$。 [Lean 源码 · 在分裂坐标计算整性指标与行列式因子](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=75#L66)

于是对留下的子空间求和。两个核维数分别为 $m-\operatorname{rk}A$、$n-\operatorname{rk}A$。用 $q$ 二项式，得到乘在剩余类 $A$ 上的函数

$$
T_q(m-\operatorname{rk}A,\alpha X),\qquad
T_q(n-\operatorname{rk}A,\beta X).
$$

各位点之外的 datum 保持原样。这就是两条 Hecke 和被识别为按剩余类加权的 `name` 操作。 [Lean 源码 · 将求和识别为核空间的 $q$ 二项式](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=77#L58)

### L86 hecke_transfer_of_equivariant

设 $\Lambda$ 把 Weil 作用变成两侧表示的作用。$w$ 处的真空在最大紧子群作用下只得到行列式特征标因子。该因子因不分歧性为 $1$，故 $\Lambda(f)$ 在两侧都球面。于是可用球面展开，把两侧的 Hecke 算子作用改写成上一条的加权 datum，再施加 $\Lambda$。

对同一个剩余类 $A$，$m-\operatorname{rk}A=h+(n-\operatorname{rk}A)$。拆开前 $h$ 个因子，就有

$$
T_q(m-\operatorname{rk}A,\alpha X)
=T_q(h,\alpha X)\,
T_q\left(n-\operatorname{rk}A,\ \beta\,\frac{q^h\alpha X}{\beta}\right).
$$

第一因子不依赖 $A$，可从 `name` 操作提出；第二因子是源侧的 Hecke 和，参数 $q^h\alpha X/\beta$。源侧用的是共轭位点的逆代表，因此得到目标 $w$ 处和源 $\bar w$ 处之间的转移公式。 [Lean 源码 · 固定性、两个 Hecke 和及多项式拆分](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=96#L81)

## 对双线性提升应用转移

### L101 hecke_transfer_of_pairing

把双线性映射 $B$ 看成将 datum 送到线性映射 $W\to Z$。先在向量空间里把 $B$ 从其子空间作线性延拓。对任何实际出现的 Weil 平移，假设已有属于原子空间的见证，所以延拓在这些取值处仍给出同一式子。源群在 $\operatorname{Hom}(W,Z)$ 上用 $\pi(g)^{-1}$ 在右侧预复合，目标群在左侧用 $\rho(h)$ 后复合。给定的 $B$ 等变式恰成为 $\Lambda$ 的等变式，可用上一条。

将所得映射作用到球面向量 $v$。目标球面性因求值而保留。源侧作用取逆作预复合，故依 Hecke 伴随恒等式，源在共轭位点的算子变为在 $w$ 处作用于输入向量的 Hecke 算子。因此 [球面 Hecke 算子的伴随恒等式](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l232-heckepolyop_adjoint)

$$
P_w^\rho(X)\,B(f,v)
=T_q(h,\alpha X)\,B\!\left(f,P_w^\pi(q^h\alpha X/\beta)v\right).
$$

[Lean 源码 · 延拓到线性映射空间、求值及 Hecke 伴随](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=110#L98)

### L115 isSphericalWith_formLift

适配的 Weil 箭头使 `formLift` 关于 datum 和源形式满足上一条的双线性等变式。对球面特征向量 $y$ 应用它。若源多项式在 $y$ 上按标量 $p$ 作用，则双线性性把该标量移到提升外。故目标仍球面，特征多项式是 $T_q(h,\alpha X)\,p(q^h\alpha X/\beta)$。 [Lean 源码 · 将配对转移用于形式提升](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=119#L112)
