# 乘积标签在分裂位点的惯性相容性

### L24 Attached.isLabelledAt

设 $r$ 附随于标准正定空间上的特征形式 $f$。在分裂位点 $w$，假设 $f$ 具有由次数 $d$ 的首一平方自由标签 $c$ 和各块行列式字符 $\chi_l$ 给出的乘积标签。标签的常数项非零，字符名互异且均不是标签的根。固定忠实乘法字符 $T$。令

$$
P=c\prod_l(X-x_{\chi_l})^{t_l}.
$$

目标包括三项。第一，$r$ 在 $A\mid w$ 处为有限型。第二，其 Hodge–Tate 跳跃是权给出的 $\mathrm{jumps}$。第三，对具有驯指数 $a$ 的惯性元 $s$，将 $P$ 的根 $x$ 替换为 $\iota_\ell(T(x)^a)$ 后所得的多项式零化该惯性作用。在 $\ell$ 为 $A$ 处单位时，这条多项式的根乘积还等于 $\det r(s)$。

标签 $c$ 的任一根在某个次数 $1\le j\le d$ 的剩余域扩张中，所以其阶整除 $q_w^{d!}-1$。令 $m$ 表示驯指数见证中所用的剩余域扩张次数，并把根阶条件一般化为整除 $q_w^m-1$。从 $m=d!$ 开始，对 $m$ 按素因子归纳。以下先固定一个驯指数见证，逐一证明这三项。最后用驯指数见证的存在性提取前两项，再把第三项保留为对所有见证的断言。[根阶条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l49-islabelroot_pow_eq_one) · [Lean 源码 · 归纳准备](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLabelCompatibility.lean&view=source&end=38#L24)

**剩余次数为一。** 此时 $c$ 的各根属于底剩余域，且彼此不同。把每个根当作一个秩一块的行列式字符名，再接上各个大小为 $t_l$ 的字符块。由乘积标签的非零作用，可在原形式的循环空间中选得有序的驯 Iwahori 特征向量；它仍有同一附随表示。对惯性元取局部 Artin 原像单位 $u$。Iwahori 特征字符在 $u$ 上的值按块正是各命名角色的剩余取值，出现次数分别为 $1$ 或 $t_l$。应用有序 Iwahori 特征字符的相容性定理，取 Weil 次数为零，得到有限型、跳跃和零化多项式。用驯命名公式将这些根写为 $\iota_\ell(T(x)^a)$。

在 $\ell$ 为单位的情形，附随表示的行列式是其中心代数 Hecke 角色的化身。把 $u$ 放入 Iwahori 的标量对角作用，中心角色在 $u$ 上的值就是上述各特征值的乘积，因为单位的绝对值因子都为 $1$。再用一维化身的局部 Artin 公式，得到所需的根乘积等式。[Iwahori 局部相容性](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean#l37-attachedlocal_global_of_eigencharacter) · [Lean 源码 · 分裂标签、零化多项式和行列式](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLabelCompatibility.lean&view=source&end=54#L39)

**从 $m=pb$ 降到 $b$。** 选素数 $p\mid m$。用局部赋值模 $p$ 的角色取一个 $p$ 次循环基变换 $E'/E$，使 $w$ 上方的位点 $u$ 惯性度为 $p$，且局部扩张不分歧。因此 $q_u=q_w^p$，原均匀化元仍可使用。同一惯性元可看成新域的惯性元；沿相容的剩余域嵌入，原驯指数见证所用的根指数 $q_w^m-1$ 等于 $q_u^b-1$，所以得到次数 $b$ 的新见证，驯指数 $a$ 保持。[Lean 源码 · 选择基变换和剩余域嵌入](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLabelCompatibility.lean&view=source&end=70#L55)

Shintani 提升把 $c$ 映到新剩余域系数，并把 $\chi_l$ 的命名单位送到同一剩余域扩张。对 Hall 乘积逐因子应用这一提升，得到具有新乘积标签的非零正定特征形式 $f'$，其层外特征系统是 $f$ 的弱基变换。新 $c$ 的根阶条件由 $q_u^b=q_w^m$ 得到，故可对 $f'$ 用归纳假设。附随表示的下降关系把 $f'$ 的表示与原表示在相应子群上的限制识别。因局部不分歧，惯性元仍在这个子群，局部有限型、跳跃和零化性质可沿限制传回。在 $\ell$ 为单位时，作用同构也保持行列式。根多项式只沿兼容的剩余域嵌入重写，故传回的正是原 $P$ 在指数 $a$ 下的根多项式。[带标签的基变换](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLabel.lean#l93-exists_basechange_haslabel) · [Lean 源码 · 归纳与下降](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLabelCompatibility.lean&view=source&end=84#L71)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLabelCompatibility.lean&view=source&end=84#L24)
