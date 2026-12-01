# Green 标签的扭转、正交投影与反射消去

### L13 scaleRootsEquiv

对单位 $a$，将次数 $d$ 的多项式 $P(X)$ 变为 $a^dP(X/a)$。其根按 $a$ 缩放，且该变换保持多项式乘法。再用 $a^{-1}$ 缩放给出逆，因此是多项式乘法幺半群的自同构。[Lean 源码 · 构造](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=15#L11)

### L20 IsLabel.scaleRoots

根缩放保持次数及首一性，常数项只乘一个非零单位。L13 保持整除关系和单位，所以某不可约因子的平方能整除缩放后多项式，当且仅当对应的平方能整除原多项式。原标签无平方因子，故缩放后仍是同次数的标签。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=22#L19)

### L26 frobenius_conj_pow_injOn

设 $q=|k|$、$r=3^{e+1}$，且 $q\equiv1\pmod9$。令 $\xi$ 的阶为 $q^r-1$，$\ell$ 为任意素数。$x=\xi^{\ell^a}$ 的第 $r$ 个 Frobenius 迭代返回 $x$，故最小周期整除 $r$。若最小周期小于 $r$，它就整除 $m=3^e$，于是 $x^{q^m}=x$。代入 $\xi$ 的阶并约去 $q^m-1$，得到

$$
q^{2m}+q^m+1\mid\ell^a .
$$

因 $q^m=1+9s$ 且 $s\ge1$，左侧是 $3(1+9s+27s^2)$。第二个因子大于 $1$，且不被 $3$ 整除。因此左侧至少有两种不同的素因子，与整除素数幂矛盾。最小周期遂为 $r$，前 $r$ 项 Frobenius 迭代互异。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=35#L24)

### L39 labelChar_mul_det

设 $T$ 忠实、$c$ 为标签，$\chi$ 是 $k$ 的乘法字符，记相应的命名元素为 $a=x_\chi\in k^\times$。先考虑一个不可约因子 $P$，令 $d=\deg P$，取其根 $x$。缩放后的因子取根 $ax$。在秩 $d$ 的尖型函数可能非零的共轭类上，特征根可以按 $z,z^q,\ldots,z^{q^{d-1}}$ 列出，故 $\det(g)=z^{1+q+\cdots+q^{d-1}}$。对非零 $z$，根命名公式给出

$$
\theta_{ax}(z)
=\theta_x(z)\theta_a(z)
=\theta_x(z)\chi\bigl(z^{1+q+\cdots+q^{d-1}}\bigr),
$$

上式的 $\theta$ 采用 $Q=q^d$，最后一步使用从 $q^d$ 到 $q$ 的范数。若 $z=0$，两边的字符值均为零。记 L13 的根缩放为 $P_a$。由尖型函数的比较引理，得到 $\tau_{P_a}(g)=\tau_P(g)\chi(\det g)$。[范数与根命名](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l43-thetachar_mul "从这组定义或引理的第一条中文小节开始") · [尖型函数的比较](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean#l47-greencuspidal_congr)

对标签的因子数归纳。空乘积对应 Hall 代数的单位，支撑在秩零且空行列式为一。Hall 乘法对稳定子空间求和，每项由限制和商上的两个函数值相乘。行列式等于限制行列式与商行列式的积，因此每项的两个扭转合成 $\chi(\det g)$。根缩放也与因子乘积交换，所以 $\Xi_c(g)\chi(\det g)=\Xi_{c.\mathrm{scaleRoots}(a)}(g)$。这个归纳在各秩同时成立。 [Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=57#L37)

### L66 labelIdem_orthogonal

合法标签的 $\Xi_c$ 为不可约字符，同秩不同标签的字符内积为零。对有限群不可约字符 $\Xi_c$，标准群代数公式 $\Xi_c(1)|G|^{-1}\sum_g\overline{\Xi_c(g)}g$ 在对应不可约成分上作用为恒等，在其他不可约成分上作用为零。可由中心性和 Schur 引理先知它逐成分为标量，再取迹并用字符正交算出标量。正则表示忠实，故 $e_c^2=e_c$，且不同标签的 $e_c e_d=0$。无效标签的元素为零，也满足这些关系。[字符不可约性与正交](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l453-rankinner_labelchar "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 群代数恒等式](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=73#L66)

### L77 reflectionSum_mul_labelIdem

设 $l\ne0$，令 $W=\ker l$，并选 $e$ 使 $l(e)=1$。所有可逆的 $h=I+ul^{\mathsf T}$ 组成固定 $W$ 每个向量的有限子群 $H$。写 $u=(a-1)e+b$ 后，每个 $h$ 唯一对应 $a\in k^\times,b\in W$，在 $ke\oplus W$ 的块矩阵为 $\begin{pmatrix}a&0\\ b&I\end{pmatrix}$，行列式为 $a$。[Lean 源码 · 分解矩阵](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=89#L75)

在标签 $c$ 的不可约表示中，$|H|^{-1}\sum_{h\in H}\chi(\det h)^{-1}\rho(h)$ 是投到 $\chi\circ\det$ 型子空间的算子。它的迹是 $H$ 上的字符内积。用上述参数化，先对 $b$ 平均，再用 $\chi(a)^{-1}$ 对 $a$ 加权平均。内层是 Hall 块平均，做完外层平均后得到用秩一行列式字符形成的 skew 函数在 $I_W$ 的值。若 $a_\chi=x_\chi$ 不是 $c$ 的根，则秩一标签 $X-a_\chi$ 不整除 $c$，该 skew 函数恒为零。投影的迹等于秩，所以投影为零。原反射和作用等于 $|H|$ 倍该投影，因此在 $e_c$ 投出的不可约成分上为零。与 $e_c$ 相乘后各不可约成分都为零，由正则表示的忠实性得乘积为零。无效标签情形由 $e_c=0$ 立即成立。 [秩一 skew 消失](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l482-skew_detchar_labelchar_eq_zero) · [Lean 源码 · 将反射平均化为 skew](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=101#L90)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=101#L77)

### L108 tupleIdem

对位点族 $w$ 的一组标签 $c_w$，在各自的 $\mathrm{GL}_n(k_w)$ 群代数中取 $e_{c_w}$，再取它们的纯张量，把它视为直积群的群代数元素。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=108#L105)

### L112 isCentralProj_tupleIdem

局部 $e_{c_w}$ 的系数是共轭不变的字符值，所以元素中心。利用 $\Xi_c(g^{-1})=\overline{\Xi_c(g)}$，群代数的自伴运算固定它。再由 L66 的幂等性，局部元素是中心自伴投影。纯张量逐成分保乘法与自伴运算，故全体的张量仍是中心投影。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=113#L110)

### L117 tupleIdem_orthogonal

各张量元素由 L112 幂等。若两组标签不同，选一个标签不同的位点。两张量相乘时，该位点的局部乘积由 L66 为零，故整张量乘积为零。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=119#L115)

### L124 isCentralProj_sum_tupleIdem

对有限标签集求和。按 L117，平方展开中的非对角项均为零，对角项等于原项。中心性和自伴性逐项保持，故和仍为中心自伴投影。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean&view=source&end=125#L121)
