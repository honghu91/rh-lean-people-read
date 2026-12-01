# 核余核指数、等变映射计数与同态延拓

## 核与余核的指数

### L24 cokerKerIndex

对阿贝尔群同态 $f:A\to B$，记 $q(f)=\#(B/f(A))/\#\ker f$。计数采用 Lean 的自然数基数，有限群取元素个数，无限群记为 $0$，且有理数除以 $0$ 定义为 $0$。因此 $q(f)\ne0$ 当且仅当核与余核都有限。 [Lean 源码 · 指数的定义和无限群的约定](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=24#L22)

### L26 cokerKerIndex_comp

设 $f:A\to B$、$g:B\to C$，记 $R=\operatorname{im} f$、$K=\ker g$。$g$ 诱导 $B/(R+K)\simeq g(B)/g(R)$，所以

$$
\#\operatorname{coker}(g f)=[C:g(B)]\,[B:R+K].
$$

$f$ 将 $\ker(g f)$ 满射到 $R\cap K$，核为 $\ker f$，所以 $\#\ker(g f)=\#\ker f\cdot\#(R\cap K)$。两式给出复合的核余核指数。无限基数记为 $0$ 时，这些乘积公式仍成立。 [Lean 源码 · 把复合的余核和核分解成两个指数](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=33#L26)

令 $d=[K:R\cap K]=[R+K:R]$，则 $[B:R]=[B:R+K]d$，且 $\#K=\#(R\cap K)d$。若 $q(f)\ne0$，则 $[B:R]$ 有限，从而 $d$ 有限；若 $q(g)\ne0$，则 $K$ 有限，同样得到 $d$ 有限。此时 $d$ 是正整数，将这两式代入 $q(f)q(g)$ 可约去 $d$，得到 $q(g f)=q(f)q(g)$。若其余某个计数为 $0$，同一等式由乘积与除零约定成立。 [Lean 源码 · 在一个指数非零时消掉共有的相对指数](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=33#L27)

### L35 cokerKerIndex_mul_of_exact

给定短正合列 $0\to A\xrightarrow{f}B\xrightarrow{g}C\to0$，记 $\ell$ 为对各群取整数倍的映射。引入

$$
\psi:B\oplus A\longrightarrow B\oplus C,\qquad
\psi(b,a)=(\ell b-f(a),g(b)).
$$

若 $\psi(b,a)=0$，由 $g(b)=0$ 写 $b=f(a')$，再由 $f$ 单射得到 $a=\ell a'$。反过来，这样的数对都映为零，故 $\ker\psi$ 是 $a'\mapsto(f(a'),\ell a')$ 的像。另一方面，$\operatorname{im}\psi$ 是映射 $(b,c)\mapsto-g(b)+\ell c$ 的核。与该映射复合确实为零。为证反向包含，若 $g(b)=\ell c$，先由满射性取 $y$ 使 $g(y)=c$，再由正合性取 $a$ 使 $f(a)=\ell y-b$，便有 $\psi(y,a)=(b,c)$。 [Lean 源码 · 验证 $\psi$ 前后的两个正合关系](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=41#L35)

令 $\alpha:B\to\operatorname{im}\psi$ 为 $b\mapsto\psi(b,0)$，$\beta:\operatorname{im}\psi\to B$ 为第一坐标投影。于是 $\beta\alpha=\ell_B$。由上述核公式，$\ker\alpha\simeq A[\ell]$，$\operatorname{coker}\alpha\simeq (B\oplus A)/(B\oplus0+\ker\psi)\simeq A/\ell A$，所以 $q(\alpha)=q(\ell_A)$。由上述像公式，$\ker\beta$ 是 $\{0\}\oplus C[\ell]$，而 $\operatorname{im}\beta=g^{-1}(\ell C)$，故 $\operatorname{coker}\beta\simeq C/\ell C$，得到 $q(\beta)=q(\ell_C)$。当 $q(\ell_A)\ne0$ 时，可对复合应用乘法公式，得到

$$
q(\ell_B)=q(\ell_A)q(\ell_C).
$$

[Lean 源码 · 将乘 $\ell$ 分解为两个同态并分别计算指数](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=46#L42)

[Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=46#L35)

### L50 cokerKerIndex_natCast_eq_of_ne_zero

若 $q(f)\ne0$，利用 $f\circ\ell_A=\ell_B\circ f$，对两种复合都应用乘法公式。得到 $q(f)q(\ell_A)=q(\ell_B)q(f)$。除去非零的 $q(f)$，得到 $q(\ell_A)=q(\ell_B)$。 [Lean 源码 · 比较可交换方块的两个复合并消去 $q(f)$](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=52#L48)

### L56 cokerKerIndex_eq_pow_finrank

设 $A$ 是有限生成阿贝尔群，$r=\operatorname{rank}_{\mathbb Z}A$，$\ell>0$。商映射 $A\to A/A_{\rm tors}$ 的核有限、余核平凡，所以可将 $q(\ell_A)$ 转移到自由群 $A/A_{\rm tors}\simeq\mathbb Z^r$。在 $\mathbb Z^r$ 上，乘 $\ell$ 的核平凡，余核为 $(\mathbb Z/\ell\mathbb Z)^r$，故 $q(\ell_A)=\ell^r\ne0$。 [Lean 源码 · 除去挠子群并在自由商群上计算](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=59#L54)

## 等变映射的计数

### L64 card_hom_lattice_eq_card_equivariant

设有限群 $\Delta$ 作用于有限集 $Z$ 和有限生成阿贝尔群 $C$。$B$ 是有限 $\mathbb F_\ell$ 向量空间，带 $\Delta$ 作用 $\sigma$，且存在加法同态 $\tau:B\to B$，满足 $\sum_{g\in\Delta}\sigma(g)\tau\sigma(g^{-1})=1$。由于 $\ell$ 是素数，加法同态 $\tau$ 自动是 $\mathbb F_\ell$ 线性的。要比较杀掉 $C$ 的挠子群的等变同态数与 $Z\to B$ 的等变映射数。写 $L=C/C_{\rm tors}$，则前者等于 $\operatorname{Hom}_\Delta(L,B)$ 的元素数。 [Lean 源码 · 计数命题与无挠商群](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=75#L61)

**用投影计算等变同态数。** 对任一自由 $\mathbb Z$ 格 $M$，记其 $\Delta$ 作用为 $\rho$。在 $\operatorname{Hom}_{\mathbb Z}(M,B)$ 上定义

$$
P_M(F)=\sum_{g\in\Delta}\sigma(g)\tau F\rho(g^{-1}).
$$

作用一个群元素并重排求和，得到 $P_M(F)$ 为等变同态。若 $F$ 本身等变，则 $F\rho(g^{-1})=\sigma(g^{-1})F$，由 $\tau$ 的条件得 $P_M(F)=F$。因此 $P_M$ 是投影，其 $1$ 特征空间恰为 $\operatorname{Hom}_\Delta(M,B)$。投影在 $0,1$ 两个特征空间上分解，故其特征多项式的根 $1$ 的重数等于这个空间的维数，计数就是 $\ell$ 的相应次幂。 [Lean 源码 · 将等变同态空间写为投影的单位特征子空间](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=85#L70)

**比较两个格的投影。** 选定 $B$ 的 $\mathbb F_\ell$ 基，将 $\sigma(g)\tau$ 的矩阵逐项提升为整矩阵 $N_g$。于是 $P_M$ 的矩阵是整矩阵 $\sum_g\rho(g^{-1})^{\mathsf T}\otimes N_g$ 模 $\ell$ 的约化。题设的实线性独立泛函 $\Lambda_z$ 消去 $C$ 的挠元，且诱导 $L$ 的实对偶中的基，因为 $|Z|\le\operatorname{rank} L\le |Z|$。又有 $\Lambda_z\circ\rho(g^{-1})=\Lambda_{g z}$，所以实对偶中这组基上的作用恰为置换表示。取 $M=L$ 与 $M=\mathbb Z[Z]$ 得到的两个整矩阵，换到这些实基后互相共轭，故它们的整系数特征多项式相同。模 $\ell$ 后仍相同，因而根 $1$ 的重数以及两个等变同态空间的基数都相同。最后，对自由格 $\mathbb Z[Z]$，在基 $Z$ 上取值把等变同态与等变映射 $Z\to B$ 一一对应。 [Lean 源码 · 在实对偶基中比较整矩阵的特征多项式，再约化模 $\ell$](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=99#L86)

[Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=99#L64)

## Tate 指数公式

### L107 Tate.index_formula

设 $\ell$ 是素数，$\sigma^\ell=1$，$j:C\to B$ 单射，且

$$
C\xrightarrow{j}B\xrightarrow{\sigma-1} B\xrightarrow{s}C
$$

在两个 $B$ 处正合，并有 $s j=\ell_C$。记 $D=(\sigma-1)B=\ker s$，$t=(\sigma-1)|_D$，以及 $q_C=q(\ell_C)\ne0$。从 $j(C)=\ker(\sigma-1)$ 得

$$
\ker t=D\cap j(C)\simeq C[\ell].
$$

同时，$(\sigma-1):B\to D$ 满射，故 $D/tD\simeq B/(j(C)+D)\simeq sB/\ell C$，后一个同构用 $s(D)=0$ 和 $s(j(C))=\ell C$。特别地，$[C:sB]$ 与 $q(t)$ 都非零，且

$$
[C:sB]\,q(t)=q_C.
$$

[Lean 源码 · 计算 $t$ 的核、余核及相对指数](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=114#L104)

在 $D$ 上，算子 $1+\sigma+\cdots+\sigma^{\ell-1}$ 为零，因为它乘 $\sigma-1$ 等于 $\sigma^\ell-1$。于是可让 $\mathbb Z[\zeta_\ell]$ 作用在 $D$ 上，令 $\zeta_\ell$ 作用为 $\sigma|_D$。在 $\mathbb Z[\zeta_\ell]$ 中，$\ell=\prod_{i=1}^{\ell-1}(1-\zeta_\ell^i)$，且每个 $1-\zeta_\ell^i$ 与 $1-\zeta_\ell$ 相伴。后一性质由两边互相整除得到，分别使用 $i$ 与它模 $\ell$ 的逆。故 $\ell$ 与 $(\zeta_\ell-1)^{\ell-1}$ 相伴。作用到 $D$ 上，得到乘 $\ell$ 与 $t^{\ell-1}$ 相差一个自同构，所以

$$
q(\ell_D)=q(t^{\ell-1})=q(t)^{\ell-1}.
$$

最后一个等式由 $q(t)\ne0$ 和复合乘法公式反复得到。 [Lean 源码 · 建立圆分整数环作用，并将乘 $\ell$ 化为 $t$ 的幂](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=122#L115)

短正合列 $0\to C\xrightarrow j B\xrightarrow{\sigma-1}D\to0$ 给出 $q(\ell_B)=q_Cq(\ell_D)=q_Cq(t)^{\ell-1}$，因为 $q_C\ne0$。将第一步的 $[C:sB]\,q(t)=q_C$ 代入，得到

$$
[C:sB]^{\ell-1}q(\ell_B)=q_C^\ell .
$$

[Lean 源码 · 合并短正合列的指数与前两步公式](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=124#L123)

[Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=124#L107)

## 消去指定子群的延拓

### L128 exists_monoidHom_extend

设 $A,G,C$ 为阿贝尔群，$C$ 可除，$H\le G$，并给定同态 $f:A\to G$ 与 $\theta:A\to C$。假设 $f(a)\in H$ 总能推出 $\theta(a)=1$。令 $q:G\to G/H$ 为商映射。若 $q(f(a))=q(f(b))$，则 $f(ab^{-1})\in H$，故 $\theta(ab^{-1})=1$，即 $\theta(a)=\theta(b)$。因此在 $\operatorname{im}(q\circ f)$ 上可以定义同态 $\bar\theta(q(f(a)))=\theta(a)$。 [Lean 源码 · 将条件写成商映射复合的核条件](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=131#L126)

可除阿贝尔群是 $\mathbb Z$ 模范畴的内射对象，故 $\bar\theta$ 沿子群包含 $\operatorname{im}(q\circ f)\hookrightarrow G/H$ 延拓为 $\Theta:G/H\to C$。取 $\chi=\Theta\circ q$，便有 $H\subseteq\ker\chi$，且 $\chi(f(a))=\bar\theta(q(f(a)))=\theta(a)$。源码在加法记号下调用可除群的延拓引理 `QZ.exists_extend`，再转回乘法记号。 [Lean 源码 · 应用可除群的同态延拓并拉回](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=131#L128)
