# Gauss 和的赋值与 Jacobi 商的分布关系

对 $x\in\mathbb Q/\mathbb Z$，记 $\langle x\rangle$ 为 $[0,1)$ 内代表。在 $p$ 上方的赋值中，用 $\operatorname{ord}_B(p)=1$ 归一化。以下以乘法记非零元素群，源码中该群用加法记号。

### L27 floorDiff

对自然数 $c$ 定义
$\mathrm{floorDiff}_c(x)=\lfloor c\langle x\rangle\rfloor-\lfloor c\langle-x\rangle\rfloor$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FStickelberger%2FGaussSums.lean&view=source#L27)

### L29 sum_floorDiff

因 $v$ 在 $\mathbb Z/r$ 中可逆，$vb$ 随 $b$ 遍历全部余数。令 $s=\langle rx\rangle$，则 $\langle x+vb/r\rangle$ 的多重集恰为 $(k+s)/r$，其中 $0\le k<r$。设 $a=\lfloor ms\rfloor$，于是
$$
\left\lfloor\frac{m(k+s)}r\right\rfloor=\left\lfloor\frac{mk+a}r\right\rfloor.
$$
因为 $\gcd(m,r)=1$，$mk+a$ 除以 $r$ 的余数也遍历 $0,\ldots,r-1$。把每项写成「被除数减余数再除以 $r$」，求和得到 $(m-1)(r-1)/2+a$。对 $-x$ 与 $-vb$ 作同样计算，再相减，常数项消失，结果是 $\mathrm{floorDiff}_m(rx)$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FStickelberger%2FGaussSums.lean&view=source&end=37#L29)

### L41 isOfFinOrder_of_norm_eq_one

取包含 $x$ 的有限数域 $F$，例如固定 $x$ 的开稳定子所对应的固定域。所有有限处赋值环的积分性判据表明 $x$ 为代数整数。$F$ 的每个复嵌入都能延拓到 $\Omega$，所以 $x$ 的每个复共轭的绝对值均为 $1$。对 $F$ 中的 $x$ 用 Kronecker 的单位根判据，得到某个正整数幂为 $1$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FStickelberger%2FGaussSums.lean&view=source&end=45#L41)

### L50 smul_gaussSum

记 $\chi_t=\chi(t)$，令 $a$、$b$ 分别为 $\sigma$ 的模 $r$、模 $p$ 圆分特征值。$\sigma$ 作用于 $\chi_t(x)$ 得到 $\chi_{at}(x)$，作用于 $\psi(x)$ 得到 $\psi(bx)$。在变换后的 Gauss 和中用 $y=bx$ 重新编号。$b$ 可逆，从每项提出公共因子 $\chi_{at}(b)^{-1}$，便得到
$$
\sigma g(t)=K_\sigma(at)g(at),\qquad K_\sigma(u)=\chi_u(b)^{-1}.
$$
$u\mapsto\chi_u$ 的同态性保证 $K_\sigma$ 是到非零元素乘法群的同态。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FStickelberger%2FGaussSums.lean&view=source&end=55#L50)

### L61 residue_eq_one_of_pow_prime_eq_one

$B$ 位于 $p$ 上方，故其中心素理想的剩余域特征为 $p$。若 $x^p=1$，则约化后 $(\bar x-1)^p=\bar x^p-1=0$。剩余环是整域，所以 $\bar x=1$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FStickelberger%2FGaussSums.lean&view=source&end=63#L61)

### L70 stickelberger

定义 $S(t)=[\operatorname{ord}_B g(t)]$，方括号取模 $\mathbb Z$。对于惯性群元素 $\sigma$，因 $r$ 与 $p$ 互素，模 $r$ 圆分特征值为 $1$。由 L50，$g(u)$ 在 $\sigma$ 下只乘以 $K_\sigma(u)$。同态性使 $g(a)g(b)/g(a+b)$ 被惯性群固定，所以它的归一化赋值是整数。于是 $S(a+b)=S(a)+S(b)$。  [惯性在素于剩余特征的圆分部分上平凡](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l84-cyccharmod_of_mem_inertiagroup) ·  [被惯性固定的元素具有整数赋值](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l169-isplaceoverordrat_int_of_inertia_fixed)

每个 $g(t)$ 是代数整数，故赋值非负。若 $\chi_t$ 非平凡，由 L61，模 $B$ 时 $\psi(x)$ 全约化为 $1$，Gauss 和约化为 $\sum_x\chi_t(x)=0$，故 $\operatorname{ord}_B g(t)>0$。同理 $\operatorname{ord}_B g(-t)>0$。Gauss 和乘积公式给 $g(t)g(-t)=\chi_t(-1)p$，所以两个赋值之和为 $1$，各自严格小于 $1$。若 $\chi_t$ 平凡，则原始加性特征给 $g(t)=-1$，赋值为 $0$。因此所算的赋值已经是 $S(t)$ 的 $[0,1)$ 代表。最后，$\chi$ 的原始性保证只在 $t=0$ 时 $\chi_t$ 平凡，所以 $S$ 的核为零，$S$ 单射。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FStickelberger%2FGaussSums.lean&view=source&end=88#L70)

### L96 exists_jacobi_family

令 $n=p-1>0$，取 $\mathbb F_p$ 上的原始加性特征及由一个阶为 $n$ 的乘性特征生成的族 $\chi_t$，其中 $t\in\mathbb Z/n$。相应的 Gauss 和 $G(t)$ 均非零。平凡乘性特征的和是 $-1$，非平凡情形的乘积公式表明 $G(t)$ 是代数整数且整除 $p$ 乘一个单位根。因此它在 $p$ 以外每处均为单位。由 L70，$S$ 将 $\mathbb Z/n$ 双射到 $\mathbb Q/\mathbb Z$ 的 $n$-挠部分，且 $\operatorname{ord}_B G(t)=\langle S(t)\rangle$。

定义
$$
j(t)=\frac{G(t)^c}{G(ct)},\qquad J(S(t))=\frac{j(t)}{j(-t)},
$$
在 $n$-挠部分之外可取 $J(x)=1$。因为 $M\mid n$，题设的 $M$-挠点都落在此定义的范围内。对 Galois 元素 $\sigma$，L50 的因子在 $G(t)^c/G(ct)$ 中相消，故 $\sigma j(t)=j(at)$，其中 $a$ 是模 $n$ 的圆分特征值。相应地 $\sigma J(x)=J(ax)$，对 $M$-挠点只需模 $M$ 的特征值。$J(x)$ 在 $p$ 之外为单位。在 $B$ 处，
$$
\operatorname{ord}_B j(t)=c\langle S(t)\rangle-\langle cS(t)\rangle
=\lfloor c\langle S(t)\rangle\rfloor.
$$
于是 $\operatorname{ord}_B J(x)=\mathrm{floorDiff}_c(x)$。对任意复嵌入 $\tau$，对应于复共轭的 Galois 元素具有圆分特征值 $-1$，所以 $\tau j(-t)=\overline{\tau j(t)}$，进而 $|\tau J(x)|=1$。

设 $q\mid p-1$ 为素数，且 $qb=0$。由于 $q$ 整除 $n$，可写 $b=S(s)$，并有 $qs=0$。在 $q$ 上方的位点 $A$，对 $\mathbb F_p^\times$ 的每个元素，$\chi_s$ 的值为 $q$ 次单位根，故由 L61 约化为 $1$。逐项约化给出 $G(t+s)\equiv G(t)$。二者在 $A$ 处都是单位，所以其商为主单位。分别用移位 $s,-s,cs,-cs$ 比较 $t,-t,ct,-ct$ 处的 Gauss 和，便知 $J(x+b)/J(x)$ 是主单位。

最后取 $r\mid M$ 且 $(c,r)=1$，令
$$
P=\frac{\prod_{b\ {\rm mod}\ r}J(x+b/r)}{J(rx)} .
$$
它在 $p$ 之外是单位，且每个复嵌入下绝对值为 $1$。对 $p$ 上方任一处，把它用 Galois 共轭搬到 $B$。Galois 等变性把分子中的平移按模 $r$ 的某个单位重新编号，故所算赋值等于
$$
\sum_{b\ {\rm mod}\ r}\mathrm{floorDiff}_c(y+vb/r)-\mathrm{floorDiff}_c(ry)=0
$$
其中 $y$ 为共轭作用后的 $x$。等式用 L29。因此 $P$ 在每个赋值环中都整，L41 给出 $P$ 是单位根。这就证明了分布关系。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FStickelberger%2FGaussSums.lean&view=source&end=138#L96)
