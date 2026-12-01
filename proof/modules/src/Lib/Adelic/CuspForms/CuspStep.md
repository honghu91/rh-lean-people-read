# 尖点内由振荡控制函数值

### L19 Reduction.radicalElem

对带对合的交换环上的方阵 $J,T$，定义
$$
\mathcal R_J(T)=I+2(T-T^*-T^*JT)J .
$$
这里 $*$ 是共轭转置。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source#L19)

### L26 Reduction.radicalElem_spec

设 $J=J^*$ 可逆，写 $L=a^*J$、$B=bs$。假设给出 $La=Ly=0$ 与 $ye+2BL=I$。对满足 $LZ=0$ 的矩阵，记
$$
R(Z)=\mathcal R_J(Za^*)=I+2ZL-2aZ^*J-2a(Z^*JZ)L .
$$
写 $D_Z=R(Z)-I$。用 $La=LZ=0$ 得 $D_Za=LD_Z=0$、$D_Z^2=-4a(Z^*JZ)L$ 及 $D_Z^3=0$，所以 $I-D_Z+D_Z^2$ 是逆矩阵。同时
$$
D_Z^*J+JD_Z=-4Ja(Z^*JZ)L,\qquad
D_Z^*JD_Z=4Ja(Z^*JZ)L.
$$
故 $R(Z)^*JR(Z)=J$。若 $Lv=Lw=0$，则 $D_Zv=-2aZ^*Jv$，从而 $w^*JD_Zv=0$。这与 $R(Z)a=a$ 一起给出 $(R(Z),1)\in\mathrm{dilationGroup}(a)$。对同样满足 $LX=LY=0$ 的 $X,Y$，有 $D_XD_Y=-4aX^*JYL$。展开乘积，二次项与 $R(X+Y)$ 的差为 $2a(Y^*JX-X^*JY)L$，于是
$$
R(X)R(Y)=R(X+Y-aX^*JY).
$$

下面把假设中的 $u$ 写成这种形式。置 $D=u-I$。固定 $a$ 和保型条件给出 $Da=0$、$D^*Ja=0$ 及 $LD=0$。膨胀群条件在 $v=w=y$ 处给出 $y^*JDy=0$。把 $I=e^*y^*+2JaB^*$ 乘在 $JDy$ 左侧并约去 $J$，得到 $Dy=2aB^*JDy$，因而 $D^*JDy=0$。将 $ye+2BL=I$ 乘在 $D$ 和 $D^*JD$ 的右侧，推出
$$
D=2DBL+2aB^*JD-4aB^*JDBL,\qquad D^*JD=2D^*JDBL.
$$
取 $c=e(D-aB^*Ju)b$ 并令 $P=B^*JuB$。由 $LD=La=0$，得 $Z=ycs=DB-aP$，因此 $Z^*J=B^*D^*J-P^*L$，$Z^*JZ=B^*D^*JDB$。代入 $R(Z)-I$，再用 $D^*J+JD+D^*JD=0$ 与 $D^*JD=2D^*JDBL$，得到
$$
R(Z)-I=2DBL+2aB^*JD
   +2a(P^*-P+B^*D^*JDB)L.
$$
由 $P^*-P=B^*(D^*J-JD)B$，括号等于 $-2B^*JDB$，故上式等于 $D$，即 $u=R(ycs)$。

取 $d=-(y\,r(c)s)^*Jyc$。令 $X=(a\,r(d)-y\,r(c))s$，$Y=ycs$。有 $LX=LY=0$ 且 $X^*JY=ds$。前面的保型性与膨胀群条件适用于 $x=R(X)$；乘法公式给出
$$
xu=R\bigl((y(c-r(c))-a(d-r(d)))s\bigr).
$$
这正是所需的两个结论。  [膨胀群的两个矩阵条件](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l58-dilationgroup) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=38#L26)

### L44 Reduction.IsIntBounded

称一个阿代尔矩阵满足界 $r$，如果每个有限矩阵元属于 $\widehat O_E$，且每个无穷处的算子范数至多为 $r$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=45#L44)

### L47 Reduction.IsIntBounded.star

有限整阿代尔在共轭下封闭，转置只重排矩阵元。每个无穷处的共轭转置保算子范数，所以取共轭转置保持同一界。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=48#L47)

### L50 Reduction.IsIntBounded.nsmul

对自然数 $M$，有限分量的整性对重复相加封闭。每个无穷处分量的重复相加由三角不等式得到界 $Mr$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=51#L50)

### L53 Reduction.IsIntBounded.mul_and_sub

有限整矩阵对相乘与相减封闭。无穷处分别用 $\|ab\|\le\|a\|\|b\|$ 和 $\|a-b\|\le\|a\|+\|b\|$，得到乘积的界 $rt$ 和差的界 $r+t$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=55#L53)

### L62 cuspConst

记 $f$ 为无穷处数，$n$ 为矩阵秩，$\operatorname{rd}(E)$ 为根判别式。定义
$$
\kappa=8fn\,\operatorname{rd}(E)+48n^6f^2N+1 .
$$

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=63#L62)

### L65 one_le_cuspConst

根判别式非负，$f,n,N$ 均为自然数。因此 L62 中前两项非负，$\kappa\ge1$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=66#L65)

### L78 Space.IsForm.norm_le_of_firstMinimum_lt

设 $F$ 为主同余层 $K(M)$ 的形式，其类型满足尖点核条件，$N\ne0$ 属于微分理想。令 $W=V.\mathrm{move}(g)$，$H=W.x$，$\kappa=\mathrm{cuspConst}(E,n,N)$，$\alpha=\delta/(M\kappa^2)$。由 $M\ge1$、$\kappa\ge1$ 和 $0<\delta\le1$，有 $0<\alpha\le1$、$0<\alpha\kappa\le1$。首极小值严格小于 $\alpha^n$，故移动格有长度小于 $\alpha^n$ 的非零向量 $\xi$，特别地 $n\ge1$。Minkowski 第二定理给出格向量组成的 $E$-基 $Y_j$，长度上界为 $2^{x_j}$。用 $|\det H|_{\mathbb A}=1$ 与 $f\ge1$，行列式界给出 $(\prod_j2^{x_j})^2\le\kappa^n$。 [截断首极小值的判据](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l30-le_firstminimum_iff) · [Minkowski 第二定理的阿代尔形式](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l161-minkowski_second)

把 $\xi$ 和 $n$ 个基向量的长度从小到大记为 $m_0,\ldots,m_n$，用 $i^\vee=n-i$。若所有 $m_i m_{i^\vee}\ge\alpha\kappa$，则 $(\prod_i m_i)^2\ge(\alpha\kappa)^{n+1}$。但由上一段有
$$
(\textstyle\prod_i m_i)^2
 <\alpha^{2n}\kappa^n
 \le(\alpha\kappa)^{2n}
 \le(\alpha\kappa)^{n+1},
$$
矛盾。交换一对下标如有需要，选取 $i$ 使 $m_i\le m_{i^\vee}$ 并且 $m_i m_{i^\vee}<\alpha\kappa$。

对每个 $0\le k\le n$，把排在前 $k+1$ 项的各 $Y_j$ 放入方阵 $X_k$ 对应的列，剩余各列填入第 $k$ 项向量（下标从 $0$ 开始）。因此每列均是非零格向量，长度至多 $m_k$。前 $k+1$ 项至多有一项是额外的 $\xi$，故 $\operatorname{rank}X_k\ge k$。对 $m_k\le m_{i^\vee}$，$X_i$ 和 $X_k$ 任一对列的长度乘积小于 $1$，格的配对消失引理给出 $X_i^*W.JX_k=0$。特别地，$X_i$ 等方，且 $\operatorname{im}X_{i^\vee}\subseteq\ker(X_i^*W.J)$。两矩阵的秩下界及 $W.J$ 的可逆性给出左边维数至少 $n-i$、右边维数至多 $n-i$，所以二者相等。核与像的引理给出有理方阵 $e_0,b_0$ 满足
$$
X_{i^\vee}e_0+2M b_0 X_i^*W.J=I;
$$
这里把引理的系数矩阵除以非零的 $2M$ 来得到 $b_0$。  [格向量配对消失](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l65-form_eq_zero_of_norm_mul_lt_one) ·  [由核包含关系构造分解](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l29-exists_mul_add_mul_eq)

写 $A_k=H^{-1}X_k$，其中有理矩阵已对角嵌入阿代尔。令 $a=A_i$、$y=A_{i^\vee}$、$J=\mathrm{stdForm}$。换基关系 $H^*W.JH=J$ 给出 $a^*Ja=a^*Jy=0$，以及取 $e=e_0H$、$b=H^{-1}b_0$ 时的等式 $ye+2Mba^*J=I$。各 $A_k$ 的有限部分整。其每个无穷矩阵元的绝对值至多为 $m_k$，将矩阵按 $n^2$ 个矩阵单位展开，得到算子范数至多 $n^2m_k$。$a$ 在每个无穷处均非零，因为原来的列非零，有理元素的无穷嵌入为单射，而且 $H$ 的当地矩阵可逆。

对膨胀群中第二分量为 $1$ 的任意 $u$，用不同理想中的 $N$ 作逐项有理逼近。得到一个逐项选择映射 $r$，使每个矩阵 $c-r(c)$ 的有限部分整，每个无穷矩阵元的误差至多 $4f^2N$，所以其算子范数至多 $4n^2f^2N$。用 L26 的 $s=M$ 得到 $c,d$ 及左因子 $x_0$，使
$$
x_0u=\mathcal R_J(MP),\qquad
P=(y(c-r(c))-a(d-r(d)))a^*.
$$
$x_0$ 既在膨胀群中，也在移动后的有理酉群中。为证后者，沿 $H$ 共轭，得到有理矩阵 $\mathcal R_{W.J}((X_i r(d)-X_{i^\vee}r(c))M X_i^*)$，系数全在 $E$。由嵌入的单射性，阿代尔中的保型方程也在 $E$ 上成立。逆矩阵由保型方程和可逆 Gram 矩阵给出，系数也在 $E$。 [不同理想给出的有理逼近](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l116-exists_rat_near_of_mem_differentideal)

$P$ 的有限部分整。每个无穷处，由 $m_i\le m_{i^\vee}$ 和 L62，
$$
\|P\|\le 8n^6 f^2N\,m_i m_{i^\vee}
 \le\frac{\delta}{6M}.
$$
又 $J$ 的有限部分为 $I$、无穷算子范数为 $1$，故
$$
x_0u-I=2M(P-P^*-MP^*JP)J .
$$
右边为 $M$ 乘有限整矩阵，因此 $x_0u$ 在有限处整并模 $M$ 等于 $I$。其逆亦整，因为有限部分为酉矩阵，逆为共轭转置。各无穷处距 $I$ 至多 $4M\|P\|+2M^2\|P\|^2\le 2\delta/3+\delta^2/18\le\delta$。

因此对每个 $u$ 都能用一个有理左因子移到紧集
$$
\overline{B}(1,\delta)\times K(M).
$$
主层右不变性与题设的无穷振荡界给出这整个紧集上的所需函数振荡界 $C$。对等方矩阵 $a$ 应用尖点平均为零的引理，得 $\|F(g)\|\le C$。  [主同余层的刻画](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l63-principallevel) ·  [尖点平均与振荡界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l99-spaceisformnorm_le_of_dist_le) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FCuspStep.lean&view=source&end=149#L78)
