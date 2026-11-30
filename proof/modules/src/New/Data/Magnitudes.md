# 算术数据的对数量级

记 $X=\log x$、$B=\log b$、$W=\log x_1$。源码用对数上界表示 $|F|\le e^\ell$，用对数下界表示 $e^\ell\le F$。由数据的尺度有

$$
10^{12}P.c\le\log B,\qquad
100\log B\le X,\qquad
10^6X\le W,\qquad
10^6W\le B,\qquad
6\log W\le\log B.
$$

这些条件决定后面的具体常数。 [对数上下界的定义](#l18-datahaslogbound) · [数据的尺度关系](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data)

## 参数、符号和区间

### L18 Data.HasLogBound

布尔参数 $u$ 决定指数界的方向。若 $u$ 为真，条件为 $|F|\le e^\ell$。若 $u$ 为假，条件为 $e^\ell\le F$。 [Lean 源码 · 用指数统一表示两类界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=19#L16)

### L21 Data.c_ge

$P.c$ 是若干非负项的和，其中包含 $N_0$ 和 $2d+6$。于是 $N_0,d\le P.c$。再用 $\varphi(N_0)\le N_0$ 及 $d>64$，得到其余下界。 [Lean 源码 · 常数的非负项与参数下界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=22#L21) · [常数定义](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l15-parametersc)

### L27 Data.r_odd

$r$ 是 $3$ 的正整数次幂，所以是奇数。 [Lean 源码 · 使用 $r$ 的幂表示](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L27)

### L30 Data.m_even

$m$ 是 $2$ 的正整数次幂，所以是偶数。 [Lean 源码 · 使用 $m$ 的幂表示](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=30#L29)

### L34 Data.placeClass_of_thick

厚位的同余条件适用于同时整除 $N_1$ 和 $N_0\,3^{c_s}$ 的模数。取共同约数 $N_0$，便得到所有厚位在模 $N_0$ 的单位群中的类都是 $-1$。 [Lean 源码 · 对厚位条件取 $N_0$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=35#L34)

### L38 Data.HasLogUpper

将方向参数取真，得到 $F$ 的对数上界 $|F|\le\exp(\ell)$。 [Lean 源码 · 对数上界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=38#L37)

### L41 Data.HasLogLower

将方向参数取假，得到对数下界 $\exp(\ell)\le F$。 [Lean 源码 · 对数下界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=41#L40)

### L43 Data.HasLogBound.pos

对数下界给出 $F\ge e^\ell>0$。 [Lean 源码 · 指数函数严格为正](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L43)

### L49 Data.HasLogBound.of_mem_Icc

设 $G\le F\le H$、$e^\ell\le G$、$|H|\le e^{\ell'}$。这给出 $F>0$ 及 $e^\ell\le F\le e^{\ell'}$。所以在下界方向可取任何不超过 $\ell$ 的指数，在上界方向可取任何不小于 $\ell'$ 的指数。两步都用指数函数的单调性。 [Lean 源码 · 从闭区间和指数顺序取得上下界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=51#L49)

## 上下界的运算

### L53 正自然数的界

若 $A\ge1$，则 $e^0\le A$。又因 $e^A\ge1+A>A$，它有上界指数 $A$。 [Lean 源码 · 正自然数和指数函数的界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=54#L53)

### L56 至少为二的数的界

$A\ge2$ 蕴含 $A\ne0$，因此直接适用正自然数的上下界。 [Lean 源码 · 复用正自然数的实例](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=57#L56)

### L59 常数一的界

$1=e^0$，故上下界指数都是 $0$。 [Lean 源码 · 指数在零点的值](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L59)

### L61 指数值的精确界

$e^c>0$，所以其绝对值仍是 $e^c$。上下界都能取指数 $c$。 [Lean 源码 · 指数为正并达到自身边界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L61)

### L63 Data.hasLogBound_mul

上界由 $|FG|=|F||G|\le e^\ell e^{\ell'}$。下界中的两个数都正，因而可以直接相乘得到 $FG\ge e^\ell e^{\ell'}$。乘积的指数都是 $\ell+\ell'$。 [Lean 源码 · 乘积的对数指数相加](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L63)

### L65 Data.hasLogBound_add

设 $M=\max(\ell,\ell')$。上界由 $|F+G|\le |F|+|G|\le2e^M\le e^{M+1}$。下界时两数都非负，和至少为其中较大的指数下界，即 $e^M$。 [Lean 源码 · 三角不等式和较大的指数](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=66#L65)

### L68 对下界取倒数

$F\ge e^\ell>0$ 给出 $F^{-1}\le e^{-\ell}$，所以倒数有上界指数 $-\ell$。 [Lean 源码 · 正数倒数使不等号反向](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L68)

### L70 对上界取倒数

已给下界保证 $F>0$。由 $F=|F|\le e^\ell$ 取倒数，得到 $F^{-1}\ge e^{-\ell}$。 [Lean 源码 · 先确定正性再取逆](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L70)

### L72 商的界

将 $F/G$ 写成 $F$ 与 $G^{-1}$ 的乘积，所给两个同方向的界经乘积公式合成，于是指数相加。 [Lean 源码 · 将除法还原成乘法](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L72)

### L74 自然幂的界

对上界使用 $|F^A|=|F|^A$，对下界使用正数取 $A$ 次幂保持顺序。因为 $(e^\ell)^A=e^{A\ell}$，所得指数为 $A\ell$。 [Lean 源码 · 非负底数的自然幂单调性](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L74)

### L76 平方根的界

实数平方根在非负区间单调，负数的实平方根按此处的定义取零。所以从 $|F|\le e^\ell$ 得 $\sqrt F\le e^{\ell/2}$。对下界，$F\ge e^\ell>0$，取平方根得 $\sqrt F\ge e^{\ell/2}$。 [Lean 源码 · 指数减半及平方根单调性](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L76)

### L78 自然数乘积的嵌入

两个自然数先相乘再映入实数，等于先映入再相乘。两种写法给出同一个对数界。 [Lean 源码 · 自然数嵌入保持乘法](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L78)

### L80 自然数和的嵌入

自然数到实数的嵌入保持加法。因此先在自然数中求和后再嵌入，所得数满足同一个界。 [Lean 源码 · 自然数嵌入保持加法](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L80)

### L82 自然幂的嵌入

自然数嵌入实数保持自然幂，所以可直接沿嵌入转移幂的对数界。 [Lean 源码 · 自然数嵌入保持幂](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L82)

### L84 向上取整的界

非负向上取整满足 $F\le\lceil F\rceil_+\le|F|+1$。所以给 $F$ 的对数下界仍适用，给 $|F|+1$ 的对数上界也适用。 [Lean 源码 · 取整在原数及绝对值加一之间](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L84)

### L86 B 的精确对数界

尺度先给出 $\log B\ge10^{12}P.c>0$，再由 $X\ge100\log B$、$W\ge10^6X$、$B\ge10^6W$ 得 $B>0$。因此 $B=e^{\log B}$，上下界指数都是 $\log B$。 [Lean 源码 · 从尺度取得正性并对对数取指数](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L86)

### L88 W 的精确对数界

由 $W\ge10^6X$ 且 $X\ge100\log B>0$，有 $W>0$。于是 $W=e^{\log W}$，上下界都取 $\log W$。 [Lean 源码 · 由尺度得到 $W>0$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L88)

### L90 指数 s 的界

$s\le32X$，而 $W\ge10^6X$，故 $s\le W=e^{\log W}$。 [Lean 源码 · 比较 $s$ 和 $W$ 的尺度](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L90)

### L94 Data.hasLogUpper_of_abs_le

若 $|G|\le F$、$|F|\le e^\ell$，则 $|G|\le F\le |F|\le e^\ell$。 [Lean 源码 · 用传递性传递绝对值上界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L94)

### L96 Data.hasLogUpper_of_le_of_nonneg

由 $G\ge0$ 得 $|G|=G$，所以 $G\le F$ 可用于上一条，传递上界。 [Lean 源码 · 非负量的绝对值等于自身](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=97#L96)

### L99 绝对值的上界

$\bigl|\,|F|\,\bigr|=|F|$，所以对 $F$ 的上界也就是对 $|F|$ 的上界。 [Lean 源码 · 重复取绝对值不改变取值](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L99)

### L101 差的上界

$|F-G|\le |F|+|G|$。两个上界相加后至多为 $2e^{\max(\ell,\ell')}\le e^{\max(\ell,\ell')+1}$，故得到所需指数。 [Lean 源码 · 差的三角不等式并复用加法界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=102#L101)

### L104 对数绝对值的上界

设 $e^{\ell'}\le F\le e^\ell$，令 $M=\max(\ell,-\ell')$。则 $|\log F|\le M$。由 $e^y\ge y$ 可将 $M$ 放宽到 $99B+e^{M-99B}$。又 $99B\le e^{99+\log B}$，于是两项之和至多为

$$
e^{\max(99+\log B,M-99B)+1}.
$$

这就是源码给 $\log F$ 的指数上界。 [Lean 源码 · 从区间两端给出对数的绝对值界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=106#L104)

### L111 Data.hasLogUpper_of_le

自然数 $B\le A$ 在实数中仍成立，因为二者非负，$A$ 的绝对值上界可直接传给 $B$。 [Lean 源码 · 自然数嵌入的单调性](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L111)

### L113 Data.hasLogLower_of_le

若 $e^{\ell'}\le G$ 且 $G\le F$，则 $e^{\ell'}\le F$。 [Lean 源码 · 传递指数下界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L113)

### L117 Data.lt_of_hasLogBound

由 $F\le |F|\le e^\ell$、$\ell<\ell'$ 及 $e^{\ell'}\le G$，得到 $F\le e^\ell<e^{\ell'}\le G$，从而 $F<G$。 [Lean 源码 · 用指数的严格单调性比较上下界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=117#L115)

### L121 Data.le_of_hasLogBound

上一条给出严格不等式 $F<G$，立即有 $F\le G$。 [Lean 源码 · 将严格界放宽为非严格界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=121#L119)

### L123 Data.nat_lt_of_hasLogBound

先用指数比较证明 $(A:\mathbb R)<(B:\mathbb R)$，再用自然数到实数的保序嵌入把结论转回 $A<B$。 [Lean 源码 · 将实数中的严格比较还原为自然数比较](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L123)

### L125 Data.nat_le_of_hasLogBound

自然数的严格比较 $A<B$ 蕴含 $A\le B$。 [Lean 源码 · 放宽自然数的严格界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L125)

## 秩、位点和素数

### L129 圆周率的界

$2\le\pi\le4$，且 $e^0\le2$、$4\le e^4$，所以源码给出的下界指数 $0$、上界指数 $4$ 都成立。 [Lean 源码 · 使用圆周率的基本数值界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L129)

### L131 m 的界

数据给出 $e^{X/2}\le m\le2e^{X/2}$。因 $2\le e^2$，上下界指数可分别取 $X/2$、$X/2+2$。 [Lean 源码 · 从 $m$ 所处区间导出指数界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L131)

### L133 r 的界

数据给出 $e^{5X}\le r\le3e^{5X}$，又 $3\le e^3$，故上下界指数可分别取 $5X$、$5X+3$。 [Lean 源码 · 从 $r$ 所处区间导出指数界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L133)

### L135 参数常数的上界

尺度给出 $P.c\le(\log B)/10^{12}\le B=e^{\log B}$，所以 $P.c$ 的上界指数可取 $\log B$。 [Lean 源码 · 用尺度条件比较参数常数和 $B$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L135)

### L137 Data.le_m

$P.c\ge64$，故 $X\ge100\log B\ge100\cdot10^{12}P.c$。于是 $e^{X/2}\ge10000$，与 $m$ 的下界合并即得。 [Lean 源码 · 比较 $10000$ 与 $m$ 的指数界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L137)

### L139 Data.r_add

由 $r\ge e^{5X}$、$m\le2e^{X/2}$ 和上述 $X$ 的下界，$m\le r+1$。所以定义 $k=r+1-m$ 中的自然数减法可以加回 $m$，得到 $r+1=k+m$。 [Lean 源码 · 验证自然数减法所需大小关系](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L139)

### L141 Data.k_le_r

$m\ge1$ 且 $k+m=r+1$，故 $k\le r$。 [Lean 源码 · 将 $m\ge1$ 代入和式](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L141)

### L143 k 的界

因 $2e^{X/2}\le e^{5X}/2$，有 $m\le r/2$。所以 $k=r+1-m\ge r/2\ge e^{5X-2}$。另一方面 $k\le r\le e^{5X+3}$。 [Lean 源码 · 用 $r/2$ 和 $r$ 夹住 $k$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=144#L143)

### L146 t 的界

$t=5r$，而 $e^{5X}\le r\le3e^{5X}$。因此 $t\ge e^{5X}$，$t\le15e^{5X}\le e^{5X+8}$。 [Lean 源码 · 代入 $t=5r$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L146)

### L148 二次幂与 m 的关系

数据中 $m=2^{a+1}$，$s=22(a+1)$，所以 $2^s=m^{22}$。对后者的同方向界原样传给前者。 [Lean 源码 · 展开两个幂并比较指数](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=149#L148)

### L151 位点倍率的界

位点倍率是 $3^{c_s}2^s$。由于 $2^s=m^{22}$，$m\ge e^{X/2}$ 给出下界 $e^{11X}$。对上界，$m\le2e^{X/2}$，且 $3^{c_s}\le3^5(s+1)$。由 $s\le32X$、$W\ge10^6X$ 得 $s+1\le W$，故

$$
\log(3^{c_s}2^s)
\le 11X+22\log 2+5\log 3+\log W
\le 11X+28+\tfrac16\log B
\le 11X+\tfrac15\log B .
$$

末式用 $\log B\ge10^{12}P.c$。这给出上下界指数。 [Lean 源码 · 取幂、控制 $3$ 的幂并合并尺度](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=152#L151)

### L155 Data.hasLogBound_f

无穷位数 $f=3^{c_s}2^s\varphi(N_0)$。欧拉函数的值至少为 $1$，且 $\varphi(N_0)\le P.c\le e^{P.c}$。乘入上一条的界，得到

$$
e^{11X}\le f\le e^{11X+(\log B)/5+P.c}.
$$

[数学证明 · 圆分扩张的无穷位数](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l168-parameterscard_infiniteplace_e) · [Lean 源码 · 将欧拉函数的界乘到倍率上](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=156#L154)

### L158 位点子集的基数上界

任一有限位点子集 $S\subseteq\Phi$ 有 $|S|\le|\Phi|=f$，所以对 $f$ 的上界可传给 $|S|$。 [Lean 源码 · 子集的基数不超过全集](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=159#L158)

### L161 末端秩的界

用 $k+m=r+1$ 和 $t=5r$ 将末端秩改写为 $n_m=k+m(t+1)=r+1+5mr$。它至少为 $mr\ge e^{5.5X}$。另一方面 $r,m\ge1$，所以 $n_m\le7mr\le42e^{5.5X}\le e^{5.5X+12}$。 [Lean 源码 · 把末端秩夹在两个指数界之间](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L161)

### L163 两颗辅助素数的界

数据要求每颗 $g_i$ 落在 $[b^{10},b^{11}]$。用 $B=\log b$，这就是 $e^{10B}\le g_i\le e^{11B}$。 [Lean 源码 · 直接将素数所在区间写成指数形式](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L163)

### L165 辅助素数乘积的界

$g=g_0g_1$。乘上两颗素数的下界或上界，分别得 $e^{20B}\le g\le e^{22B}$。 [Lean 源码 · 将乘积界用于两颗素数](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L165)

## 取整后的尺度与后续比较

### L169 Data.roundUp_mem_Icc

设 $F>0$，且 $N_1>0$。自然数向上取整满足 $F/N_1\le\lceil F/N_1\rceil<F/N_1+1$。乘 $N_1$ 后，得到 $F\le\operatorname{roundUp}(F)\le F+N_1$。 [Lean 源码 · 用向上取整的不等式并乘 $N_1$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=171#L167)

### L173 半间隙的界

$h_2=r^8$。从 $e^{5X}\le r\le e^{5X+3}$ 取八次幂，得到 $e^{40X}\le h_2\le e^{40X+24}\le e^{40X+25}$。 [Lean 源码 · 从 $r$ 的界取八次幂](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L173)

### L175 间隙的界

$h=2h_2$，所以下界仍可取 $e^{40X}$，上界为 $2e^{40X+25}\le e^{40X+27}$。 [Lean 源码 · 对半间隙的界乘二](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L175)

### L177 取整尺度 a 的界

由前面的倍率界和 $N_0\le P.c\le(\log B)/10^{12}$，

$$
N_1=N_0\,3^{c_s}2^s
\le \exp\!\bigl(11X+(\log B)/5+\log N_0\bigr)\le e^{12X}.
$$

最后用 $\log N_0\le N_0$ 与 $X\ge100\log B$。并且 $B\ge10^{12}X$，所以 $N_1\le e^B=b$。对 $a=\operatorname{roundUp}(xb)$，因 $x\ge1$，得 $xb\le a\le xb+N_1\le2xb\le e^{X+B+1}$。 [Lean 源码 · 对 $xb$ 使用取整区间和模数的上界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L177)

### L179 厚位权的取整界

$b_1=\operatorname{roundUp}(a/x)$。由 $xb\le a\le2xb$，有 $b\le a/x\le2b$，而 $N_1\le b$。因此 $e^{B-2}\le b\le b_1\le3b\le e^{B+2}$。 [Lean 源码 · 对 $a/x$ 使用取整区间](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L179)

### L181 其他位点权的取整界

$b_2=\operatorname{roundUp}(a/x_1)$。由 $xb\le a\le2xb$，有 $e^{B+X-W}\le a/x_1\le2e^{B+X-W}$。因为 $W\le B/10^6$ 且 $12X\le B/2$，$N_1\le e^{12X}\le e^{B+X-W}$。因此 $b_2\le3e^{B+X-W}\le e^{B+X-W+2}$，并保留下界 $e^{B+X-W}$。 [Lean 源码 · 对 $a/x_1$ 使用取整区间](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=182#L181)

### L184 有限和的上界

若 $|S|\le e^\ell$，且所有 $y\in S$ 都满足 $|v_y|\le e^{\ell'}$，则三角不等式给出 $|\sum_{y\in S}v_y|\le |S|e^{\ell'}\le e^{\ell+\ell'}$。 [Lean 源码 · 项数乘统一的项上界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=186#L184)

### L188 积的对数上界

若 $F,G$ 非零，实数对数满足 $\log(FG)=\log F+\log G$，所以 $|\log(FG)|\le|\log F|+|\log G|$。若一项为零，源码取 $\log0=0$，同一上界仍成立。 [Lean 源码 · 对数的乘积公式与零的情形](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L188)

### L190 幂的对数上界

自然幂满足 $\log(F^A)=A\log F$，在指数为零或底数为零时也与源码的取值相容。因此给定 $A\log F$ 的上界可直接转移。 [Lean 源码 · 沿幂的对数公式传递](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L190)

### L192 阶乘对数的上界

对 $A\ge1$，每个阶乘因子都不超过 $A$，故 $1\le A!\le A^A$，得到 $0\le\log(A!)\le A\log A$。$A=0$ 时两端都是零。因此 $A\log A$ 的上界也给出 $\log(A!)$ 的上界。 [Lean 源码 · 用阶乘不超过对应的自然幂](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=193#L192)

### L195 Data.hundred_mul_m_le_k

$100m\le200e^{X/2}$，而 $k\ge r/2\ge e^{5X}/2$。$X$ 的尺度下界使 $e^{4.5X}\ge400$，故 $100m\le k$。 [Lean 源码 · 比较 $100m$ 和 $k$ 的上下界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L195)

### L197 Data.k_pos

$k\ge r/2>0$，故自然数 $k$ 为正。 [Lean 源码 · 使用 $k$ 的正指数下界](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L197)

### L199 Data.n_mono

秩函数为 $n_j=k+j(t+1)$。系数 $t+1$ 为正，所以它随 $j$ 单调。 [Lean 源码 · 乘正数及加常数保持单调](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L199)

### L201 Data.k_even

$r$ 是奇数，$m$ 是偶数。由 $k+m=r+1$，等式右侧为偶数，因此 $k$ 也为偶数。 [Lean 源码 · 用和式比较奇偶性](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L201)

### L205 Data.t_odd

$t=5r$，两个因子都是奇数，故 $t$ 为奇数。 [Lean 源码 · 两个奇数的乘积仍为奇数](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L205)

### L207 Data.r_add_six_le_t

$r$ 是 $3$ 的正次幂，故 $r\ge3$。于是 $r+6\le5r=t$。 [Lean 源码 · 使用 $r\ge3$ 与 $t=5r$](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source#L207)

### L210 Data.k_add_t_add_one_le_h₂

$k\le r$ 且 $t=5r$，所以 $k+t+1\le6r+1\le7r$。由于 $r\ge3$，有 $r^7\ge7$，从而 $7r\le r^8=h_2$。 [Lean 源码 · 比较线性秩项与 $r$ 的八次幂](/?file=src%2FNew%2FData%2FMagnitudes.lean&view=source&end=210#L209)
