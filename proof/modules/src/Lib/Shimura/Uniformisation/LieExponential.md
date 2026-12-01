# 复环面上的 theta 平移与复李群指数映射

### L18 类型类实例 L18

复数标量乘和实数标量乘分别由复数乘法及实数的嵌入给出，两者由乘法交换律相容。采用已有的 SMulCommClass 实例。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L18)

### L20 类型类实例 L20

采用复数拓扑加法群已有的加法连续性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L20)

### L23 coe_fourierChar_eq_exp

展开 Real.fourierChar_apply 并交换指数中标量因子的顺序，得到 $\exp(2\pi it)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=24#L23)

### L27 FinComplexSpace

一个有限维复赋范空间带有赋范交换加法群结构、复赋范空间结构及其作为复模的有限生成性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L27)

### L31 类型类实例 L31

复数取其通常的范数和复标量作用，作为自身上的向量空间有单元素基。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L31)

### L33 类型类实例 L33

有限指标的函数空间采用逐点线性结构和有限积范数。各坐标的有限基经坐标嵌入给出该空间的有限生成性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L33)

### L37 RealComplexForm

取从 $V$ 到复连续对偶 $V\to_{\mathrm{cont},\mathbb C}\mathbb C$ 的实连续线性映射。因此形式第一变量实线性，第二变量复线性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L37)

### L41 类型类实例 L41

积空间取积范数及分量标量作用。把两个因子的有限生成集分别嵌入各自坐标得到整个积的有限生成集。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L41)

### L44 abbrev

满秩格是一个整数子模，要求其诱导拓扑离散，并且在实标量下张成 $V$。其中实张成的条件由 IsZLattice 表达。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L44)

### L51 LatticeForm

保留一个整数子模 $L$ 作类型参数，底层仍为 RealComplexForm。以后定义的 theta 空间和对偶格从该参数读出 $L$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L51)

### L54 RealComplexForm.pullForm

在第一变量先施加 $\phi$，得到 $B(\phi u,-)$。在所得连续线性泛函上再用 $\phi$ 预复合，结果为 $B(\phi u,\phi v)$。第一变量的复线性映射在复合时限制标量到 $\mathbb R$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=55#L54)

### L59 RealComplexForm.thetaSpace

取全纯函数中满足平移律的子空间。零函数满足条件。若 $f,g$ 满足条件，则线性组合仍全纯，并且平移后每一项都乘同一个 $\chi(l)\exp(B(l,z)+B(l,l)/2)$，故线性组合也满足同一平移律。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=61#L59)

### L65 RealComplexForm.riemannForm

对每个 $B$ 取 $E_B(u,v)=\operatorname{Im}(B(u,v)-B(v,u))/(2\pi)$。$B$ 在两变量都实线性，虚部与除以实常数也为实线性运算，故得到实双线性型。按此公式对 $B$ 取和逐点分配，得到加性映射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=66#L65)

### L70 RealComplexForm.riemannPhase

对 $E_B(u,v)$ 施加实数的标准加性特征，因此相位为 $\exp(2\pi i E_B(u,v))$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L70)

### L72 riemannForm_def

求值于 $(u,v)$，定义中的双线性型给出 $(\operatorname{Im}(B(u,v)-B(v,u)))/(2\pi)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L72)

### L76 IsAppellHumbert

要求 $B$ 的实部对称，$\lvert\chi(l)\rvert=1$ 对每个 $l\in L$ 成立，且对 $l,m\in L$ 有 $\chi(l+m)=\chi(l)\chi(m)\exp(\pi i E_B(m,l))$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=79#L76)

### L82 IsPosRiemann

以每个非零 $u$ 上的 $E_B(u,iu)>0$ 定义 Riemann 形式的正性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L82)

### L86 RealComplexForm.thetaShift

先把 $f$ 与 $z\mapsto z+a$ 复合，再逐点乘 $\exp(-B(a,z)-B(a,a)/2)$。两步都在复函数空间上复线性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=87#L86)

### L91 RealComplexForm.dualLattice

取 $E_B$ 对整数子模 $L$ 的 dualSubmodule。展开其成员条件，$v$ 属于该子模恰当于对每个 $l\in L$，$E_B(v,l)$ 都是整数的实数像。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=92#L91)

### L103 differentiable_of_symm

若 $B(u,v)=B(v,u)$，则借交换两变量和第二变量的复线性，得到 $B(cu,v)=cB(u,v)$。因此把 $B$ 视作到复连续对偶的复连续线性映射，连续线性映射可微。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=104#L103)

### L106 differentiable_thetaShift

指数因子是复仿射函数取复指数，故全纯。平移 $z\mapsto z+u$ 全纯，所以它和 $f$ 的复合全纯。用乘积的可微性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=107#L106)

### L109 riemannForm_pullForm

将拉回形式代入 Riemann 形式定义，其两个求值分别为 $B(\phi u,\phi v)$ 和 $B(\phi v,\phi u)$，即右边的定义。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L109)

### L113 riemannForm_swap

交换 $u,v$ 将取虚部前的差变为负值，得到 $E_B(v,u)=-E_B(u,v)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L113)

### L115 riemannForm_self

令两个变量相等，取虚部前的差本身为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L115)

### L117 eq_zero_of_exp_eq_one

若实线性映射 $\phi$ 非零，则其像为整个一维实空间。取 $x$ 使 $\phi(x)=1/2$，它的加性特征为 $\exp(\pi i)=-1$，与假设矛盾。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=119#L117)

### L121 thetaShift_zero

当平移向量为零，$B(0,z)=B(0,0)=0$，指数因子为 $1$，自变量仍是 $z$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L121)

### L123 thetaShift_mul

$(B+B')$ 的指数因子按 exp_add 分成两个因子，平移后的 $fg$ 按点乘的定义分解，重排因子得到右端。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=124#L123)

### L126 thetaShift_pow

$nB$ 的指数为原指数的 $n$ 倍，取指数便为原因子的 $n$ 次幂。$(f^n)(z+u)=f(z+u)^n$，合并两个幂。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L126)

### L128 isPosRiemann_of_re_pos

对 $u\ne0$，也有 $iu\ne0$。利用第二变量的复线性计算
$$
2\pi E_B(u,iu)=\operatorname{Re}B(u,u)+\operatorname{Re}B(iu,iu).
$$
右边两项由假设都正，且 $2\pi>0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=129#L128)

### L131 IsPosRiemann.nsmul

由 Riemann 形式映射对 $B$ 的加性，$E_{nB}=nE_B$。$n\ne0$ 使实数标量 $n$ 正，故保持每个非零方向上的正性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=132#L131)

### L134 类型类实例 L134

用 NeZero 取 $n\ne0$，应用 IsPosRiemann.nsmul。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L134)

### L141 IsAppellHumbert.poincareTerm

对 $l\in L$，取 $\exp(B(x,y-x+l)-B(l,y)-B(l,l)/2)$，除以 $\chi(l)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=142#L141)

### L146 IsAppellHumbert.poincareSeries

在格点 $l\in L$ 上对 poincareTerm 取无穷和，定义 $(x,y)$ 处的值。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L146)

### L148 mem_dualLattice_nsmul

展开两种格成员条件。对每个 $l\in L$ 有 $E_{mB}(a,l)=mE_B(a,l)=E_B(ma,l)$，故两边要求同一个数为整数。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=149#L148)

### L155 IsAppellHumbert.sub_eq_riemannForm

由实部对称，$B(u,v)-B(v,u)$ 的实部为零。其虚部按定义为 $2\pi E_B(u,v)$，用复数的实部、虚部判等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=156#L155)

### L158 IsAppellHumbert.thetaShift_thetaShift

展开两次平移的指数，与按 $u+v$ 平移的指数相减。双线性展开后只剩 $(B(u,v)-B(v,u))/2$。由 L155，此差是 $\pi iE_B(u,v)$，用 exp_add 得所需因子。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=159#L158)

### L161 IsAppellHumbert.add

两形式之实部对称性相加，两半特征的模相乘为 $1$。将两条半特征律相乘，再用 $E_{B+B'}=E_B+E_{B'}$ 及 exp_add 合并相位。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L161)

### L163 IsAppellHumbert.neg

$-B$ 的实部仍对称，$\chi(l)^{-1}$ 的模为 $1$。对原半特征律取逆，用 $E_{-B}=-E_B$，得到新律。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L163)

### L165 IsAppellHumbert.nsmul

$nB$ 保持实部对称，$\chi(l)^n$ 的模为 $1$。将原半特征律取 $n$ 次幂，并把相位的 $n$ 次幂写为 $E_{nB}$ 所给的相位。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L165)

### L167 IsAppellHumbert.shift

因 $C$ 的 Riemann 形式双线性，$l\mapsto \exp(2\pi i E_C(l,a))$ 是模为 $1$ 的加性特征。把这一特征乘到 $\chi$ 上保持关于 $B$ 的半特征律，$B$ 的实部对称性也照旧成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=168#L167)

### L170 IsAppellHumbert.thetaShift_comm

依 L158 分别展开两种顺序的平移。由于 $E_B(v,u)=-E_B(u,v)$，两相位之比为 $\exp(2\pi iE_B(u,v))$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=171#L170)

### L173 IsAppellHumbert.ne_zero

在格上 $|\chi(l)|=1$，而零的范数为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L173)

### L175 IsAppellHumbert.le_dualLattice

对 $l,m\in L$，用两种顺序写 $\chi(l+m)=\chi(m+l)$ 的半特征律。由 L173 可约去 $\chi(l)\chi(m)$。反对称性于是给出 $\exp(2\pi iE_B(l,m))=1$。由标准加性特征的核为 $\mathbb Z$，$E_B(l,m)$ 是整数，故 $l$ 属于对偶格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=177#L175)

### L179 IsAppellHumbert.exp_riemannForm_pow_eq_one

L175 说明 $E_B(na,mb)=nmE_B(a,b)$ 是整数。题中的幂等于 $\exp(2\pi i\,nm E_B(a,b))$，所以为 $1$，也涵盖指数为零的情形。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=181#L179)

### L183 IsAppellHumbert.of_riemannForm_eq

令 $\Delta=B'-B$。由 L155 和两 Riemann 形式相同，$\Delta$ 对称，故由 L103 可视为在两个变量都复线性的连续形式。于是 $g(z)=\exp(\Delta(z,z)/2)f(z)$ 全纯。对 $l\in L$，对称性给出 $\Delta(z+l,z+l)-\Delta(z,z)=2\Delta(l,z)+\Delta(l,l)$。用 $f$ 的平移律并合并指数后，$g$ 的新因子为 $\chi(l)\exp(B'(l,z)+B'(l,l)/2)$。按格上的假设将 $\chi(l)$ 改写为 $\chi'(l)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=187#L183)

### L191 thetaShift_of_mem

将 $f(z+l)$ 的平移律代入 thetaShift 的公式，两个相反的指数因子抵消，得到 $\chi(l)f(z)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L191)

### L193 IsAppellHumbert.thetaShift_add_mem

L158 把先作用 $l$ 再作用 $u$ 的复合写为相位乘按 $u+l$ 的平移。另由 L191，前一作用只乘 $\chi(l)$，且后续作用复线性。将相位移到另一侧得所列式子。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=195#L193)

### L197 IsAppellHumbert.thetaShift_mem

由 L106，$B.\mathrm{thetaShift}(a)f$ 全纯。对于 $l\in L$，用 L170 把按 $l$ 的作用移过按 $a$ 的作用，再用 L191。结果为 $\chi(l)\exp(2\pi i E_B(l,a))$ 倍，即新半特征的平移律。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=198#L197)

### L200 IsAppellHumbert.thetaShift_mem_of_dual

由对偶格条件，$E_B(a,l)\in\mathbb Z$，反对称性给出 $E_B(l,a)\in\mathbb Z$。因而 L197 的新增相位在格上恒为 $1$，得原空间的平移律。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=201#L200)

### L205 IsAppellHumbert.thetaShiftEnd

把复线性 thetaShift 限制到 theta 空间。因 $a$ 在对偶格，L200 使它保持该空间，因此定义一个自同态。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=206#L205)

### L210 thetaSpace.mul

两个因子全纯，乘积也全纯。对每个 $l\in L$ 将两条平移律相乘，并用 exp_add 合并其指数，所得形式为 $B+B'$，乘子为 $\chi\chi'$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L210)

### L212 thetaSpace.pow

$f^n$ 全纯。将 $f$ 的平移律取 $n$ 次幂，指数乘 $n$、乘子变为 $\chi^n$，得到对应的 theta 空间成员条件。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source#L212)

### L222 exists_lie_exponential

设坐标为 $\phi:G\to V$，局部逆为 $\psi$。取闭零邻域 $C$，在其上 $\psi\phi$ 为恒等且 $\phi$ 连续。由 $\psi(0)=0$ 及连续性，充分小的 $b,c$ 满足 $\psi(b)+\psi(c)\in C$。记坐标加法为 $A(b,c)=\phi(\psi(b)+\psi(c))$。它在两坐标轴上靠近零时为恒等，故其零点导数为 $(b,c)\mapsto b+c$，解析性给出严格可微性。

沿自然数的一个非主超滤，称 $x$ 与 $v$ 对应，若有 $b_n$ 使 $nb_n\to v$ 及 $n\psi(b_n)\to x$。取 $b_n=v/n$，由紧性，第二列存在超滤极限，故每个 $v$ 有对应点。该关系可相加。若 $b_n,c_n$ 分别见证两对关系，则 $b_n,c_n\to0$，取 $A(b_n,c_n)$ 作和的见证。加法的导数给出 $nA(b_n,c_n)\to v+w$，且 $\psi A(b_n,c_n)=\psi(b_n)+\psi(c_n)$ 最终成立，故群中的倍数趋于 $x+y$。

对任意 $\epsilon>0$，严格可微性给出 $r>0$，当 $(1+\epsilon)\|nb\|<r$ 时，$n\psi(b)\in C$ 且
$$
\|\phi(n\psi(b))-nb\|\le\epsilon\|nb\|.
$$
对 $n$ 归纳。由前一步的估计，$\|\phi(n\psi(b))\|\le (1+\epsilon)\|nb\|$。加上 $\|b\|$ 仍小于 $r$，因为 $(1+\epsilon)\|(n+1)b\|<r$。比较 $A(\phi(n\psi(b)),b)$ 与 $A(\phi(n\psi(b)),0)$，一步误差不超过 $\epsilon\|b\|$，而加法仍落在 $C$ 中。相加误差，并用 $\|(n+1)b\|=\|nb\|+\|b\|$。这就证明归纳。对足够小的 $v$ 将此估计用于见证 $b_n$，因 $C$ 闭且 $\phi$ 在其上连续，取极限给出 $\psi\phi(x)=x$ 及 $\|\phi(x)-v\|\le\epsilon\|v\|$。

特别在 $v=0$ 时只可能有 $x=0$。将同一 $v$ 的两个候选分别与 $-v$ 的一个对应点相加，得到两候选相等。因此关系定义 $e(v)$，其加性来自关系可相加。由任意 $\epsilon$ 的估计，$\phi e$ 在零处的导数为恒等，且 $e$ 在零附近落在坐标内。对小 $x$，$\phi e(x+y)$ 在 $y=0$ 附近可写作 $A(\phi e(x),\phi e(y))$。用 $A$ 在附近的解析性和 $\phi e$ 在零处可微，得 $\phi e$ 在零的邻域可微，因而在零处复解析。

由严格导数为恒等，局部逆函数定理使 $\phi e$ 的零邻域像仍为零邻域。用 $\psi$ 与 $\phi$ 的局部逆关系，$e$ 的零邻域像含 $G$ 的零邻域。因此 $e(V)$ 是开子群，紧群对开子群的离散商有限。恒等导数也排除趋于零的非零核元，故核离散。若核不实张成 $V$，取实线性泛函 $\lambda$ 杀掉核而 $\lambda(v)\ne0$。由紧群中正整数倍反复回到零的任意邻域，可取 $n\ge1$ 及 $b$ 使 $e(b)=n e(v)$ 且 $|\lambda(b)|<|\lambda(v)|$。但 $b-nv$ 在核中，故 $\lambda(b)=n\lambda(v)$，矛盾，因而核为满秩格。

最后对所给 $\gamma$，取 $F=D(\phi\gamma)_0$。每个 $z$ 上令 $b_n=\phi(\gamma(z/n))$，差商给出 $nb_n\to Fz$。由 $\gamma$ 在零处连续，最终 $\psi(b_n)=\gamma(z/n)$，其 $n$ 倍等于 $\gamma(z)$。因此 $\gamma(z)$ 与 $Fz$ 对应，由唯一性得到 $e(Fz)=\gamma(z)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean&view=source&end=274#L222)
