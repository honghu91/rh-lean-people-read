# 标准行列数据、局部 Gauss 和与剪切

设 $F$ 满足 Lean 的半局部域条件，带紧开的整数环 $\mathcal O$ 和其中的拓扑幂零元 $\varpi$，其中 $\varpi$ 在 $F$ 内可逆。主要例子是有限多个非阿基米德局部域的乘积，此时 $\varpi$ 是各位置的均匀化元组。写 $\chi_{\rm inv}(x)$ 为单位上的 $\chi(x)^{-1}$，在非整数单位处取零。 [半局部域与温和特征标的假设](/proof/notes?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean#l47-semilocalfield "从这组定义或引理的第一条中文小节开始")

### L22 TameLocalChar.invOnUnits_unif_mul_add

对 $s\in\mathcal O$，加上 $\varpi s$ 保持 $x$ 是否整。若 $x$ 整，改动前后有相同的剩余类。温和角色的截断逆由剩余类决定，并在非单位剩余类上取零，故 $\chi_{\rm inv}(x+\varpi s)=\chi_{\rm inv}(x)$。若 $x$ 有不整分量，两个函数值都是零。 [Lean 源码 · 分整与不整两种情形检查平移周期](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=25#L22)

### L27 TameLocalChar.norm_eq_one

整数单位的剩余类在有限剩余环的单位群中具有有限阶。按温和条件，$\chi$ 在该单位上的值是该剩余类的角色值，故其某个正整数次幂为 $1$，从而其模为 $1$。 [Lean 源码 · 由有限剩余单位群得到角色模长](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=29#L27)

### L31 TameLocalChar.isLocallyConstant_invOnUnits

$\varpi\mathcal O$ 是零点的开邻域。L22 说明 $\chi_{\rm inv}$ 在其每个平移陪集内恒定，故在每一点局部常值。 [数学证明 · 截断逆的整数平移周期](#l22-tamelocalcharinvonunits_unif_mul_add) · [Lean 源码 · 用开理想给出常值邻域](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=34#L31)

### L36 invOnUnits_mul

设 $x,y\in\mathcal O$。在交换环 $\mathcal O$ 中，乘积 $xy$ 为单位当且仅当 $x,y$ 都为单位。若均为单位，逆角色的乘法性给结论。其余情形，$\chi_{\rm inv}(xy)$ 和 $\chi_{\rm inv}(x)\chi_{\rm inv}(y)$ 都等于零。 [Lean 源码 · 在整数环内用单位的乘积判据](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=38#L36)

### L46 stdColDatum

固定行矩阵 $s$。给列矩阵 $Y$，若 $Y$ 整，取方阵 $sY$ 的行列式并施加 $\chi_{\rm inv}$。若 $Y$ 不整，取零。因此在整 $Y$ 的支撑上，仍需 $\det(sY)$ 是整数单位。 [Lean 源码 · 定义标准列数据及整数指标](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=46#L44)

### L50 stdRowDatum

把固定行 $s$ 和变量行 $X$ 拼在一起，按给定双射把行标重排，得到方阵 $[s;X]_e$。对它使用固定矩阵为单位矩阵的标准列数据。于是方阵在 $\operatorname{GL}_n(\mathcal O)$ 内时，值为 $\chi(\det[s;X]_e)^{-1}$；其余处为零。 [Lean 源码 · 将堆叠并重排的标准行数据写成列数据](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=50#L48)

### L54 isPrimitiveMatrix_iff_isIntegralUnit_det

对整方阵 $A$，若有整左逆 $B$，取 $BA=I$ 的行列式可知 $\det(A)$ 是整单位。反之，若 $\det(A)$ 是整单位，则伴随矩阵整，$\det(A)^{-1}\operatorname{adj}(A)$ 是整左逆。故方阵原始性等价于整性与行列式为整单位。 [Lean 源码 · 取行列式并由伴随矩阵构造整逆](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=57#L52)

### L62 Membership.mem.transpose_mem_schwartzBruhat

矩阵转置是连续且有连续逆的线性坐标重排，保持局部常值和紧支撑。若原函数在某矩阵的转置处非零，由原支撑条件，该转置有左逆。这正是复合转置后函数的支撑要求。 [Lean 源码 · 沿转置搬运 Schwartz–Bruhat 条件](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=63#L61)

### L65 schwartzBruhat.of_support_primitive

假设 $\Psi$ 局部常值，且每个非零输入矩阵均原始。原始矩阵整，所以非零集合的闭包包含在紧闭的整矩阵集合内。原始性同时给出左逆。于是 $\Psi$ 的支撑紧，且非零处满足给定左逆条件，故属于相应的 Schwartz–Bruhat 空间。 [Lean 源码 · 用紧整数盒及原始矩阵的左逆验证支撑](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=67#L65)

### L69 invOnUnits_eq_mul_of_unit

若 $t$ 是整数单位，乘 $t$ 或其整数逆保持整单位条件。若 $x$ 为单位，$\chi(xt)^{-1}=\chi(x)^{-1}\chi(t)^{-1}$；乘回 $\chi(t)$ 得结论。若 $x$ 在单位域外，两边都是零。 [Lean 源码 · 消去整数单位的角色](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=70#L69)

### L72 isIntMatrix_of_stdColDatum_ne_zero

设 $s$ 整且标准列函数在 $Y$ 上非零。其整数指标先给 $Y$ 整，故 $sY$ 也整。截断逆的非零性再给 $\det(sY)$ 是单位。由 L54，$sY$ 有整左逆。 [数学证明 · 行列式判定原始性](#l54-isprimitivematrix_iff_isintegralunit_det) · [Lean 源码 · 从函数非零依次读出两个整性条件](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=74#L72)

### L76 isPrimitiveMatrix_of_stdColDatum_ne_zero

由 L72，$Y$ 整，且 $sY$ 有整左逆 $R$。于是 $Rs$ 也是整矩阵，且 $(Rs)Y=I$。因此 $Y$ 原始。 [Lean 源码 · 将 $sY$ 的整左逆与 $s$ 合成](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=78#L76)

### L80 isPartner_stdRowDatum_stdColDatum

假设 $s$ 整。若标准行函数在 $X$ 非零，堆叠方阵 $[s;X]_e$ 为整可逆，取其逆为 $k$，则 $X$ 是 $k^{-1}$ 的末行块。若标准列函数在 $Y$ 非零，L76 得 $Y$ 原始，整框架补全引理将 $Y$ 写作某整可逆 $k$ 的首列块。

对任一整可逆 $k$，取 $X$、$Y$ 分别为这两块。乘开 $[s;X]_e k$，由末行块是逆的末行，得到下侧块为 $(0,I)$，左上块为 $sY$。所以 $\det([s;X]_e)\det k=\det(sY)$。$\det k$ 是单位，两个数据的非零条件一致；在非零时，取逆角色得 $\Phi_s(X)=\chi(\det k)\Psi_s(Y)$。三条性质正给出伴随数据关系。 [数学证明 · 伴随数据的支撑和角色条件](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean#l27-ispartner) · [Lean 源码 · 用行列式恒等式核对标准行列数据](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=86#L80)

### L90 stdColDatum_mem_schwartzBruhat

对整 $s$，$Y\mapsto\det(sY)$ 连续，复合局部常值的 $\chi_{\rm inv}$ 仍局部常值。整数矩阵集合开且闭，乘其指标保持局部常值。由 L76，非零输入原始，再用 L65 得标准列函数是以有左逆矩阵为非零域的 Schwartz–Bruhat 函数。 [Lean 源码 · 局部常值和原始支撑分别验证](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=93#L90)

### L98 stdRowDatum_mem

沿 $X\mapsto[s;X]_e$ 复合单位矩阵的标准列函数。此连续映射使函数局部常值。非零时方阵整可逆，所以 $X$ 整，支撑落在紧整数盒中。把 $\operatorname{GL}_n(\mathcal O)$ 的逆取相应列块，给出 $X$ 的右逆。因此标准行函数属于以 $X^{\mathsf T}$ 有左逆为支撑条件的 Schwartz–Bruhat 空间。 [Lean 源码 · 从整可逆堆叠矩阵构造行块的右逆](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=101#L95)

### L107 IntegralFrame

整标架由三列块 $(K,I,L)$ 和三行块 $(K',I',L')$ 组成。每组三块拼在一起都具有整数系数，且两个拼接方阵互为逆。行块因此读取对应列块的坐标。 [Lean 源码 · 整标架及对偶行块的字段](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=110#L105)

### L115 submatrix_id_mul

先按 $f$ 选 $M$ 的行再右乘 $N$，每个新矩阵项仍是对应原行与 $N$ 的列内积。因此等于先算 $MN$ 再按 $f$ 选行。 [Lean 源码 · 由矩阵乘积定义得到行选择等式](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=116#L114)

### L123 exists_local_gauss_sum

设 $\psi$ 是导子为整数环的加法字符，$\chi$ 是温和特征标，因而截断逆在剩余环下降为本原角色。归一化 $\operatorname{vol}(\mathcal O)=1$，记 $Q=|\mathcal O/\varpi\mathcal O|$。要算

$$
J(t)=\int_{\mathcal O}\chi_{\rm inv}(x)\psi(tx)\,dx.
$$

若 $\varpi t\in\mathcal O$，被积函数只依赖 $x$ 的剩余类。乘法部分由温和条件下降，加法部分由 $\varpi t$ 整及 $\psi$ 的导子下降。每个剩余陪集体积为 $Q^{-1}$，所以 $J(t)$ 是秩一剩余环 Gauss 和乘 $Q^{-1}$。该 Gauss 和在剩余参数 $\overline{\varpi t}$ 为单位时，等于在参数 $1$ 的 Gauss 和乘 $\chi(\varpi t)$，在非单位时为零。参数 $1$ 的 Gauss 和的平方模为 $Q$，所以把它除以 $Q$ 所得的常数 $\gamma$ 满足 $|\gamma|^2=Q^{-1}$。

若 $\varpi t\notin\mathcal O$，导子条件给某 $s\in\mathcal O$ 使 $\psi(t\varpi s)\ne1$。用 $x\mapsto x+\varpi s$ 平移积分，保持 $\chi_{\rm inv}$，并将积分乘上这个非平凡字符值，故 $J(t)=0$。两种情形合并，只有 $\varpi t$ 为整单位时 $J(t)=\gamma\chi(\varpi t)$，其余处为零。 [数学证明 · 有限剩余环 Gauss 和的变换、消失及模长](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l73-matrix_gauss_sum) · [Lean 源码 · 分剩余陪集积分，再用平移消去不整参数](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=145#L118)

### L147 IntegralFrame.blocks_spec

把整标架及逆的整数条件逐块读取。将逆的行块矩阵乘原列块矩阵，积为单位矩阵，因此匹配的行列块乘积是相应单位矩阵，其他配对为零。 [Lean 源码 · 从互逆条件提取各个块恒等式](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=150#L147)

### L153 IntegralFrame.stdDatum

给定函数 $G$ 与输入矩阵 $Y$。$Y$ 整时，用原标架的两列块乘出 $(YK\mid YI)$，再由 $G$ 取值；否则取零。 [Lean 源码 · 定义带整格指标的标架坐标数据](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=154#L152)

### L159 shear_invariant

设 $s$ 整，给定列 $u$ 与行 $r$，满足 $su=ru=0$。写 $\Psi_0=\operatorname{stdColDatum}(\chi,s)$，$\Psi_1(Y)=\Psi_0(Y+urY)$。假设两函数都在 $M$，而线性泛函 $\Lambda$ 对所有 $Y\mapsto Y+uzsY$ 的拉回不变。

对整矩阵 $t$ 引入剪切 $\tau_t(Y)=Y+u(rt)(sY)$。它的逆是 $\tau_{-t}$，因为 $su=0$。固定数据 $\Psi\in M$，沿 $t$ 取归一化的整矩阵 Haar 平均。拉回族作为函数值的族在紧参数集上局部常值，故平均是有限线性组合。由假设，每一项的 $\Lambda$ 值仍是 $\Lambda(\Psi)$，所以平均也给同一个值。 [数学证明 · 在紧参数集上平均局部常值族](/proof/notes?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean#l37-integral_mem_of_islocallyconstant) · [Lean 源码 · 应用局部常值平均](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=170#L159)

固定输入 $Y$。若沿 $Y+u\rho$ 的所有点的 $\Psi_0$ 都为零，两份平均都为零。否则选 $\rho$ 使 $Y_0=Y+u\rho$ 给出非零值。由 L72，$Y_0$ 整，且 $Q=sY_0=sY$ 有整左逆；$Q$ 是方阵，故 $Q^{-1}$ 整。取 $t_0=Y_0Q^{-1}$，则 $t_0$ 整，且 $rt_0(sY)=rY_0=rY$。条件 $ru=0$ 还给 $r\tau_t(Y)=rY$，所以

$$
\Psi_1(\tau_t(Y))=\Psi_0(\tau_{t+t_0}(Y)).
$$

整矩阵加法群的 Haar 平均在 $t\mapsto t+t_0$ 下保持，从而两份平均逐点相等。施加 $\Lambda$，得到 $\Lambda(\Psi_1)=\Lambda(\Psi_0)$。 [Lean 源码 · 在每个非零平移纤维中构造保持 Haar 测度的整平移](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=174#L171)

[Lean 源码](/?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean&view=source&end=174#L159)
