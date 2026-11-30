# 奇异自守形式的中心系数与整可逆指标

本节沿一条额外的各向同性直线作 Fourier 展开。先通过剪切将一般指标化为分块上三角形，再用整数格的分母指数作归纳。结论说明，在给定局部不变性下，整可逆指标上的消失可传到其余指定点。 [数学证明 · 中心 Fourier 系数及其变换](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l48-spacesplittingcentrecoeff)

### L24 交换两条标架后的适配性

对向分裂 $D^{\rm symm}$ 交换 $k,l$ 并保持余空间嵌入。其阿代尔标架是原标架的列置换，无穷位的列正交归一与有限位整性都保持。 [Lean 源码 · 将适配性沿列置换传给对向分裂](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=24#L24)

### L27 isIntMatrix_kAdelic_and_lCoord

适配性的整性部分给 $k_{\mathbb A}$ 的有限系数都整。坐标矩阵 $l^\flat=k_{\mathbb A}^*\varepsilon$ 的有限部分只是 $k_f^*$，因为有限标准型为单位型，且整有限阿代尔对共轭封闭。故两个矩阵都在有限整数阿代尔的拉回子环上整。 [Lean 源码 · 用有限标准型与共轭稳定性检查两矩阵](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=29#L26)

### L33 exists_isBaseAdapted_reindex

给定 $e:\mathrm{Unit}\simeq p$，按 $e$ 同时重排原来的两组各向同性列，保留余空间列。Gram 等式按同一双射重排后仍为新索引的双曲型，秩条件由双射保持。由重排后的 Gram 等式构造单位索引的分裂，其阿代尔标架只是列置换，所以仍适配。 [Lean 源码 · 由重排后的 Gram 等式构造直线分裂](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=36#L33)

### L41 exists_isBaseAdapted_stage

给定 $e:n_1\sqcup q\simeq p$。把按 $e$ 读出的 $n_1$ 对双曲列放到外层分裂，$q$ 对及原余空间列放到中间空间。原 Gram 等式重排后正是 $n_1$ 个双曲平面和 $\operatorname{hypSum}(q,V)$ 的直和型，所以可从重排列构造第一层分裂。中间空间的标架多了 $q$ 个标准双曲平面的标架，换到这个标架只乘已知列正交归一且有限整的块对角矩阵，适配性保持。

再合成第二层标准分裂，去掉中间的 $q$ 个双曲平面。合成框架的各向同性列先读 $n_1$ 块，再读送入外层余空间的 $q$ 块，正是原 $k$ 沿 $e$ 的重排。剩余嵌入仍为原 $\iota$。 [Lean 源码 · 由分组的 Gram 等式构造两层标架并比较合成列](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=47#L38)

### L51 适配分裂的合成

若 $D,A$ 都适配，先用 $D$ 的阿代尔标架，在其中的余空间块乘 $A$ 的阿代尔标架。相应矩阵乘积中，第二个因子是双曲块的恒等与 $A$ 标架的直和，两个因子都保持无穷位列正交和有限整性。随后重排列得到合成分裂的规定块次序，因此合成适配。 [Lean 源码 · 乘块对角标架后重排列](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=53#L51)

### L69 Space.Splitting.symm_adelic

交换有理标架 $k,l$ 后，阿代尔标架随之交换，余空间嵌入保持。读 $l$ 的坐标原由 $k^*\varepsilon$ 给出，交换后成为原来的 $k^\flat$。余空间坐标保持，交换两次恢复原分裂。 [Lean 源码 · 展开对向分裂的各个阿代尔块](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=70#L68)

### L73 Space.Splitting.comp_lCoord

合成框架的 $k$ 列块为 $(k_A,\iota_A k_B)$。将它们分别共轭转置后乘外层标准型 $\varepsilon$。第一行块为 $l_A^\flat$。第二行块用 $\iota_A^\flat=\varepsilon_0\iota_A^*\varepsilon$ 与 $l_B^\flat=k_B^*\varepsilon_0$，变成 $l_B^\flat\iota_A^\flat$。 [Lean 源码 · 从合成框架读出两组对偶坐标](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=74#L72)

### L78 Space.Splitting.borderedCentreCoeff

先沿直线分裂 $A$ 再沿 $B$ 合成。在这个中心上取指标

$$
R_\sigma=\begin{pmatrix}\sigma_0&\sigma_1\\0&T\end{pmatrix},
\qquad \sigma=(\sigma_0,\sigma_1).
$$

定义带首行的中心系数为 $C_{R_\sigma}(f)$。 [Lean 源码 · 组装首行和固定的右下指标](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=78#L76)

### L82 Space.Splitting.RadicalInvariant

固定阿代尔支撑幂等元 $e$ 和点 $g$。要求对任意首行指标 $\sigma$，凡酉元 $\nu$ 能写成矩阵 $1+\bar e\,k_A c-e\,a$ 且 $c k_A=0$，带首行的中心系数在 $\nu g$ 与 $g$ 处相等。此条件用于消去只在指定有限位发生的剪切和平移。 [Lean 源码 · 两个支撑上的酉矩阵变形与系数不变性](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=84#L80)

### L97 Space.Splitting.shearElt

把 $A$ 换成对向分裂，再与 $B$ 合成。对这个合成分裂取中心元，中心矩阵的唯一非零块是右上行 $x$。它在原合成标架上把 $k_A$ 变为 $k_A-\iota_A k_B x^*$，并保持 $B$ 的嵌入框架。 [Lean 源码 · 将剪切写成对向分裂的中心元](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=97#L95)

### L103 Space.Splitting.actsOnFrame_shearElt

在中心矩阵公式中代入 L97 的单个右上块。对向分裂的首列是 $l_A$，所以其对偶坐标读取原 $k_A$ 分量。由标架之间的双曲配对，减去的共轭块把 $k_A$ 送到 $k_A-\iota_A k_B x^*$，其余 $B$ 标架保持。因而在 $(k_A,\iota_Ak_B)$ 上的作用矩阵为 $\left(\begin{smallmatrix}1&0\\-x^*&I\end{smallmatrix}\right)$。 [Lean 源码 · 在两个原标架块上逐列计算剪切](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=104#L103)

### L109 Space.Splitting.RadicalInvariant.borderedCentreCoeff_radicalElt_mul

设有限位集 $S$ 非空，$e=e_S$，并且在 $g$ 有 L82 的不变性。若 $C_{R_\sigma}(f)(g)\ne0$，先证明 $\sigma=0$。对合成分裂取中心矩阵 $M=e[v,0]$，其中只保留首列 $v$。中心元的矩阵为 $1+k_{\mathrm{comp}}(M-M^*)l_{\mathrm{comp}}^\flat$。其中 $-M^*$ 的项有左因子 $\bar e k_A$，相应右因子消去 $k_A$，所以此中心元属于 L82 所指定的变换。由不变性及中心平移公式，$\psi(\operatorname{tr}(R_\sigma M))=\psi(\sigma ev)$ 必须为 $1$。对有理首列加上支撑于 $S$ 的首列，字符仍为 $1$。这类列由强逼近稠密，连续性和迹配对的非退化性遂给 $\sigma=0$。 [数学证明 · 有理矩阵加指定有限分量的稠密性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean#l41-denserange_rat_matrix_add) · [Lean 源码 · 用中心字符和非零系数迫使首行为零](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=116#L106)

现在考察 $C_{R_0}(f)(n_A(c,z)g)$。由同一强逼近和系数连续性，可以先取 $c=x_{W_0}^{-1}Y+ey$，其中 $Y$ 有理。幺幂乘法将有理列部分写成左侧有理元，余列为 $ey$，中心参数相应调整。有理元在合成各向同性框架上是对角为 $1,I$ 的块上三角元，它的共轭作用保持 $R_0=\operatorname{diag}(0,T)$。故可以消去有理列部分。剩余中心参数只用合成中心的左上块来消去，而 $R_0$ 在这一块的字符为 $1$。最后 $n_A(ey,0)$ 的矩阵是

$$
1+\bar e\, k_A\bigl[y^*\varepsilon_0
 (\iota_A^\flat-\tfrac12 e y\,l_A^\flat)\bigr]
-e\,\iota_A y\,l_A^\flat .
$$

括号中的行矩阵消去 $k_A$，故可用 L82 将它也移去。因此对所有 $c,z$，该系数等于 $C_{R_0}(f)(g)=C_{R_\sigma}(f)(g)$。 [数学证明 · 有理框架作用下的指标变换](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l107-spacesplittingcentrecoeff_rat_mul) · [Lean 源码 · 分离有理列与中心，再用局部不变性](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=125#L116)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=125#L109)

### L130 Space.Splitting.radicalCentre_eq_comp

假设 $D$ 的阿代尔 $k$ 框架等于 $\iota_A k_B$，即合成框架的后半块。将 $M$ 放入合成中心的右下块后，中心矩阵公式只沿这一段 $k$ 及其对偶坐标贡献。两者与 $D$ 的框架和对偶坐标逐项相同，因此等于 $z_D(M)$。 [Lean 源码 · 把较小中心嵌入右下矩阵块](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=131#L129)

### L133 Space.Splitting.isContPeriodic_centreCoeff

固定 $X$，$M\mapsto C_T^D(f)(z_{A\circ B}(M)X)$ 连续。若把 $M$ 加一有理矩阵，左因子是有理中心元，且固定 $D$ 的各向同性框架。指标变换公式的矩阵为 $I$，所以系数保持，有理周期性成立。 [Lean 源码 · 对有理中心元取恒等的框架作用](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=134#L133)

### L139 Space.Splitting.centreCoeff_centreCoeff

若 $R_{22}$ 是合成指标 $R$ 的右下块，先取 $D$ 的 $R_{22}$ 系数，再取合成分裂的 $R$ 系数，得到关于矩阵 $M,N$ 的双重概率平均。L130 把内层中心 $N$ 放进 $M$ 的右下块。两个字符合并为 $\psi(\operatorname{tr}(R(M+\operatorname{diag}(0,N))))$，群作用也合并成同一参数。对每个 $N$，在 $M$ 上作这一商平移，内层平均等于原 $R$ 系数。对 $N$ 的剩余平均保持常数，得到 $C_R^{A\circ B}(C_{R_{22}}^D(f))=C_R^{A\circ B}(f)$。 [Lean 源码 · 在紧商的双重平均中合并两个中心参数](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=147#L136)

### L152 Space.Splitting.centreCoeff_eq_zero_of_shearElt

设 $T$ 可逆，并假设在所有剪切 $s_x X$ 上，所有 $R_\sigma$ 的带首行系数均零。对有理周期函数 $M\mapsto C_T^D(f)(z_{A\circ B}(M)X)$ 作 Fourier 展开。若其指标 $R$ 的系数非零，则在右下块平移 $N$ 会给出字符 $\psi(\operatorname{tr}((R_{22}-T)N))$，同时保持系数值本身。因此字符对所有 $N$ 平凡，得 $R_{22}=T$。L139 此时把它识别为 $C_R^{A\circ B}(f)(X)$。

令 $x=-(T^{-1}R_{21})^*$，取 $c=\left(\begin{smallmatrix}1&0\\-x^*&I\end{smallmatrix}\right)$。定义新首行 $\sigma=(R_{11}+R_{12}x^*,\,R_{12}+xT)$。逐块相乘给 $c^*R_\sigma c=R$，其中左下块用 $-Tx^*=R_{21}$。由于 $x$ 有理，$s_x$ 是有理酉元，且 L103 给其框架作用 $c$。指标变换公式给 $C_R(f)(X)=C_{R_\sigma}(f)(s_x X)=0$。所以所有 Fourier 系数都为零。连续周期函数由其系数确定，取 $M=0$ 得 $C_T^D(f)(X)=0$。 [数学证明 · Fourier 系数全零推出周期函数全零](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l85-isdualfamilyeq_zero_of_coeff) · [Lean 源码 · 锁定右下块，再以有理剪切消去左下块](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=162#L149)

### L181 closureIntegers

记 $e$ 为 $S\cup\bar S$ 的支撑幂等元。取使 $(ex)_f$ 为整数有限阿代尔的全阿代尔 $x$。逐位看，这是要求 $S\cup\bar S$ 上整数性。因此零、一及加、减、乘都符合条件，形成子环。 [Lean 源码 · 定义共轭闭包上整的阿代尔子环](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=182#L180)

### L186 closurePart

对酉元保留 $S\cup\bar S$ 的有限分量，在所有其他位置取恒等元。所保留位置集共轭稳定，局部截取保持酉性和乘法，所以得到阿代尔酉群的自同态。 [Lean 源码 · 将无穷部分取恒等并截取有限酉矩阵](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=186#L184)

### L192 idemAdele_cj_mul_self

支撑幂等元在每处的取值是 $0$ 或 $1$，逐位平方保持，故 $e^2=e$。 [Lean 源码 · 逐位使用支撑幂等式](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=193#L192)

### L195 star_idemAdele_cj

共轭将支撑幂等元送到共轭位集的幂等元。$S\cup\bar S$ 在共轭下保持，所以 $\bar e=e$。 [Lean 源码 · 检查共轭闭包的稳定性](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=196#L195)

### L199 共轭闭包整数环的共轭稳定性

若 $(ex)_f$ 整，有限整数阿代尔对共轭封闭，故 $(\overline{ex})_f$ 也整。用 $\bar e=e$ 得 $e\bar x$ 的有限部分整，给出所需实例。 [Lean 源码 · 将有限整阿代尔的共轭稳定传到局部整子环](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=199#L198)

### L201 mat_closurePart

由 L186，在支撑上取 $g$ 的矩阵，在补集取单位。合并两部分，矩阵为 $e\,g+(1-e)I$。 [Lean 源码 · 展开截取后群元的矩阵](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=203#L201)

### L209 invDifferentIdele

记 $\kappa=\operatorname{scaleIdele}$，取 $\delta=j\kappa\bar\kappa$。$j\ne0$ 且 $\kappa$ 为阿代尔单位，所以 $\delta$ 是 idèle。在有限处，它等于有限 Heisenberg 字符归一化中的 $j\alpha\bar\alpha$。 [Lean 源码 · 组装由 Weil 尺度决定的 idèle](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=210#L207)

### L214 siegelBracket

对有理矩阵 $T$ 与阿代尔矩阵 $\gamma$，用 $\delta^{-1}\gamma^*T\gamma$ 判断变换后的指标是否整，其中 $T$ 按有理嵌入读入阿代尔。 [Lean 源码 · 定义经过 $\delta$ 归一化的共轭合同](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=214#L212)

### L216 star_invDifferentIdele_inv

$\kappa\bar\kappa$ 自共轭，$j$ 取共轭变为 $-j$，故 $\bar\delta=-\delta$。对可逆标量取逆，得 $\overline{\delta^{-1}}=-\delta^{-1}$。 [Lean 源码 · 取共轭并反转可逆标量](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=217#L216)

### L222 closurePart_radicalElt

在幺幂矩阵公式中，把 $c,z$ 同时乘 $e$。每个线性项因此乘 $e$，二次项用 $\bar e=e$、$e^2=e$ 也只乘一次 $e$。所得矩阵是保留支撑上的幺幂分量，并在补集取单位。 [Lean 源码 · 在幺幂矩阵中提出共同支撑幂等元](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=223#L222)

### L227 closurePart_radicalCentre

中心矩阵只含 $M-M^*$，截取后以 $eM$ 代替 $M$ 即可，因为 $(eM)^*=eM^*$。所以截取中心酉元等价于先截取中心参数。 [Lean 源码 · 将支撑截取移到中心矩阵](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=228#L227)

### L233 centreCoeff_mul_radicalCentre

设 $X$ 与 $g$ 在支撑 $S\cup\bar S$ 上相同，$g$ 对 $D$ 框架的作用矩阵为 $c$。以中心共轭公式在支撑上计算，得

$$
X\,\operatorname{closurePart}(z_D(M))=z_D(ecMc^*)X .
$$

左边在支撑外的右因子恒等，右边支撑外的左因子恒等，所以等式在全阿代尔群成立。应用中心系数的左平移公式，并把 $\operatorname{tr}(T ecMc^*)$ 循环成 $\operatorname{tr}(eM c^*Tc)$。利用 $\psi_0(t)=\psi_f(\delta_f t)$，写成 $\psi_0((e\operatorname{tr}(M\delta^{-1}c^*Tc))_f)$ 即得右平移的角色。 [数学证明 · 左中心平移的角色](/proof/notes?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FAdaptedHom.lean#l103-spacesplittingcentrecoeff_radicalcentre_mul) · [Lean 源码 · 比较支撑上的框架作用并改用有限字符](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=240#L232)

### L248 freitag

设 $T$ 可逆，$D$ 的框架是 $\iota_Ak_B$，$A,B$ 适配。令 $e=e_{S\cup\bar S}$，$\mathcal O_S$ 为 L181 的整子环。假设 $f$ 在有理酉群下左不变且连续，并在 $S$ 上的整酉群下右不变。另有非空的 $U$，其支撑与 $e$ 不交，而且在框架的支撑外分量固定的点上，对每个合适的额外直线分裂都有 L82 的不变性。基础条件是，若某点在 $D$ 框架上的作用在支撑内为 $\gamma$、支撑外为恒等，且 $C=\delta^{-1}\gamma^*T\gamma$ 在 $\mathcal O_S$ 上原始，则该点的 $T$ 系数为零。要证任意支撑于 $S\cup\bar S$ 的点的 $T$ 系数都为零。 [Lean 源码 · 基础消失条件与目标范围](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=255#L242)

**提出归纳命题。** 以 $O(X,g)$ 表示 $X$ 与 $g$ 在 $e$ 上相同，且 $X$ 固定 $D$ 框架在 $1-e$ 下的部分。对 $A\circ B$ 用块 Iwasawa 分解，选整紧右因子 $\kappa$，使 $g\kappa$ 的框架作用上三角，右下块为 $\gamma$。若 $C=\delta^{-1}\gamma^*T\gamma$ 整，定义 $D(C)$ 为整数格中满足 $e\,\det(C)^{-1}v$ 整的 $v$ 所成子格的指数。对整 $C$，该子格在支撑上为 $\det(C)\widehat{\mathcal O}_E$，在补集是全整格。对指数上界 $n$ 作强归纳，证明在 $O(X,g)$ 下所有带首行的系数消失，其中只在 $C$ 整时要求 $D(C)<n$。有了这个结论，对支撑于 $e$ 的原点作 L152 的所有剪切即可得到所求消失，每个剪切固定 $D$ 框架且可用某个指数上界。 [分母指数的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l94-denomindex) · [Lean 源码 · 定义点的关系并提出强归纳命题](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=268#L256)

**把非零系数移到 Levi，推出 $C$ 整。** 假设一个带首行系数非零。因 $g\kappa$ 固定 $A$ 的直线，可分成幺幂元乘 Levi 元 $u$。这个 $u$ 在 $D$ 框架上为 $\gamma$，在 $A\circ B$ 与 $A^{\rm symm}\circ B$ 的框架上分别为 $\operatorname{diag}(t,\gamma)$ 与 $\operatorname{diag}(t^{-*},\gamma)$。用 L109 的消去首行和幺幂移动结论，并用有限整群的右不变性吸收截取后的 $\kappa$，将原非零值化成 $O(X',u)$ 下的 $R_0=\operatorname{diag}(0,T)$ 系数。对任意整的中心矩阵单位参数 $M$，截取后的右中心平移仍在整群中，因为适配框架与其对偶坐标整。L233 表明非零系数强迫 $\psi_0((e\operatorname{tr}(M\delta^{-1}\operatorname{diag}(t,\gamma)^*R_0\operatorname{diag}(t,\gamma)))_f)=1$。令 $M$ 只有右下块的一项非零，并让该项遍历整数有限阿代尔。由整格的字符自对偶性，$C$ 的对应矩阵项在 $S\cup\bar S$ 上整。逐项得到 $C$ 整。 [Lean 源码 · 分出 Levi、移动到零首行并检测每个矩阵项的整性](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=294#L269)

**用强归纳限制非零系数的下三角项。** 考察任意适配的额外直线分裂。若某参考点的框架作用是 $\left(\begin{smallmatrix}\tau&0\\ z&\gamma\end{smallmatrix}\right)$，且在同支撑比较点处的带首行系数非零，则 $\gamma^{-1}z$ 必须整。设该参考点的 Iwasawa 上三角作用矩阵为 $b$，右下块为 $\gamma'$。两种作用相除的矩阵来自整紧因子的逆在适配框架上的坐标，故在 $\mathcal O_S$ 上整。其右下块为 $r=(\gamma')^{-1}\gamma$，左下块为 $(\gamma')^{-1}z=r\gamma^{-1}z$。若 $\gamma^{-1}z$ 不整，则 $r$ 的逆不可能整。现在 $C=r^*C'r$，$C'=\delta^{-1}(\gamma')^*T\gamma'$。在 $C'$ 整时，$\det C=\overline{\det r}\det r\,\det C'$，且 $\det r$ 在支撑上至少一处不是单位。于是 $C$ 的分母指数严格大于 $C'$ 的分母指数，对 $C'$ 可用归纳假设。$C'$ 不整时，归纳的指数条件自动满足。两种情形都迫使系数为零，与非零假设矛盾。 [Lean 源码 · 由整紧框架比较两个右下块并证明指数严格下降](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=310#L295)

**证明 $C^{-1}$ 整。** 取 $C^{-1}$ 的任一行 $d$，令 $h_d$ 为截取到 $e$ 的剪切 $s_d$。比较 $f(\,\cdot\,h_d)-f$。在对向直线分裂 $A^{\rm symm}$ 中，$h_d$ 是合成中心的右上块。为对这个差应用 L152，先考察对向剪切 $s_x^{\rm symm}$ 后的带首行系数。在这些点，参考 Levi 元的框架作用变为下三角形，左下块 $z=-x^*t^{-*}$，右下块仍为 $\gamma$。若原系数非零，上一段给 $\gamma^{-1}z$ 整。对右中心参数 $h_d$，L233 的有限字符正读取 $d C(\gamma^{-1}z)$。由于 $dC$ 是一个标准基行，此数在支撑上整，字符为 $1$。所以平移前后系数相等。若原系数为零，平移公式的角色非零，也给平移后的系数为零。L152 遂使差函数的 $D$ 侧 $T$ 系数在所有 $O(Y,u)$ 的点上消失。

L139 将 $D$ 侧的消失传回原合成分裂的 $R_0$ 系数。具体而言，在对合成中心取平均时，可把中心参数限制到有理矩阵加上支撑于 $U$ 的矩阵的稠密集。有理部分由 L133 的周期性消去，$U$ 与 $e$ 不交，余中心元固定 $D$ 框架且保持 $O(Y,u)$。故差函数的 $R_0$ 系数为零。也就是说，右乘 $h_d$ 后原 $R_0$ 系数仍非零。参考点 $u s_d$ 在原合成框架上的左下块是 $-\gamma d^*$。将上一段的非零支撑条件用于此点，得 $-d^*$ 整，因此 $d$ 整。遍历 $C^{-1}$ 的各行，得到 $C^{-1}$ 整。 [Lean 源码 · 用对向剪切与中心字符比较差函数，再推出逆矩阵每行整](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=326#L311)

**应用基础消失条件。** $C$ 和 $C^{-1}$ 都整，故 $C$ 在 $\mathcal O_S$ 上原始。对任意 $O(Y,u)$ 的点，$Y$ 在 $D$ 框架上的作用在支撑内为 $\gamma$、在补集为恒等，因而基础条件令其 $D$ 侧 $T$ 系数为零。再次用刚才的稠密集与双重中心平均，得到 $X'$ 处的 $R_0$ 系数为零，与选定的非零系数矛盾。强归纳完成，最后由 L152 回到原 $T$ 系数。 [Lean 源码 · 用原始指标的基础条件消去较小系数，并回收归纳结论](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=284#L262) · [Lean 源码 · 以整逆提供原始性见证](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=318#L311)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FSingularForms%2FSingularForms.lean&view=source&end=326#L248)
