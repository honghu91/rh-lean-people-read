# 单步常数项的弦赋值约束

用 $\ell_w(z)=-\operatorname{ord}_w(z)$ 表示有限 idèle 的整数对数赋值，因而 $\ell_w(\varpi_w)=-1$，且 $\ell_w(\bar z)=\ell_{\bar w}(z)$。格的三角适应基在弦上的对角元记为 $\beta_i$。要控制这些对角元在相邻两次展开中的变化，先证明对向弦的约束，再从非零常数项提取局部整性。 [整数对数赋值](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeOfT.lean#l11-idelelogval) · [数学证明 · 适应基的弦 Gram 公式](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l54-gradingisadaptedatgram_string_entry)

单步证明中的整向量来自有限常数项的非零支撑。 [数学证明 · 从非零常数项提取整向量](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l46-zerotermfin_support)

## 对向弦的赋值约束

### L17 Grading.IsAdaptedAt.ideleLogVal_add_rev_nonpos

设 $E$ 稳定非分歧，$N=\pi\bar\pi$ 是沿 $P$ 分裂的平方自由层。若弦长 $s$ 为奇数，假设不存在有限 Bessel 元 $n$ 和 $w\in P$，使共轭后有 $(nx)^{-1}K_w(X)(nx)\subseteq K_w(V)$，其中小群通过分级嵌入。设 $\beta$ 为 $x$ 处适应基的弦对角元。该基与 $V.x_{\!f}x$ 相差一个整可逆换基，故 Gram 矩阵整。取第 $i$ 个弦向量与对向 $i^{\rm rev}$ 的 Gram 元素。若 $i\ne i^{\rm rev}$，原 Gram 元素为 $1$，因而 [平方自由分裂层的定义](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l58-issplitsquarefree)

$$
\ell_w(\beta_i)+\ell_{\bar w}(\beta_{i^{\rm rev}})\le0.
$$

当 $i=i^{\rm rev}$ 时，原 Gram 元素为 $-N$，所以同一和至多 $\operatorname{ord}_w(N)$。这个界只可能在奇长弦的正中、且 $w$ 位于分裂层 $N$ 上方时为正。此时它至多为 $1$。交换 $w,\bar w$ 后，可取 $w\in P$，其中 $P$ 是 $\pi$ 的选定位点集。反设和等于 $1$。 [Lean 源码 · 用整 Gram 元素只留下正中指标的例外](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=25#L14)

记正中指标为 $i_0$。构造对角矩阵 $d$，在次数零块上为 $1$，在弦上取

$$
\gamma_i=
\begin{cases}
\beta_i,&i\le i_0,\\
\overline{\beta_{i^{\rm rev}}}^{-1},&i>i_0.
\end{cases}
$$

在分裂对 $w,\bar w$ 上取一个酉移动 $y$，使 $(V.x_{\!f}yx)_w=d_w$，在这对位点之外分量为 $1$。这是把 $w$ 上所需的可逆矩阵延拓到分裂酉群，$\bar w$ 的分量由酉条件确定。取 $yx$ 的任一适应基，对角元为 $\beta'_i$。在 $w$，新赋值与 $\gamma_i$ 相同，在 $w,\bar w$ 外新旧赋值相同，因为这些位点的原矩阵分量没有变化。 [Lean 源码 · 构造 $d$ 以及只支撑在该分裂对上的酉移动](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=35#L26)

在 $\bar w$，比较矩阵 $(V.x_{\!f}yx)^{-1}d$ 等于 $d^*Jd$ 在 $\bar w$ 的分量，由 $w$ 上的等式和酉条件得到。它是整的，因为除正中外，每对对向弦分量乘积为 $1$，正中元素的整性来自赋值和不超过 $1$。适应基的单向比较给出 $\ell_{\bar w}(\gamma_i)\le\ell_{\bar w}(\beta'_i)$。对 $i<i_0$，另一方向由新格的对向 Gram 界和 $\ell_w(\beta'_{i^{\rm rev}})=\ell_w(\overline{\beta_i}^{-1})$ 得到。对 $i=i_0$，另一方向由新格的正中 Gram 界与旧赋值和等于 $1$ 得到。所以对于所有 $i\le i_0$，$x$ 和 $yx$ 的适应基在全部位点有相同赋值。 [数学证明 · 从局部分量和整性比较相应赋值](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l68-gradingisadaptedbasisidelelogval_le) · [Lean 源码 · 在 $\bar w$ 比较 Gram 矩阵和正中元素](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=41#L33)

由相同赋值的 Bessel 轨道定理，存在 $k\in K_f$ 和有限 Bessel 元 $r$ 使 $rx=(yx)k$。于是在 $w$，$(V.x_{\!f}rx)_w=d_w k_w$。次数零块上的局部最大紧元在有理坐标中为 $\operatorname{diag}(A,1)$，它与 $d_w$ 交换。故经 $rx$ 共轭后的 $w$ 分量为 $k_w^{-1}\operatorname{diag}(A,1)k_w$，仍整可逆。酉条件给出 $\bar w$ 的整性，其余位点的分量为 $1$。这正是题设所排除的一种局部共轭包含，矛盾。所以正中例外的赋值和也不为正。 [数学证明 · 相同弦赋值决定 Bessel 轨道](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l84-gradingisadaptedatexists_mem_besselfin) · [Lean 源码 · 在 $w$ 交换次数零块与弦的对角矩阵并得到矛盾](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=50#L42)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=50#L17)

## 非零常数项传递相邻格的赋值

### L57 Grading.HasNearLines.step

设旧弦长 $s$，新弦长 $s'=s-1$。旧、新尺度指数 $m,m'$ 满足 $m=m'$ 当 $s$ 为奇数，$m=m'+1$ 当 $s$ 为偶数。写 $A=a/\bar a$。分级常数 $c$ 的局部赋值等于 $a\bar a$ 的赋值。旧适应基 $B$ 的弦对角元 $\gamma_j$ 相对标准尺度的赋值误差在 $Q\cup\bar Q$ 上至多为 $k$，在其余位点为零。任取新格的适应基 $B'$，记其弦对角元为 $\gamma'_i$。要证新格在尺度指数 $m'$ 下满足同一条件，只把误差限改为 $k+1$。 [弦赋值接近标准尺度的条件](/proof/notes?file=src%2FNew%2FSeesaw%2FEqualLinesOrbit.lean#l42-gradinghasnearlines) · [Lean 源码 · 单步定理的尺度、模数和非零前提](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=64#L53)

**提取整矩阵。** 记 $F_x=V.x_{\!f}x_f$、$F_{x'}=V'.x_{\!f}x'_f$，并写 $T$ 为单步的弦频率矩阵。令 $g$ 为有限 Hom 空间上的酉作用，作用在矩阵上为 $L\mapsto x'_f L x_f^{-1}$。取 $M=bg$、$M'=\bar b^{-1}g$，则 $M(M')^*=1$。输入有限数据在 $b$ 乘标准格的平移下固定，因此经 $g$ 移动的数据在 $M$ 乘标准格的平移下固定。常数项非零，支持引理便给出标准 Hom 格中的整矩阵 $L$，使频率平移与 $M'L$ 相差一个在各负次数坐标消失的向量。这里 Hom 的次数是目标次数减源次数。该结论成立，因为常数项取的是正次数各向同性框架的零项，正次数框架经 Gram 对偶测试的正是负次数坐标。 [引用引理 · 非零有限零项的支持定理](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l46-zerotermfin_support) · [引用引理 · 正次数框架的 Gram 对偶投影](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FUnfoldingStep.lean#l160-gradingexists_splitting_constterm) · [Lean 源码 · 应用支持定理并提取负次数矩阵元](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=82#L70)

令 $W=F_{x'} L F_x^{-1}$。有限频率坐标是 $\alpha^{-1}(V'.x_{\!f})^{-1}T V.x_{\!f}$，故上述负次数等式在有理坐标中说明，$W$ 在所有目标次数严格小于源次数的位置上等于 $(\bar b/\alpha)T$。另一方面，$F_x^*JF_x=1$，所以

$$
B'^{-1}W J^{-1}(B^{-1})^*
=(B'^{-1}F_{x'})\,L\,(B^{-1}F_x)^*
$$

是整矩阵，因为两侧适应基的变换矩阵与 $L$ 都整。 [引用引理 · 频率在有限 Hom 坐标中的表达](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l37-spacefincoord_homatpoint) · [Lean 源码 · 换到适应基并使用整性](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=87#L83)

取该整矩阵的第 $i$ 个新弦行，以及旧弦的第 $j=s-1-i$ 列。上三角性使求和中目标次数至多为第 $i$ 个新弦的次数，源次数至少为第 $i$ 个旧弦的次数。两者相差 $1$，故可以把其中的 $W$ 换成 $(\bar b/\alpha)T$。$T$ 只在两侧弦编号相同的位置有非零项。上三角性给出使用的目标弦编号至少为 $i$、源弦编号至多为 $i$，因此只剩两编号等于 $i$ 的一项。在正中位置，$T$ 和 $J^{-1}$ 中的 $-N$ 与其逆抵消。令 $d_i$ 为条件「$s'$ 为奇数当且仅当 $i\le\operatorname{rev}_{s'}(i)$」的指示数。剩下的整元素为

$$
c^{d_i}\frac{\bar b}{\alpha\,\overline{\gamma_j}\gamma'_i}.
$$

[弦频率矩阵的非零元素](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l23-gradingstringmap) · [Lean 源码 · 用三角性只留一项并消去正中的 $N$ 因子](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=94#L88)

**从整性做赋值比较。** 对弦长 $u$ 写 $r_u(j)=1$ 若 $u$ 为奇数。若 $u$ 为偶数，$r_u(j)$ 在前半为 $a^{-1}$、后半为 $\bar a$。旧、新基准是 $A^m r_s(j)$ 和 $A^{m'}r_{s'}(i)$。上述整元素给出

$$
\ell_w(\gamma'_i)\ge
\ell_{\bar w}(b)-\ell_w(\alpha)-\ell_{\bar w}(\gamma_j)+d_i\ell_w(c).
$$

由模数假设，$\ell_{\bar w}(b)-\ell_w(\alpha)\ge-\ell_w(a)-\mathbf 1_{\bar w\in Q}$。旧格上界给出 $\ell_{\bar w}(\gamma_j)\le\ell_{\bar w}(A^m r_s(j))+k\mathbf 1_{w\in Q\cup\bar Q}$。将这两条代入。若 $s$ 为奇数，$d_i$ 在新偶长弦的后半取 $1$，所以 $-\ell_w(a)+d_i\ell_w(a\bar a)$ 恰产生新弦的前后半尺度。若 $s$ 为偶数，$d_i$ 在新奇长弦的前半取 $1$，旧对向指标 $j$ 位于相反半弦。此时 $-\ell_w(a)-\ell_{\bar w}(r_s(j))+d_i\ell_w(a\bar a)$ 在两半都等于 $-\ell_w(A)$，恰将 $m$ 降到 $m-1=m'$。因此得到

$$
\ell_w(\gamma'_i)\ge\ell_w(A^{m'}r_{s'}(i))-(k+1)\mathbf 1_{w\in Q\cup\bar Q}.
$$

最后用新格的对向约束 $\ell_w(\gamma'_i)+\ell_{\bar w}(\gamma'_{i^{\rm rev}})\le0$，将这个下界应用于共轭位点的对向弦。两个对向的标准赋值相加为零，误差指示数对共轭对称，于是得到所需的上界。上下合并，误差只在 $Q\cup\bar Q$ 内增至至多 $k+1$。 [Lean 源码 · 展开尺度、绝对值条件和对向赋值以取得双侧界](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=69#L63)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FLinesStep.lean&view=source&end=94#L57)
