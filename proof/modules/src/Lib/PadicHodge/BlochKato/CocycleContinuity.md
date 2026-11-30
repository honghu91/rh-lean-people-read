# de Rham 标架与晶体上闭链的连续性

### L19 IsPotCrys.exists_hodge_basis

设 $T$ 潜在晶且有有限的 $\mathbb Z_p$ 基 $e$，$\Gamma$ 到绝对伽罗瓦群的映射有开像。由潜在晶性，单位元附近固定的周期向量张成 de Rham 坐标空间。对每个这样的向量，取绝对伽罗瓦群单位元的开子群，使其原像固定该向量。此子群闭，是其固定域的固定子群。坐标作用对代数闭包系数的半线性性由矩阵求和逐项验证。固定向量的张成引理说明，该向量在全体 $\Gamma$ 固定向量的张成中。因此可从固定向量中选择一个可逆标架 $U$。 [潜在晶性给出单位元附近固定向量的张成](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l148-ispotcrystop_le_span_fixed) · [从开子群不动向量到全群不动向量的张成](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean#l22-mem_span_fixed) · [从张成集中选取可逆列标架](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FNonUnitalUnits.lean#l42-exists_gl_col_mem_of_span)

对全群取 Hodge 标架，得 $D=U Y=W\operatorname{diag}(t^{k_i})$，$W$ 在 $B^+_{\mathrm{dR}}$ 上可逆，且 $\rho(g)\,g(D)=D$ 对所有 $g$ 成立，其中 $\rho(g)$ 表示基 $e$ 下的矩阵。$D$ 可逆，取 $N$ 为乘 $D$ 的逆。将矩阵等式作用到 $g(b)$，说明 $N$ 将坐标半线性作用化为逐坐标的 $g$ 作用。因为 $W$ 双射保持正周期环坐标格，$Db$ 在此格中当且仅当各 $t^{k_i}b_i$ 在正周期环中，即 $b_i\in\operatorname{Fil}^{-k_i}$。最后经 $\theta_{\mathrm{dR}}$ 约化 $W$ 得到 Hodge–Tate 标架。其逆矩阵各行给出半线性形式的基，权的多重集恰为 $k_i$。 [存在 Hodge 标架](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l327-exists_hodge_frame) · [将 Hodge 标架约化为 Hodge–Tate 标架](/proof/notes?file=src%2FLib%2FPadicHodge%2FWachKisin%2FHodgeFrame.lean#l318-ishodgetateframe_of_hodgematrix) · [逆标架的行给出跳跃权](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l136-hasjumps_of_rows) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean&view=source&end=38#L19)

### L45 extensionRep

定义 $g(x,e)=(\rho(g)x+a(e)(g),e)$，其中 $a(e)(g)$ 是先取闭链再在 $g$ 处求值。该映射关于 $(x,e)$ 线性。闭链乘积式在 $1,1$ 处给 $a(e)(1)=0$，故单位元作用是恒等。在 $g,h$ 处，乘积式给 $a(e)(gh)=a(e)(g)+\rho(g)a(e)(h)$，所以两次作用的复合等于 $gh$ 的作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean&view=source&end=48#L45)

### L52 isAdmissible_extensionRep

设原表示在所给滤子下可容许。只需检验生成元 $1\otimes(l,x)$ 落在扩张的不变周期张成中。写 $i$ 为第一分量的等变包含在周期系数上的延伸。由晶体闭链条件取周期向量 $y$，使 $1\otimes a(x)(g)=g y-y$。由原表示的可容许性及 $i$ 的等变性，$i(1\otimes l+y)$ 落在所需张成中。差 $1\otimes(l,x)-i(1\otimes l+y)=1\otimes(0,x)-i(y)$ 被所有 $g$ 固定，因为扩张的交叉项与 $g y-y$ 抵消。将两项相加即得结论。 [按张量生成元检验可容许性](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l67-isadmissible_of_one_tmul_mem_span) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean&view=source&end=58#L52)

### L62 jump_extension_le

设 $T$ 在 $R$ 上有限。沿第一分量包含限制权 $u$ 的半线性形式。若限制为零，对任何向量 $v$，$gv-v$ 落在第一分量，故 $f(gv)=f(v)$。Hodge–Tate 条件遂给在单位元附近 $\chi(g)^{-u}g f(v)=f(v)$。$\Gamma$ 的像开，该条件传到绝对伽罗瓦群单位元附近。由 $u\ne0$ 及 Tate 的扭转消失引理，$f(v)=0$。限制单射，取维数便得到权 $u$ 的跳跃重数上界。 [开像给出的单位元邻域比较](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l128-nhds_one_le_map_nearone) · [非零圆分权的 Tate 扭转消失](/proof/notes?file=src%2FLib%2FPadicHodge%2FTateSen%2FNearOne.lean#l57-tate_eq_zero_of_chi_twist) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean&view=source&end=66#L62)

### L70 crysCocycles.eventually_eq_pow_smul

设 $T$ 在 $\mathbb Z_p$ 上有限自由且潜在晶。取其基 $e$，将 $c$ 作为从平凡格 $\mathbb Z_p$ 出发的闭链族。由扩张的可容许性，所得扩张潜在晶。在 $e$ 与最后一个单位向量组成的基下，Hodge–Tate 标架使扩张的表示矩阵在单位元附近等于 [晶体闭链扩张保持可容许性](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean#l52-isadmissible_extensionrep) · [潜在晶性给出 Hodge–Tate 标架](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FHodgeTateFrame.lean#l163-ispotcrysexists_ishodgetateframe)
$$
P\,\operatorname{diag}(\chi(g)^{-k_i})\,g(P^{-1}).
$$
其最后一列在 $T$ 各行的值正是 $c(g)$ 的坐标。右侧作为绝对伽罗瓦群元素的函数逐项连续，其中相应各项在 $1$ 处为零，因为整个矩阵为 $PP^{-1}=1$。故在单位元的某个共同邻域，每个相应坐标的范数都不超过 $p^{-m}$。拉回 $\Gamma$ 并限制到标架等式成立的邻域。用 `norm_le_pow_iff_mem_span_pow`，每个整坐标可被 $p^m$ 整除。取各商作 $y$ 的坐标得 $c(g)=p^m y$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FBlochKato%2FCocycleContinuity.lean&view=source&end=82#L70)
