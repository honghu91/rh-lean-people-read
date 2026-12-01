# 抽象 Hecke 算子的有限陪集和

设 $\pi$ 是群 $G$ 在 $A$ 模 $W$ 上的表示，$K\le G$。对 $G/K$ 中每个陪集 $q$ 选代表 $r_q$。用 $T_f$ 表示由函数 $f:G\to A$ 的陪集和定义的算子。对 $K$ 固定向量 $v$ 和右 $K$ 不变的 $f$，每项的值 $f(r_q)\pi(r_q)v$ 只依赖陪集。 [层空间和 Hecke 作用的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l94-levelspace "从这组定义或引理的第一条中文小节开始")

### L16 HasFiniteCosets

要求 $f(r_q)\ne0$ 的 $q$ 只有有限多个。若 $f$ 右 $K$ 不变，这等价于 $f$ 的支集落在有限个陪集 $gK$ 的并内。 [Lean 源码 · 对选定代表上的函数取有限支集条件](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=16#L14)

### L19 IsBiInvariant

在 L16 的有限性之外，要求 $f(gk)=f(g)$ 且 $f(kg)=f(g)$ 对 $g\in G$、$k\in K$ 成立。 [Lean 源码 · 合并有限性和左右不变性](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=19#L18)

### L25 heckeFun_sum

将 $T_f$ 的定义作用到 $v$。若 $f(r_q)=0$，相应线性算子项为零，因此可将求和限制到 $S_f=\{q:f(r_q)\ne0\}$。在 L16 的假设下，它成为普通有限和

$$
T_fv=\sum_{q\in S_f}f(r_q)\pi(r_q)v .
$$

[Lean 源码 · 用支集约束将总和改为有限和](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=26#L25)

### L31 map_heckeFun

设线性映射 $L$ 在给定向量的轨道上满足 $L(\pi(g)v)=\pi'(g)L(v)$。将 $L$ 移入 L25 的有限和并用这条轨道等式，所得就是 $\pi'$ 中的 $T_f L(v)$。 [Lean 源码 · 对每个有限和项应用轨道等变性](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=32#L31)

### L34 levelSpace_anti

若 $K\subseteq K'$，每个被 $K'$ 固定的向量也被 $K$ 固定。因此较大子群的固定空间包含于较小子群的固定空间。 [Lean 源码 · 将固定性限制到子群](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source#L34)

### L40 isBiInvariant_doubleCoset

若 $K$ 紧开，$KgK$ 是由两次连续乘法得到的紧集。商 $G/K$ 离散，所以这个紧集在商中只有有限多个像。左右乘 $K$ 都保持 $KgK$，故其指标函数满足 L19。 [Lean 源码 · 紧双陪集在离散商中有有限像](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=45#L38)

### L54 heckeFun_eq_sum

设 $f$ 右 $K$ 不变，$v$ 被 $K$ 固定。给定有限指标集 $S$ 和元素 $a_i$，假设 $a_iK$ 对 $i\in S$ 两两不同，且覆盖 $f$ 的支集。$f$ 因此满足 L16。对每个覆盖的陪集可将 $r_q$ 换成 $a_i$，因为右乘 $K$ 同时保持系数 $f$ 和作用结果 $\pi(a_i)v$。剩余陪集的项为零，所以 $T_fv=\sum_{i\in S}f(a_i)\pi(a_i)v$。 [Lean 源码 · 对支集应用有限陪集覆盖并替换代表](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=58#L49)

### L63 heckeFun_eq_sum_pullback

仍设 $f$ 右 $K$ 不变，$v$ 被 $K$ 固定。若 $\theta:G'\to G$ 满足 $\theta(a)^{-1}\theta(b)\in K$ 当且仅当 $a^{-1}b\in J$，则它诱导单射 $G'/J\to G/K$。若 $f$ 的非零陪集都在该像内，且 $f(\theta(r_q))$ 在有限集 $S\subseteq G'/J$ 外为零，则 $\theta(r_q)$ 对 $q\in S$ 满足有限陪集求和的覆盖与互异条件，得到 $T_fv=\sum_{q\in S}f(\theta(r_q))\pi(\theta(r_q))v$。 [用任意有限陪集代表求和](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l54-heckefun_eq_sum) · [Lean 源码 · 用陪集相等判据引回有限和](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=67#L60)

### L72 heckeFun_comp

若群同态 $a:G'\to G$ 满射且 $a^{-1}(K)=J$，它诱导 $G'/J\to G/K$ 的双射。设 $F=f\circ a$ 有限支撑在这些陪集上，且在 $v$ 上有 $\rho(g)v=\pi(a(g))v$。其中 $J$ 的元素送入 $K$，故 $v$ 在 $\rho$ 中也被 $J$ 固定。用 L63 比较两个和，每个系数与每个轨道向量都相等，从而两侧 Hecke 作用相同。 [Lean 源码 · 通过群满射对应陪集与作用项](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=74#L69)

### L78 apply_heckeFun

左乘 $x$ 在 $G/K$ 上给出双射 $gK\mapsto xgK$，把 $f$ 的有限支持送成 $f_x(g)=f(x^{-1}g)$ 的有限支持。以 $xr_q$ 为新代表时 $f_x(xr_q)=f(r_q)$，且 $\pi(xr_q)v=\pi(x)\pi(r_q)v$。因而 $T_{f_x}v=\pi(x)T_fv$。 [Lean 源码 · 用左平移参数化新的非零陪集](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=80#L78)

### L87 heckeFun_heckeFun

设 $f$ 右 $K$ 不变，$v$ 被 $K$ 固定。函数 $f$ 与 $f'$ 各在选定代表上只有有限多个非零值。先对 $T_{f'}$ 用有限和，再对每项应用左平移公式。设 $S_{f'}$ 为 $f'$ 对应的非零陪集，则 $T_{f'}T_fv$ 等于 [左平移与 Hecke 作用](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l78-apply_heckefun)

$$
\sum_{q\in S_{f'}} f'(r_q)\,T_{g\mapsto f(r_q^{-1}g)}v
=T_{f' * f}v,\qquad
(f' * f)(g)=\sum_{q\in S_{f'}} f'(r_q)f(r_q^{-1}g).
$$

最后一个换序只涉及有限多个平移项，而每个平移后的支集仍只有有限多个陪集。 [Lean 源码 · 先左平移再交换有限和以得到卷积](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=91#L82)

### L95 heckeFun_mem_levelSpace

若 $\chi'(k)f(kg)=f(g)$ 对 $k\in K'$ 成立，代入 $k^{-1}g$ 得 $f(k^{-1}g)=\chi'(k)f(g)$。L78 把 $\pi(k)T_fv$ 写成左平移后的 Hecke 作用。代入此等式即可提出标量，得到 $\pi(k)T_fv=\chi'(k)T_fv$，即输出属于字符 $\chi'$ 的层空间。 [Lean 源码 · 从核函数的左协变性得到输出的字符条件](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=96#L95)

### L100 IsBiInvariant.heckeFun_mem

双不变性给出有限性及右不变性，也给出 L95 中 $K'=K$、$\chi'=1$ 的左协变条件。因此 $T_f$ 把 $K$ 固定向量送入同一固定空间。 [Lean 源码 · 将一般层空间结论用于平凡字符](/?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean&view=source&end=101#L100)
