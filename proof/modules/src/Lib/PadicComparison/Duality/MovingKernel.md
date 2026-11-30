# 逐坐标移动带支集的对角核

### L16 projLinePow.component

在每个测试对象处取截面 $q$ 的第 $i$ 个分量。把 $q$ 的自然性等式逐点取第 $i$ 个分量，就得到该分量的自然性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=17#L16)

### L23 IdealFamily.topPoints

在 $X(c)$ 中取使关联理想为单位理想的点。对任一测试箭头，将其看作元素范畴中相应的箭头并应用 `topLocus` 的自然性，故该条件定义子函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=24#L23)

### L28 IdealFamily.atSection

将单点函子沿截面 $q$ 映到 $g$ 上的 $X$。按拉回理想族的定义，源的单位理想处正映入目标的单位理想处。因此自由阿贝尔群上的截面映射下降到商 $\mathbb Z[\mathrm{pt}]/\mathbb Z[O]\to g^*(\mathbb Z[X]/\mathbb Z[\mathrm{sp}])$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=29#L28)

### L33 IdealFamily.zerosEquiv

沿 $q$ 提升到元素范畴，用局部常值系数及 $\Theta$ 的 Zariski 下降，得到从相对常值系数到零点函数的上同调等价。沿这一自然变换拉回给出总上同调的双射，而拉回保持加法，故是加法同构。 [常值到零点函数的上同调等价](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l476-idealfamilyiscohomequiv_consttozeros) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=34#L33)

### L38 IdealFamily.extendToZeros

把截面的相对自由阿贝尔群映射与目标的模 $\ell$ 商映射复合。因为目标的商映射消去 $\ell$ 倍，复合唯一通过源的模 $\ell$ 商。沿该映射拉回总上同调，再应用零点比较同构的逆，得到零点处的类。 [截面诱导的相对映射](/proof/notes?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean#l28-idealfamilyatsection) · [乘 ℓ 给出的短正合列](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l457-shortexact_nsmul_abcoker) · [零点处的总上同调同构](/proof/notes?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean#l33-idealfamilyzerosequiv) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=40#L38)

### L46 IdealFamily.exists_move_kernel

设各测试环的每个极大理想都是某测试态射的核，且对任何测试对象，截面构造 $t$ 在该处的值只依赖各输入截面在该处的值。给定两族 $q,q'$ 及相对 $t(q)$ 的类 $\delta$，要构造相对 $t(q')$ 的类 $\delta'$。对每种限制和系数比较，若 $\delta$ 的比较像为 $t(q)^*w$，则 $\delta'$ 的比较像应是将 $w$ 依次与各坐标的和类 $\eta_{q_j}+\eta_{q'_j}$ 复合后沿 $t(q')$ 拉回。对坐标数 $d$ 归纳。$d=0$ 时两族都是唯一的空族，折叠积为空，取 $\delta'=\delta$。在递推步，将两族写成 $(x,q)$ 和 $(x',q')$。固定首坐标 $x$，逐点性仍成立，对尾部应用归纳假设得到在 $t(x,q')$ 处的类 $\delta_1$。此时右端的 $w$ 已依次与尾部各因子复合。

由带支集的对角类引理取相容理想族 $J$ 与相对类 $\xi$。在 $J=0$ 处有 $x=x'$，而遗忘支集后的 $\xi$ 是沿 $x,x'$ 拉回的两个 $\eta$ 之和。用 $L,L'$ 表示 $I$ 在 $t(x,q')$、$t(x',q')$ 的两个拉回，以 $O,O',O_J$ 记三个单位理想处。逐点性使两截面在 $J=0$ 处相等，从而 $L=L'$。现证 $D=O'\cap(O\cup O_J)$ 局部覆盖 $O'$。给定 $O'(c)$ 的点和极大理想 $\mathfrak m$，若 $L_c,J_c$ 都包含在 $\mathfrak m$，沿核为 $\mathfrak m$ 的测试箭头两者均变成零，故两截面相等，$L'$ 也变成零。但单位理想 $L'$ 的像生成单位理想，故目标环必须是零环，和核为真理想矛盾。因此 $L_c,J_c$ 中至少一个含有 $\mathfrak m$ 外的元素。使该元素可逆的每条箭头都把相应理想送成单位理想，因此使点进入 $D$。 [带支集的对角类](/proof/notes?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean#l277-exists_etaclass_supported_diagonal) · [反转极大理想外的元素后得到单位理想](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l347-idealfamilyexists_notmem_eq_top)

将 $\delta_1$ 限制到相对 $O\cap O'$ 的类，用系数 $K$ 与 $\xi$ 作乘积，再沿对角拉回到相对 $D$。对角映射在相对商上有定义，因为 $D$ 中的点沿对角进入 $(O\cap O')\times\mathrm{pt}$ 或 $\mathrm{pt}\times O_J$。由 $K$ 的 Zariski 下降，相对 $O'$ 的总上同调到相对 $D$ 的总上同调的限制双射，取刚构造的类的唯一逆像为 $\delta'$。 [相对自由阿贝尔群的上同调等价](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean#l127-relfreeabiscohomequiv_of_le)

固定任意 $\phi,\Theta,T,w$。局部覆盖沿 $\phi$ 保持，$\Theta$ 的下降使限制映射单射，故可在相对 $D$ 的总上同调验证等式。由乘积的自然性及 $\delta'$ 的选取，代入 $\delta_1$ 的归纳等式。两个截面在 $J=0$ 处相等，其相对自由阿贝尔群映射在那里逐生成元相等，故与 $\xi$ 的乘积允许把旧截面换成新截面。遗忘 $\xi$ 的支集后，陈类乘积公式把这一项写成由两个首坐标的截面映射之和诱导的 $\eta$ 算子。对角拉回的两种写法在自由阿贝尔群的生成元上给同一纯张量，因而相同。把首项与尾部合成即得折叠积的递推式，证毕。 [零点处相等的映射给出相同乘积](/proof/notes?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean#l129-theorymulclass_congr_of_eq_on_zeros) · [陈类乘积与 η 算子的公式](/proof/notes?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean#l314-torsioncoeffmulclass_eq_comp_etaat) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=80#L46)
