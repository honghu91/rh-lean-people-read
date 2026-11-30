# 逐坐标移动带支集的对角核

### L16 projLinePow.component

在每个测试对象处取截面 $q$ 的第 $i$ 个分量。把 $q$ 的自然性等式逐点取第 $i$ 个分量，就得到该分量的自然性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=17#L16)

### L23 IdealFamily.topPoints

在 $X(c)$ 中取使关联理想为单位理想的点。对任一测试箭头，将其看作元素范畴中相应的箭头并应用 `topLocus` 的自然性，故该条件定义子函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=24#L23)

### L28 IdealFamily.atSection

将单点函子沿截面 $q$ 映到 $g$ 上的 $X$。按拉回理想族的定义，源的单位理想处正映入目标的单位理想处。因此自由阿贝尔群上的截面映射下降到商 $\mathbb Z[\mathrm{pt}]/\mathbb Z[O]\to g^*(\mathbb Z[X]/\mathbb Z[\mathrm{sp}])$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=29#L28)

### L33 IdealFamily.zerosEquiv

对沿 $q$ 提升的元素函子应用 `isCohomEquiv_constToZeros`，用局部常值系数及 $\Theta$ 的 Zariski 下降。所得上同调等价给总上同调的双射，再与其加法同态结构合成加法同构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=34#L33)

### L38 IdealFamily.extendToZeros

把 L28 的相对自由群映射与目标的模 $\ell$ 商映射复合。因为目标的商映射消去 $\ell$ 倍（`shortExact_nsmul_abCoker`），复合唯一通过源的模 $\ell$ 商。对该映射作上同调拉回，再复合 L33 的逆同构，即得到零点处的类。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=40#L38)

### L46 IdealFamily.exists_move_kernel

对坐标数 $d$ 归纳。$d=0$ 时两族都是唯一的空族，折叠积为空，取 $\delta'=\delta$。在递推步，写两族为 $(x,q)$ 与 $(x',q')$。固定首坐标为 $x$，对尾部应用归纳假设，得到在 $t(x,q')$ 处的类 $\delta_1$。此时右侧的 $w$ 已依次与尾部各因子复合。逐点性假设在固定首坐标后仍成立。

用 `exists_etaClass_supported_diagonal` 取兼容理想族 $J$ 及相对类 $\xi$，其中 $J=0$ 处 $x=x'$，而遗忘支集的 $\xi$ 是 $x,x'$ 拉回的两个 $\eta$ 之和。以 $L,L'$ 表示 $I$ 在 $t(x,q')$ 与 $t(x',q')$ 的拉回，$O,O',O_J$ 表示各自的单位理想处。逐点性给出 $J=0$ 处两截面相等，进而 $L=L'$。现证明 $D=O'\cap(O\cup O_J)$ 在 $O'$ 中 Zariski 局部覆盖。给定 $O'(c)$ 的点和极大理想 $\mathfrak m$，若 $L_c,J_c$ 都包含于 $\mathfrak m$，则沿核为 $\mathfrak m$ 的测试箭头二者都变为零。于是两截面在那里相等，$L'$ 也为零。但 $L'$ 原为单位理想，故其像仍是单位理想，这将迫使箭头的核为整环，与 $\mathfrak m$ 极大矛盾。因此 $L_c,J_c$ 至少一个含有 $\mathfrak m$ 外的元素。用 `IdealFamily.exists_notMem_eq_top`，在使该元素可逆的每条箭头上，相应理想都成为单位理想，从而点进入 $D$。

先把 $\delta_1$ 限制到相对 $O\cap O'$ 的类，再与 $\xi$ 取系数 $K$ 的乘积，最后沿对角映射拉回到相对 $D$。该对角映射在商上有定义，因为处于 $D$ 的点沿对角进入 $(O\cap O')\times\mathrm{pt}$ 或 $\mathrm{pt}\times O_J$。由 $K$ 的 Zariski 下降和 `relFreeAb.isCohomEquiv_of_le`，相对 $O'$ 的总上同调到相对 $D$ 的限制为双射，取刚构造的类的逆像为 $\delta'$。

对任意 $\phi,\Theta,T,w$，局部覆盖随 $\phi$ 拉回，$\Theta$ 的同一限制映射单射，故可在相对 $D$ 的总上同调检验等式。用乘积自然性以及 $\delta'$ 的选取等式，再代入 $\delta_1$ 的归纳等式。因为两个截面在 $J=0$ 处相等，其相对自由群映射在那里逐生成元相等。故 `mulClass_congr_of_eq_on_zeros` 允许在与 $\xi$ 的乘积中把旧截面换成新截面。遗忘 $\xi$ 的支集后，`mulClass_eq_comp_etaAt` 把该乘积写成由两个首坐标之和诱导的 $\eta$ 算子。对角拉回的两种写法在自由群生成元上均给相同的纯张量，因而相同。合并首项与归纳所得尾部就是 `foldr` 的递推式。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDuality%2FMovingKernel.lean&view=source&end=80#L46)
