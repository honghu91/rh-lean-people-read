# Bessel 型 Poincaré 级数的支撑与变换律

### L14 Data.filling_fits

第零级空间使用的数据满足填充模型的五条相容条件。各无穷位的 Bessel 系统取自给定存在性引理，指标按标准 Bessel 标架排列，选定的尖点型核是幂等核。第零级空间的格基公式，把有限标架写成标量、列侧中心点、填充格基和一个整可逆矩阵的乘积。该整矩阵在选定位点约化为单位。最后，有限标架公式所用的 $\eta$ 是 $\mathrm{latticeScale}(0)$ 的逆标量矩阵，因此与列群的全部元素交换。 [填充相容性的五个字段](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l26-fillingfits) · [Lean 源码 · 由给定格基逐项验证相容条件](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=22#L13)

### L27 Data.columnCoords

先用 $X_0$ 上的中心标量 $\mathrm{latticeScale}(0)$ 右平移列形式。这个平移可逆，逆由反向标量给出。然后在双陪集代表处读出 Weyl 坐标，并用填充相容性给出的 Weyl–Bessel 坐标同构，得到各类的 Bessel 坐标。 [Lean 源码 · 中心平移与填充模型的坐标映射复合](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=28#L24)

### L32 Data.goodProjTranslate

给定 $s\in\mathcal G$，先在第零级主层形式上施加右平移 $s$，再施加良形式的幂等算子 $e_0$，并乘 $|\mathcal G|$。以 $e_0$ 的像为值域，得到线性映射 $y\mapsto|\mathcal G|e_0(sy)$。 [Lean 源码 · 右平移、幂等投影及归一化](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=33#L30)

### L40 Filling.Fits.poincare_rat_mul

若 $\gamma\in\Delta$，把 Poincaré 级数在 $\gamma g$ 处展开。内层每个被加数的群元为 $\gamma'\gamma$。右乘 $\gamma$ 双射地排列 $\Delta$，所以内层和不变。再按类与坐标相加，得到左 $\Delta$ 不变性。 [Lean 源码 · 用群的右乘双射重排级数](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=41#L38)

### L46 Filling.Fits.exists_besselFin_mul_mem_of_ne_zero

若 Bessel 子群上的 Poincaré 级数在 $g$ 处非零，至少一个有理 Bessel 平移及一个类坐标的截断项非零。截断项的定义要求该平移的有限分量，再左乘由其类代表和 $\eta$ 给出的次数零块矩阵后，把 $g_f$ 送入标准主层。这两个左平移都属于有限 Bessel 子群。因此它们的乘积是所需的有限 Bessel 元素。 [引用引理 · 截断的有限层指标](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l96-cutbessel) · [Lean 源码 · 若无这样的有限平移则所有截断项为零](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=50#L43)

### L58 Filling.Fits.poincare_bessel_normal_form

记 $P_\psi$ 为由列 $\psi$ 给出的 Bessel 型 Poincaré 函数。给定幺幂元 $n$、次数零块的点 $a$ 和 $x$，假设 $x_f$ 属于标准主层。要计算 $P_\psi(n\,\iota_X(a)x)$。把 $a_f\eta$ 写成有理点、列类代表 $d$、列层元素的乘积。利用幺幂群的强逼近，选择有理幺幂元 $u$，使 $u_f^{-1}n_f$ 在以相应列点共轭后落入主层。用有理 Bessel 左不变性，先移去 $u$ 和列分解中的有理点，归约到类代表 $d$ 的有限主层条件。 [数学证明 · 幺幂群在主层模下的强逼近](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l125-fillingexists_besselu_approx) · [Lean 源码 · 取列类分解并选择有理逼近](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=71#L63)

在归约后的点上，若某个截断项非零，它的有限坐标给出一项相对 $d$ 的 Bessel 群同余。类唯一性引理迫使其指标也是 $d$，并且该有理元属于 $d$ 的格幺幂子群。于是只剩这一类的幺幂求和。截断函数沿该子群的和为 $1$，Bessel 函数在这些点上给出同一个因子，从而级数为 $A(\psi(d))$ 与无穷 Bessel 函数的点积。 [引用引理 · 有限 Bessel 同余强制类相同](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l145-fillingeq_and_mem_classunip_of_bessels) · [引用引理 · 类幺幂和消去截断](/proof/notes?file=src%2FNew%2FFilling%2FPoincareSeries.lean#l116-tsum_cutbessel_classunip) · [Lean 源码 · 从全级数筛到代表 $d$](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=83#L69)

恢复原来的点时，次数零块的有理协变性将 $\psi(d)$ 还原成 $\psi(a_f\eta)$。无穷 Bessel 坐标的等变性将 $a_\infty$ 移到 Weyl 系数上，变成 $a_\infty^{-1}$ 的作用。幺幂方向只贡献加法特征标。有限逼近关系使消去有理 $u$ 后的有限端角色为平凡，而有理 $u$ 的全局加法特征标为一，所以剩下的角色正是 $\chi(n)=\psi_E(-(g\varpi)^{-1}\operatorname{simpleRootSum}(n))$，其中 $g,\varpi$ 是填充数据。因而

$$
P_\psi(n\,\iota_X(a)x)
=\chi(n)\,A\bigl(a_\infty^{-1}\cdot\psi(a_f\eta)\bigr)\cdot W(x_\infty).
$$

[Lean 源码 · 恢复 Weyl 坐标、无穷 Bessel 值和全局特征标](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=95#L84)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=95#L58)

### L101 Filling.Fits.isGeneric_poincare

在有限主层的任一开陪集上考察函数及其幺幂平移。若所有平移上的值都为零，局部函数可取零。否则由非零支撑引理，某个有限 Bessel 元素把一个非零点移到主层。将相应的逆平移分解成幺幂元与次数零块的乘积。同一个分解适用于整个开陪集，因为其中各点只相差一个右侧主层元素。于是在该陪集上应用上条的正常形式，将变化的幺幂元提出为共同角色 $\chi(n)$，其余部分给出一个连续函数。取 $n=1$，这个连续函数就是原函数在该处的值，从而由开覆盖得到全局连续性及幺幂变换律。有理 Bessel 左不变性由级数的换元直接成立。 [Lean 源码 · 利用非零支撑和 Bessel 分解给出局部连续表达](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=116#L101)

将分次移位矩阵写成 $c$ 倍的 Bessel 特征标矩阵。若 $\sigma=\operatorname{simpleRootSum}(n)$，则该矩阵与 $n$ 的迹为 $\sigma+\overline{\operatorname{simpleRootSum}(n^{-1})}=\sigma-\bar\sigma$。$\bar c=c$、$\bar j=-j$，故迹角色的自变量等于 $jc\sigma$ 与其共轭的平均。标准加法特征标在这个平均上的值等于在 $jc\sigma$ 上的值。代入 $jc=-(g\varpi)^{-1}$，得到正常形式中的同一个 $\chi(n)$，所以三条泛型条件都成立。 [引用引理 · Bessel 特征标矩阵的迹与逆元公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l88-fillingbesselcharmatrix "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用分次尺度识别展开所需角色](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=123#L117)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FBesselGeneric.lean&view=source&end=123#L101)
