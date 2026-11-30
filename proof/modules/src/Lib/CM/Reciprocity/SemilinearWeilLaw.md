# 半线性映射与有限 Weil 表示

### L18 multiplierRatio

记有限 Weil 乘子为 $\Delta(g)$，定义因子为 $\sigma(\Delta(g))/\Delta(g)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean&view=source#L18)

### L20 map_finMultiplier_mul_conj

用乘法性把两个因子合到 $\sigma$ 内。$\Delta(g)\overline{\Delta(g)}$ 是 $\|\Delta(g)\|^2$ 在复数中的像。有限 Weil 乘子的范数平方是自然数，任何保单位的复数环自同态都固定自然数。 [有限 Weil 乘子的范数平方](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l181-norm_finmultiplier_sq) · [Lean 源码](/?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean&view=source&end=21#L20)

### L28 multiplierRatio_sq

将乘子的符号反转公式用于 $(1,g)$，矩阵不变，因此 $\overline{\Delta}=\upsilon(\det g)\Delta$。记后一特征值为 $v$。代入乘子与其共轭的乘积公式，即 $\sigma(v)\sigma(\Delta)^2=v\Delta^2$。因特征取单位值且 $\Delta\ne0$，除以 $\sigma(v)\Delta^2$ 即得比值的平方。 [乘子的符号反转公式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l200-weilmultiplier_neg) · [乘子与其共轭的乘积](/proof/notes?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean#l20-map_finmultiplier_mul_conj) · [有限 Weil 乘子非零](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l178-finmultiplier_ne_zero) · [Lean 源码](/?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean&view=source&end=30#L28)

### L37 Space.semilinear_intertwines_weil

设 $L$ 是 $\sigma$ 半线性映射，取值于有限部分。假设 $L$ 将有限平移 $x$ 交织到平移 $bx$，$\sigma(\psi_0(z))=\psi_0(b\bar b z)$ 对所有 $z$ 成立，且 $R$ 与共轭位集合不相交。有限 Heisenberg 算子 $H(x)$ 是平移乘以一个由 $\psi_0$ 给出的相位。将 $x$ 乘 $b$，相位参数乘 $b\bar b$。利用 $L$ 的半线性性，得 $L H(x)=H(bx)L$ 在有限部分成立。 [有限 Heisenberg 平移的相位](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l70-semichar)

由 $\psi_0$ 的自对偶判据、相位假设和 $\sigma$ 的单射性，任意有限阿代尔 $z$ 为整当且仅当 $b\bar b z$ 为整。在每个有限位取单分量阿代尔，分别取该分量为 $1$ 和一致化元的倒数。前者给 $b\bar b$ 的各分量为整，后者排除其落入极大理想，所以各分量都是局部单位。取整阿代尔单位 $a_0$ 使 $a_0\overline{a_0}=b\bar b$。令 $e$ 为 $R$ 的示性幂等元。把 $x$ 替成 $x+e(1-x)-\overline{e(1-x)}x$，在 $R$ 变为 $1$，在共轭位集合变为 $\bar x x$，其余分量保持。因 $e\bar e=0$，这保持范数和乘法。对 $a_0,a_0^{-1}$ 同时替换，得互逆的 $a,a'$，且 $ea=e$。于是 $u=ba'$ 有范数 $1$ 且 $b=ua$，故 $b$ 可逆。 [整有限阿代尔的自对偶判据](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi%E2%82%80_mul_eq_one_iff) · [整有限阿代尔单位的范数方程](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l91-exists_norm_eq_%C3%B4)

记真空为 $v$，记 $\omega(u)$ 为标量矩阵 $u$ 的 Weil 作用。对每个 $g$，$\omega(g)v$ 被 $H(gy)$ 固定，其中 $y$ 在标准格。对格内 $y$，$a'y$ 仍在格内，且 $bga'y=ugy$。将 $L$ 施于相应固定式，得 $L\omega(g)v$ 被所有这样的 $H(ugy)$ 固定，故 $L\omega(g)v=c_g\omega(ug)v$，特别 $Lv=c_1\omega(u)v$。利用有限部分由 $H(x)v$ 张成，证明 [平移不动向量是移过的真空的倍数](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l57-spaceexists_eq_smul_omega_vacelem)
$$
\langle\omega(u)v,Lf\rangle=c_1\sigma(\langle v,f\rangle)
$$
对所有有限向量 $f$ 成立。在生成元上，将 $H(bx)$ 藉酉作用移过 $\omega(u)$，只剩 $H(ax)$。标准格上的真空投影给矩阵系数为格的示性值，而 $a,a'$ 都整，$ax$ 与 $x$ 同时在格内或格外。其 $0,1$ 值被 $\sigma$ 固定。由加法及半线性性传到张成空间。现在取 $f=\omega(g)v$，用酉性及真空矩阵系数公式，得 [真空的 Weil 矩阵系数](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l208-spacedatainner_omega_of_vacelem)
$$
c_g/\overline{\Delta(g)}=c_1\sigma(1/\overline{\Delta(g)}).
$$
结合乘子与其共轭的乘积公式及 $\Delta(g)\ne0$，得到 $c_g=c_1\sigma(\Delta(g))/\Delta(g)$。这就是在真空上的 Weil 交织式。用 Weil 算子的有限平移共轭公式、$bgx=gbx$ 和 $u$ 的中心性，将式子传到每个 $H(x)v$，再由张成得到全有限部分的式子。 [Weil 算子与有限 Heisenberg 平移](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l61-spaceomega_finheisop)

最后把 Schwartz–Bruhat 函数写成盒函数的有限 Schrödinger 平移线性组合。$\sigma$ 保持盒函数的示性值，因 $a$ 在 $R$ 上为 $1$，平移向量的 $R$ 分量不变。由 $a\bar a=b\bar b$，相位按 $\sigma(\psi_0(z))=\psi_0(a\bar a z)$ 变为以 $ay$ 平移的相位。因此对第 $y$ 项，$\sigma$ 作用使系数取 $\sigma$ 的像并将平移改为 $ay$。另一方面，命名向量将每个平移后的盒函数送到真空的 Heisenberg 平移。施以 $L$ 后平移乘 $b=ua$，用协变性将 $u$ 移到外侧，并用真空公式提出 $c_1$。逐项求和即得关于 $L(\Psi\otimes v)$ 的公式。 [Schwartz–Bruhat 函数的有限盒函数展开](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l218-spaceexists_schrodingercomb_eq) · [Lean 源码](/?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean&view=source&end=79#L37)
