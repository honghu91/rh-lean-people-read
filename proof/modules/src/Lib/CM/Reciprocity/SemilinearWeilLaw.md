# 半线性映射与有限 Weil 表示

### L18 multiplierRatio

记有限 Weil 乘子为 $\Delta(g)$，定义因子为 $\sigma(\Delta(g))/\Delta(g)$。 [Lean 源码](/?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean&view=source#L18)

### L20 map_finMultiplier_mul_conj

先用乘法性把两因子合到 $\sigma$ 里面。$\Delta(g)\overline{\Delta(g)}$ 是 $\|\Delta(g)\|^2$ 的复值嵌入，而 `norm_finMultiplier_sq` 将它识别为自然数的像，每个环自同态都固定自然数。 [Lean 源码](/?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean&view=source&end=21#L20)

### L28 multiplierRatio_sq

将 `weilMultiplier_neg` 用于 $(1,g)$ 及其符号反转，矩阵不变，给 $\overline{\Delta}=\upsilon(\det g)\Delta$。记后一特征值为 $v$。代入 L20 即 $\sigma(v)\sigma(\Delta)^2=v\Delta^2$。因特征取单位值且 $\Delta\ne0$，除以 $\sigma(v)\Delta^2$ 即得比值的平方。 [Lean 源码](/?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean&view=source&end=30#L28)

### L37 Space.semilinear_intertwines_weil

先把交织关系传到含相位的有限 Heisenberg 算子 $H(x)$。其相位是 $\psi_0$ 的值。把向量乘 $b$ 会使相位参数乘 $b\bar b$，所以 $L H(x)=H(bx)L$ 在有限部分成立。

由 $\psi_0$ 的自对偶判据和 $\sigma$ 的单射性，$\bar b b$ 乘入后保持整阿代尔格的成员条件。具体在每个有限位用单分量阿代尔测试，再分别取 $1$ 和一致化元的倒数，得到 $\bar b b$ 的每个分量赋值为 $1$。由 `exists_norm_eq_Ô` 取整阿代尔单位 $a_0$ 具有范数 $\bar b b$。令 $e$ 为 $R$ 的示性幂等元。把 $x$ 替成 $x+e(1-x)-\overline{e(1-x)}x$，在 $R$ 变为 $1$，在共轭位集合变为 $\bar x x$，其余分量保持。因 $e\bar e=0$，这保持范数和乘法。对 $a_0,a_0^{-1}$ 同时替换，得互逆的 $a,a'$，且 $ea=e$。于是 $u=ba'$ 有范数 $1$ 且 $b=ua$，故 $b$ 可逆。

记真空为 $v$，记 $\omega(u)$ 为标量矩阵 $u$ 的 Weil 作用。对每个 $g$，$\omega(g)v$ 被 $H(gy)$ 固定，其中 $y$ 在标准格。对格内 $y$，$a'y$ 仍在格内，且 $bga'y=ugy$。将 $L$ 施于相应固定式，由 `exists_eq_smul_omega_vacElem` 得 $L\omega(g)v=c_g\omega(ug)v$，特别 $Lv=c_1\omega(u)v$。利用有限部分由 $H(x)v$ 张成，证明
$$
\langle\omega(u)v,Lf\rangle=c_1\sigma(\langle v,f\rangle)
$$
对所有有限向量 $f$ 成立。在生成元上，将 $H(bx)$ 藉酉作用移过 $\omega(u)$，只剩 $H(ax)$。标准格上的真空投影给矩阵系数为格的示性值，而 $a,a'$ 都整，$ax$ 与 $x$ 同时在格内或格外。其 $0,1$ 值被 $\sigma$ 固定。由加法及半线性性传到张成空间。现在取 $f=\omega(g)v$，用酉性及 `dataInner_omega_of_vacElem`，得
$$
c_g/\overline{\Delta(g)}=c_1\sigma(1/\overline{\Delta(g)}).
$$
结合 L20 和 $\Delta(g)\ne0$，得 $c_g=c_1\sigma(\Delta(g))/\Delta(g)$。这就是在真空上的 Weil 交织式。用 Weil 算子的有限平移共轭公式、$bgx=gbx$ 和 $u$ 的中心性，将式子传到每个 $H(x)v$，再由张成得到全有限部分的式子。

最后由 `exists_schrodingerComb_eq` 把 Schwartz–Bruhat 函数写成盒函数的有限 Schrödinger 平移线性组合。$\sigma$ 保持盒函数的示性值，因 $a$ 在 $R$ 上为 $1$，平移向量的 $R$ 分量不变。相位通过 $\sigma(\psi_0(z))=\psi_0(a\bar a z)$ 变为以 $ay$ 平移的相位。因此对第 $y$ 项，$\sigma$ 作用使系数取 $\sigma$ 的像并将平移改为 $ay$。另一方面 `name_schrodingerAct_boxIndicator` 把该函数的命名向量写成真空的 Heisenberg 平移。施以 $L$ 后平移乘 $b=ua$，用协变性把 $u$ 移到外侧，并用真空公式提出 $c_1$。逐项求和即得关于 $L(\Psi\otimes v)$ 的公式。 [Lean 源码](/?file=src%2FLib%2FCM%2FReciprocity%2FSemilinearWeilLaw.lean&view=source&end=79#L37)
