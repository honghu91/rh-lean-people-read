# 从整列的局部类型到行的长度预算

### L22 isTameType_of_roots

设根重集 $M$ 至多有 $N$ 项，每个根 $y$ 的阶整除某个 $\ell^a-1$，其中 $1\le a\le r$。于是 $X^{\operatorname{lcm}_{1\le a\le r}(\ell^a-1)}-1$ 在所有根上消失。每个 $y$ 是次数 $a$ 的非分歧扩张中剩余域单位根的 Teichmüller 提升。它在 $\mathbb Z_\ell$ 上的最小多项式首一、次数至多 $a\le r$。把这些最小多项式相乘，得到次数至多 $Nr$ 的首一多项式，同样在所有根上消失。谓词 $K$ 接受所有此类消去多项式，故满足温和型的两项要求。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=32#L19)

### L36 IsColumn.eq_one_of_mem_inertiaAbove

在 $\ell$ 上位点、指定分歧位点以及层集 $S$ 之外，列的局部条件给出非分歧。非分歧表示在惯性群上为恒等，所以题设惯性元素的表示矩阵为 $1$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=38#L36)

### L43 inClass_of_isLatticeIn

在 $\ell$ 上位点 $w$，整格的矩阵表示经系数包含与格的基变换，嵌入原列的局部表示。扩标量后的基同构保持 Hodge–Tate 跳跃，因此整格在系数嵌入 $\gamma$ 上读到原列在相应复嵌入上的重集。潜在晶体性也传给整格。在 $w$ 不属于指定分歧素数时，原列的良局部条件使它在该位点晶体。 [Lean 源码 · 格与跳跃相容](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=57#L40) · [Lean 源码 · 基变换保持跳跃](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=66#L63)

在指定分歧位点，考察的是惯性元 $s$ 在线性晶体 Frobenius 表示中的算子，Weil 次数为零。这个惯性算子在单位元附近平凡，故有某个正幂等于 $1$，在特征零下可按互异单位根分解。若 $P$ 消去这一算子，则这些特征值都是 $P$ 的根。若 $Q$ 在这些根上为零，它也消去原列的这个晶体算子，因而消去等变嵌入其中的整格所对应的算子。对列族使用共同的这种条件，便得到整格的类条件。 [局部消去多项式的含义](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean#l40-polykillsat) · [Lean 源码 · 从特征值到消去多项式](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=62#L58)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=66#L43)

### L73 relLength_obeyingCocycles_le

把满足列矩阵差关系的模 $\ell^m$ 余循环限制到局部群，并记其在 $L/\ell^mL$ 的余循环模中所成的像为 $S_{\rm loc}$。假定列与 $L$ 都在同一晶体测试类中，而且局部群到对应 $p$ 进群的映射是开嵌入。整晶体余循环的约化像 $C$ 满足所有晶体关系，所以只需控制相对指数 $[S_{\rm loc}:S_{\rm loc}\cap C]$。局部对偶表明，只要两类余循环都与对偶测试模 $H$ 杯积为余边界，这个指数就整除 $[Z_f^1(L^\vee(1)):Z_f^1(L^\vee(1))\cap H]$。将指数比较换成 $\ell$ 进长度，得到所需方向。这里 $H$ 取整个测试类的杯积正交模。 [Lean 源码 · 应用局部对偶](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=95#L70) · [局部对偶的指数整除](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FCrystallineDuality.lean#l61-ispotcrysrelindex_dvd_of_orthogonal)

核对扭性余循环的杯积条件时，矩阵关系的图子表示给出一个整格 $Y$ 和等变映射 $\bar t:Y\to L/\ell^mL$。$Y$ 同时嵌入列矩阵模，故属于同一类。图中的矩阵差是一个整余边界，除去 Artin–Rees 的共同幂后仍给晶体余循环。于是待估扭性余循环是 $Y$ 的晶体余循环经 $\bar t$ 所得的像，并具有所需连续性。 [Lean 源码 · 用图子表示找晶体原像](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=105#L96)

取 $\bar t$ 的整线性提升 $t:Y\to L$。它与 Galois 作用的交换差因模 $\ell^m$ 等变而被 $\ell^m$ 整除。对偶求值形式 $(y,\lambda)\mapsto\lambda(t(y))$ 的 Galois 差因此也被 $\ell^m$ 整除，除后的余循环在晶体周期环内是余边界。这个整形式恰组成测试类允许的模 $\ell^m$ 配对，其杯积就是局部扭性余循环与 $H$ 的杯积。由 $H$ 的正交性该杯积为余边界。对整晶体余循环本身的约化，直接用 $L$ 作为测试格。这就满足局部对偶的两项假设。 [Lean 源码 · 提升配对和检验杯积](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=115#L106)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=115#L73)

### L124 IsRow.eventually_isBalanced

固定行表示 $R$，秩为 $n$，以及与 $\ell$ 互素的指定分歧位点 $w$。扩大系数环后，取满矩阵张成的稳定格 $u$。模 $\ell^M$ 后连续性变成局部常值，行的局部条件使它在允许集外非分歧。再选行定义给出的标量惯性元素 $\gamma$，其标量 $s$ 的剩余阶大于 $4n+2$。于是 $s-1$、$s+1$ 都为单位，且剩余域基数也大于 $4n+2$。由共轭自对偶的迹等式，若 $u(g)=\alpha I$，则 $u((g^c)^{-1})=\chi(g)^{t-1}\alpha I$。这是将该等式对所有 $u(h)$ 取迹，再用满矩阵张成和迹配对非退化所得。对惯性 $\gamma$，$\chi(\gamma)=1$，故两侧标量相同。 [Lean 源码 · 平衡性的表示条件](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=150#L120)

全局余边界在 $\ell$ 上限制后仍是整晶体余边界的约化，满足晶体关系。对任一截断模数 $a\mid\ell^M$，在 $\ell$ 上位点，局部长度至多晶体余循环的秩乘 $\operatorname{length}(O/a)$。该秩等于 $n$ 加对应嵌入上的负跳跃数。按位点求和时，嵌入集合两两不交，且每对共轭嵌入的负跳跃数总计至多 $n$，所以 $\ell$ 上各位点只在总秩项之外额外贡献 $D.f n\operatorname{length}(O/a)$。 [Lean 源码 · 晶体关系和 $\ell$ 上的长度](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=168#L151) · [由负跳跃计算秩](/proof/notes?file=src%2FNew%2FSelmer%2FCrystallineRank.lean#l28-finrank_cryscocycles_eq_add_neg_jumps)

在指定分歧的非 $\ell$ 位点，温和余循环估计给出 $n\operatorname{length}(O/a)$ 加惯性矩阵差的核长度。核长度至多该差的行列式赋值，归一化后至多 $n c_\ell$，其中 $c_\ell=\mathrm{crudeUnit}(\ell,D)$。对共轭标量差，行条件给 $\chi(g)=g_i^n$，而 $\alpha'=\chi(g)^{t-1}\alpha$。利用 $\chi(g^c)=\chi(g)$，令 $e=\max(1,t)$，由自然数减法的截断规则得 $\alpha-\chi(g^c)\alpha'=\alpha(1-g_i^{ne})$。这里 $\alpha$ 是单位，且 $1\le ne\le D.rD.t$，所以标量项的归一化成本也至多 $nc_\ell$。将这些额外长度合入平衡预算 $\beta$，再加指定 $w$ 及共轭逆惯性两处的行列式成本。用每处 $nc_\ell$ 及选定位点集合的计数界，得到总归一化成本至多 $10D.f n c_\ell$。 [指定素数幂差的赋值界](/proof/notes?file=src%2FNew%2FSelmer%2FAptTuples.lean#l24-ellval_le_crudeunit) · [指定分歧位点的个数界](/proof/notes?file=src%2FNew%2FSelmer%2FAptTuples.lean#l28-card_le_of_subset_placesaboveg) · [Lean 源码 · 非 $\ell$ 位点和总预算](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=175#L153) · [温和余循环的长度估计](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean#l55-length_localcocycles_le)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRowBalanced.lean&view=source&end=175#L124)
