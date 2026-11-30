# 局部上同调的深度消失及 Zariski 下降

### L15 someUnitLocus

在测试的可表函子中挑出使某个 $f_i$ 成单位的态射。后合成只需继续使用这个指标，因环同态保持单位，所以构成子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FDepthVanishing.lean&view=source&end=16#L15)

### L21 depth_vanishing

对弱正则序列的长度归纳，空序列与 $n<$ 长度矛盾。若首元是 $r$，它在 $M$ 上正则，尾序列在 $M/rM$ 上弱正则。对每个 $m<n$ 用归纳假设得 $H^m(M/rM)=0$，故按 $h_\delta$，$r$ 在 $H^n(M)$ 上正则。又 $r\in I$，由 $h_I$，每个类都被某个 $r$ 的幂杀掉。正则性传到该幂，于是每个类为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FDepthVanishing.lean&view=source&end=29#L21)

### L33 DepthVanishing.subsingleton_of_isWeaklyRegular

令 $A=c.\mathrm{baseAlg}$。在平坦 $A$-代数 $B$ 的范畴比较 $B\mapsto(B,B^\iota)$ 与原 Hodge 测试。用外代数的标准基将 $\bigwedge_B B^\iota$ 自然地识别为有限个 $B\otimes_A A$ 的积。两边共同考察 $h_c$ 中使某个 $f_i$ 成单位的子函子 $W$。对一个单位条件 $g$，单位轨迹在两边分别由倒置 $g$ 的测试或代数表示。对其可表对象，比较在表示对象的系数上双射，故在上同调上双射。单位轨迹两两相交对应 $gh$，全轨迹对应 $1$。闭类由此把比较的双射性从这些可表轨迹传到它们并的相对自由阿贝尔群（freeAb_iSup、relFreeAb.shortExact）。同法可将平坦基变性质传到该相对自由群。

在平坦代数一边，取系数 $B\mapsto B\otimes_A M$ 并记所得群为 $H^n(M)$。对每个 $f_i$，在倒置 $f_i$ 的系数下，单位轨迹由 $B[1/f_i]$ 表示，且这一局部化使系数不变，故其包含是上同调等价。$W$ 含有该轨迹，于是相对群在倒置 $f_i$ 后消失。由平坦基变和局部化判据，每一原类被 $f_i$ 的某个幂杀掉，故 $(f_i)_i$ 含于该类零化理想的根。若 $r$ 在 $M$ 上正则，$0\to M\xrightarrow{r}M\to M/rM\to0$ 张量平坦 $B$ 后仍正合。长正合列给出低次商群消失时 $r$ 在 $H^n(M)$ 上正则。应用深度消失引理得 $H^n(A)=0$。由上同调保持该有限积和前述比较双射，原 Hodge 相对群也为零。 [弱正则序列的抽象深度消失](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FDepthVanishing.lean#l21-depth_vanishing) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FDepthVanishing.lean&view=source&end=75#L33)

### L77 isCohomEquiv_someUnitLocus

取长度 $n+1$ 的常值 $1$ 序列，它弱正则且所生成理想被 $\operatorname{span}(f_i)$ 包含，因为后者为全环。由 DepthVanishing.subsingleton_of_isWeaklyRegular，所有次数的相对上同调均消失。用 relFreeAb.isCohomEquiv_iff_subsingleton 即得包含上的等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FDepthVanishing.lean&view=source&end=80#L77)

### L85 hodge_vanishing_along_diagonal

在 $2d$ 变量多项式环里，前 $d$ 个变量构成弱正则序列。模去前 $i$ 个变量后，第 $i$ 个变量的乘法只移动单项式的该指数。若乘积在前 $i$ 个变量生成的理想中，则原非零单项式也各含前 $i$ 变量之一，故原多项式已在该理想中。这给出商上的正则性。坐标变换 $(u,v)\mapsto(u-v,-v)$ 是对合，故将前半变量送到各差的映射是同构。再复合题设的平展坐标映射，是平坦映射。弱正则序列沿平坦基变传递，因此 $x_i-x_{d+i}$ 构成长度 $d$ 的弱正则序列。对它们生成的理想应用 DepthVanishing.subsingleton_of_isWeaklyRegular。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FDepthVanishing.lean&view=source&end=94#L85)

### L98 hasZariskiDescent_hodgeCoeff

固定测试及点 $y$。在平方零代数中，考虑所有一旦被变成单位就把 $y$ 送入 $U$ 的元素。若它们生成真理想，则含于某个极大理想，违背题设对该极大理想提供的元素。故取有限个这样的生成元生成单位理想。它们在底代数的投影仍生成单位理想，任一测试换环后也如此。由 isCohomEquiv_someUnitLocus，至少一个投影为单位的轨迹在相应可表测试上上同调稠密。平方零扩张中的单位恰由其投影判断，所以该轨迹落在 $U$ 的原像内。稠密性沿包含传递，得到 Hodge 系数的 Zariski 下降。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FDepthVanishing.lean&view=source&end=104#L98)
