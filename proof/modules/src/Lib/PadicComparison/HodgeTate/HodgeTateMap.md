# Hodge–Tate 映射及乘积公式

### L18 PairH

令 `PairH N` 为测试对范畴上的总 Ext。第一变元是把 $N$ 与 $(S,M)\mapsto B_{S,M}$ 复合所得的阿贝尔群函子，第二变元为标量系数函子 `scalarCoeff`。总 Ext 对各上同调次数取直和。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source#L18)

### L22 hodgeTateMap

对 $x\in\operatorname{HodgeH}^q(N)$，沿 `toHodgeTest` 限制，并沿自然映射 $B_{S,M}\to T\oplus M$ 在第一变元拉回。把所得第 $q$ 次类放入总 Ext，再后接 `contractionPow h`，即缩并类的第 $h$ 个 Yoneda 幂后接外代数次数零投影。限制、拉回、次数包含和复合均加性。标量作用在系数上由次数零作用类表示，`act_comp_contractionPow` 把它移过缩并幂，`comp_smul` 给出标量可提出，故此构造 $k$ 线性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=25#L22)

### L29 PairH.map

$\alpha:N'\to N$ 在 `pairAlg` 上逐点给出 $N'(B_{S,M})\to N(B_{S,M})$。沿该自然变换在总 Ext 的第一变元前复合，得所需反变映射。前复合加性，且 `comp_smul` 说明它与作用于系数的 $k$ 标量相容。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=30#L29)

### L34 restrictToPairs

沿 `toTest` 忘去测试对的模，并沿 $B_{S,M}\to T$ 对第一变元拉回第 $n$ 次类，最后将它放入总 Ext 的第 $n$ 次直和项。这些映射均加性。把 $k$ 标量写作在系数端后接的态射类，限制和后复合相容，且次数包含与复合相容，所以该映射 $k$ 线性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=36#L34)

### L38 restrictToPairs_map

`Comparison.pull_comp_restrictAlong` 作用于次数零类 `mk₀ α`，说明两种先后次序一致。先在原测试范畴沿 $\alpha$ 拉回再限制到测试对，等同先限制再沿 $\alpha$ 的限制拉回。将该等式置于相同的第 $n$ 次总 Ext 分量，即得所求。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=43#L38)

### L46 hodgeTateMap_map

对 $\alpha:N'\to N$，先由 `Comparison.pull_comp_restrictAlong` 把沿 $\alpha$ 的拉回交换到测试对上的限制之后。将所得齐次类嵌入总 Ext 并后接同一个 `contractionPow`。复合结合律把沿 $\alpha$ 的前复合交换到最后的结果上，得到 $\lambda_h(\alpha^\ast x)=\alpha^\ast\lambda_h(x)$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=47#L46)

### L51 hodgeTateMap_scale

$\operatorname{scale}(t)$ 来自测试对象的自然映射 $(a,m)\mapsto(a,tm)$。由 `mapExactFunctor_naturality`，限制到测试对后，它在第一变元的拉回可写成在形式系数上的缩放。该缩放与 `contractionPow h` 的复合由 `scaleModule_comp_contractionPow` 等于 $t^h$ 倍的原缩并幂。用结合律与 `comp_smul` 把 $t^h$ 提到整个类前，即得 $\lambda_h(\operatorname{scale}(t)x)=t^h\lambda_h(x)$。 [缩并幂的缩放公式](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTatePairs.lean#l133-hodgetatepairscalemodule_comp_contractionpow) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=55#L51)

### L62 HodgeTatePair.cross

固定 $y$，先取总 Ext 外积 $x\mathbin{\mathrm{cup}}y$，再后接标量系数逐点乘法 $T\otimes T\to T$ 的次数零类。这对 $x$ 加性。标量 $t$ 可先写成第一系数因子上的次数零态射，沿外积后得到张量积上的作用。对纯张量，$(ta)\otimes b$ 经乘法得到 $(ta)b=t(ab)$。由 `abTensor_hom_ext`，这给出整个自然变换上的等式，故构造 $k$ 线性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=66#L62)

### L72 HodgeTatePair.contractionPow_cup

写 $\Lambda=\bigwedge_T M_{\rm test}$ 为形式系数，$D$ 为缩并余循环，$u_l$ 为其第 $l$ 个 Yoneda 幂后接次数零投影的类。设 $x$ 为 $a$ 次类，$y$ 可取总 Ext 中的任意类。要证明楔积后接 $u_l$ 等于 $\sum_{h=0}^{l}\binom lh(-1)^{(a+h)(l-h)}(x u_h)\times(y u_{l-h})$，其中乘号表示外积后的标量系数乘法。对 $l$ 归纳。$l=0$ 时，先楔积再投到次数零等于先投影两个因子再相乘。对纯张量这是 `ExteriorAlgebra.algebraMapInv` 的乘法性，故对外积类也相同。

归纳步在 $\Lambda\otimes\Lambda$ 上用一个取值于两份 $\Lambda\otimes\Lambda$ 的 cocycle $E$。对测试态射 $f$，两分量分别为 $D(f)\otimes\Lambda(f)$ 与 $\Lambda(f)\otimes D(f)$。把 $D$ 的 cocycle 恒等式分别代入两边，对纯张量展开即得 $E$ 的恒等式。把 $E$ 的扩张类接到 $x\mathbin{\mathrm{cup}}y$ 后，第一分量是 $(xD)\mathbin{\mathrm{cup}}y$，第二分量是 $(-1)^a x\mathbin{\mathrm{cup}}(yD)$。为验证这两式，将 $D$ 的逐对象分裂 $v\mapsto(0,v)$ 分别张量在两侧，它们提升恒等映射且自然性差额正是 $E$ 的对应分量。因此 `Cocycle.cohomClass_comp_eq_extClass` 识别相应的扩张类。第二分量还需把次数一的扩张越过次数 $a$ 的 $x$，由 `extClass_sign_comm` 得 $(-1)^a$。

由缩并的分次 Leibniz 公式 `contraction_mul`，沿楔积拉回单次缩并，等于先取上述两分量，并在第二分量的第一因子施加外代数分次对合 $\sigma=\operatorname{scale}(-1)$，再相加后取楔积。由自然性和结合律，将余下的 $l$ 次缩并分别交给归纳假设。若额外一次作用于 $x$，其次数增为 $a+1$，原来的左侧缩并次数 $h$ 改为总次数 $j=h+1$，符号的指数 $(a+1+h)(l-h)$ 正是 $(a+j)(l+1-j)$。若额外一次作用于 $y$，左次数仍为 $j=h$。$\sigma$ 由 `scaleModule_comp_contractionPow` 在 $u_h$ 上给出 $(-1)^h$，故合并的符号指数为 [缩并的分次 Leibniz 公式](/proof/notes?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean#l525-contraction_mul)
$$
a+h+(a+h)(l-h)=(a+h)(l+1-h).
$$
对每个左次数 $j$，两支系数相加为 $\binom{l}{j-1}+\binom{l}{j}=\binom{l+1}{j}$，端点把越界项读作零。这给出题述有限和。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=104#L72)

### L110 hodgeTateMap_cup

沿测试对限制 Hodge 类时，`Comparison.pull_cup` 说明乘积限制为两限制类的外积再后接楔乘，且次数由 $b+a=n$ 确定。将这些类放入总 Ext，后接 `contractionPow l`。应用 `contractionPow_cup`，第 $h$ 项的两个因子就是 $\lambda_h(x)$ 与 $\lambda_{l-h}(y)$，系数为 $\binom lh(-1)^{(a+h)(l-h)}$。因此 $\lambda_l(x\wedge y)=\sum_{h=0}^l\binom lh(-1)^{(a+h)(l-h)}\lambda_h(x)\times\lambda_{l-h}(y)$。 [缩并幂的二项式展开](/proof/notes?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean#l72-hodgetatepaircontractionpow_cup) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FHodgeTateMap.lean&view=source&end=113#L110)
