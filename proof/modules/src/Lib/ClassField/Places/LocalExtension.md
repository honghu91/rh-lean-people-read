# 局部扩张的分歧指数与剩余次数

### L13 valuation_residueCard_lt_one

剩余域的阶等于整数环极大理想作为加法子群的指数，故该阶乘以 $1$ 落入极大理想。极大理想由赋值严格小于 $1$ 的元素组成，所求不等式成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean&view=source&end=15#L13)

### L19 IsLocalGalois.of_finite

设 $V\le\Gamma$ 是开子群，其固定域 $k'$ 是底局部域 $k$ 的有限扩张。记 $O=A\cap k$、$P=A\cap k'$。由 `IsLocalGalois.frobenius_spec`，$A$ 中的元素整于 $O$，因此 $P$ 是 $O$ 在 $k'$ 中的整闭包。扩张在特征零下可分，$O$ 是离散赋值环，故整闭包是有限无挠的 $O$ 模，因而自由，秩为 $[k':k]=[\Gamma:V]$。$P$ 是 Noetherian 赋值环，且底域均匀元仍在 $P$ 的极大理想内，故 $P$ 是离散赋值环。$P$ 的剩余域是 $O$ 的剩余域的有限扩张，$V$ 的每个元素仍保持 $A$，给出 $k'$ 的局部 Galois 条件。

记 $D=[\Gamma:V]$，底域和扩域的均匀元分别为 $\pi,\pi'$。因为 $\pi$ 的赋值小于 $1$，有 $v(\pi)=v(\pi')^e$ 且 $e>0$。设剩余域扩张次数为 $f$，则 $q'=q^f$。对任意 $x\in O$，用自由模同构取商，得 $P/xP\cong (O/xO)^D$ 作为模，因而两边具有相同的自然数基数（无穷集合按 Lean 约定记零），特别适用于自然数 $n$。另一方面，$P/\pi P$ 由均匀元幂的计数公式有 $(q')^e$ 个元素，由自由模等式则有 $q^D$ 个元素。由 $q>1$ 得 $ef=D$。

对任意非零 $z$，写 $\operatorname{ord}_k(z)=a/b$，其中 $b>0$。规范化赋值公式给出 $v(z)^b=v(\pi)^a=v(\pi')^{ea}$，故 $b\operatorname{ord}_{k'}(z)=ea$。这给出 $\operatorname{ord}_{k'}=e\operatorname{ord}_k$。若 $V$ 包含惯性群，取 $k'$ 的 Frobenius $\tau\in V$，以及 $k$ 的 Frobenius $\sigma$。$\tau$ 与 $\sigma^f$ 在剩余域上同为 $q^f$ 次幂，故相差一个惯性元素，所以 $\sigma^f\in V$。$\sigma^j i$ 在 $\Gamma$ 中稠密，惯性元素 $i$ 在 $V$ 中。因 $V$ 开，每个左陪集都有某个 $\sigma^j$ 作代表，再用 $\sigma^f\in V$ 取 $0\le j<f$。所以 $D\le f$，与 $ef=D>0$ 合用得 $e=1$。 [算术 Frobenius、整性与稠密性](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean#l81-islocalgaloisfrobenius_spec) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean&view=source&end=49#L19)

### L53 IsLocalGalois.exists_ordRat_eq_intCast

取非零元素 $x$ 的开稳定子 $V$。其固定域 $k'$ 包含 $x$，且由假设 $V$ 包含惯性群。L19 给出此扩张的分歧指数为 $1$，所以两边规范化次数相同。在 $k'$ 中，$x$ 可写为单位乘均匀元的某个整数次幂，故其次数为整数。这也是它在 $k$ 上规范化后的次数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean&view=source&end=56#L53)
