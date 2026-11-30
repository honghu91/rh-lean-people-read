# 局部扩张的分歧指数与剩余次数

### L13 valuation_residueCard_lt_one

剩余域的阶等于整数环极大理想作为加法子群的指数，故该阶乘以 $1$ 落入极大理想。极大理想由赋值严格小于 $1$ 的元素组成，所求不等式成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean&view=source&end=15#L13)

### L19 IsLocalGalois.of_finite

记 $O=A\cap k$、$P=A\cap k'$。由 `IsLocalGalois.frobenius_spec`，$A$ 的元素整于 $O$，所以 $P$ 是 $O$ 在 $k'$ 中的整闭包。有限扩张中该整闭包是有限、无挠的 $O$-模，因 $O$ 为离散赋值环而为自由模，秩为 $[k':k]=[\Gamma:V]$。$P$ 是 Noetherian 赋值环，底域均匀元在 $P$ 的极大理想内，故 $P$ 是离散赋值环。其剩余域是 $O$ 剩余域的有限扩张，$V$ 的每个元素仍保持 $A$，给出 $k'$ 的局部 Galois 条件。
+
+记 $D=[\Gamma:V]$，底域和扩域的均匀元为 $\pi,\pi'$。因 $\pi$ 的赋值小于 $1$，可写 $v(\pi)=v(\pi')^e$ 且 $e>0$。若剩余域扩张次数为 $f$，则 $q'=q^f$。对底域任一整数 $x$，将上述自由模模去 $x$ 可得 $P/xP\cong (O/xO)^D$ 作为模，所以有相应的元素数等式，特别适用于自然数 $n$。而 $P/\pi P$ 由均匀元幂的计数公式有 $(q')^e$ 个元素，由自由模等式则有 $q^D$ 个元素。由 $q>1$ 得 $ef=D$。
+
+对任意非零 $z$，写 $\operatorname{ord}_k(z)=a/b$，其中 $b>0$。按规范化赋值公式，$v(z)^b=v(\pi)^a=v(\pi')^{ea}$，故 $b\operatorname{ord}_{k'}(z)=ea$。这给 $\operatorname{ord}_{k'}=e\operatorname{ord}_k$。若 $V$ 包含惯性群，取 $k'$ 的 Frobenius $\tau\in V$，以及 $k$ 的 Frobenius $\sigma$。$\tau$ 与 $\sigma^f$ 在剩余域上同为 $q^f$ 次幂，故相差一个惯性元素，因此 $\sigma^f\in V$。$\sigma^j i$ 在 $\Gamma$ 稠密，惯性 $i$ 在 $V$ 中，于是开子群 $V$ 的每个陪集由某个 $0\le j<f$ 的 $\sigma^j$ 代表。故 $D\le f$，结合 $ef=D>0$ 得 $e=1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean&view=source&end=49#L19)

### L53 IsLocalGalois.exists_ordRat_eq_intCast

取非零元素 $x$ 的开稳定子 $V$。其固定域 $k'$ 包含 $x$，且由假设 $V$ 包含惯性群。L19 给出此扩张的分歧指数为 $1$，所以两边规范化次数相同。在 $k'$ 中，$x$ 可写为单位乘均匀元的某个整数次幂，故其次数为整数。这也是它在 $k$ 上规范化后的次数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalExtension.lean&view=source&end=56#L53)
