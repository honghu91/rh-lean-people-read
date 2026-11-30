# Frobenius 对单位根的作用

### L11 isUniformiser_ell

在 $\mathbb Q_\ell$ 上，$\ell$ 的范数是 $\ell^{-1}$。由 $\ell$-进范数的离散性，$|x|_\ell<1$ 当且仅当 $|x|_\ell\le\ell^{-1}$。局部代数闭包的赋值限制到 $\mathbb Q_\ell$ 后给出同一比较，因此满足以 $\ell$ 为均匀元的定义。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean&view=source&end=12#L11)

### L14 valuation_natCast_eq_one

自然数 $M$ 在 $\ell$-进整数环中，故赋值至多为 $1$。代数闭包上的范数延伸 $\ell$-进范数，而 $\ell\nmid M$ 意味着 $M$ 的 $\ell$-进范数是 $1$，故其在扩张上的赋值也为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean&view=source&end=15#L14)

### L17 apply_eq_pow_of_isFrob

设 $\varphi$ 为在剩余域上诱导 $q$ 次幂的算术 Frobenius。由 $\ell\nmid M$ 得 $M\ne0$，再由 L14 得 $M$ 的赋值为 $1$。对 $\varphi$ 使用 `IsFrob.cycCharMod_eq`，得其模 $M$ 圆分特征为 $q$。圆分特征的作用公式遂给每个 $z^M=1$ 的 $z$ 满足 $\varphi(z)=z^q$。 [Frobenius 的模圆分特征](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l74-isfrobcyccharmod_eq) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean&view=source&end=18#L17)

### L20 exists_apply_eq_pow

设 $\ell\nmid M$ 且 $z^M=1$。由 `IsLocalGalois.frobenius_spec` 取算术 Frobenius $\varphi$，$\varphi^n i$（$i$ 在惯性群中）在绝对 Galois 群内稠密。因剩余域有 $\ell$ 个元素，$\varphi^ni$ 在剩余域上施行 $\ell^n$ 次幂，故由 L17 有 $(\varphi^n i)(z)=z^{\ell^n}$。作用在固定代数元素 $z$ 的轨道映射局部常值，故使其取值属于 $\{z^{\ell^n}:n\in\mathbb N\}$ 的群元素构成闭集。该闭集包含上述稠密集，遂为整个群。 [Frobenius 的幂与惯性生成稠密集](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean#l81-islocalgaloisfrobenius_spec) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean&view=source&end=23#L20)
