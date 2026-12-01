# Galois 格、Tate 对偶及模幂配对

### L19 Lift.GalLattice

一个格带有有限自由 $O$ 模结构、与它相容的 $\mathbb Z_p$ 模结构，以及在该模上的 $O$ 线性群表示 $\rho$。加法、模结构、标量塔和有限自由性都随格一并给定。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source&end=24#L19)

### L31 Lift.类型类实例 L31

把格用作类型时取其底模 `Carrier`，其结构由格的字段提供。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source#L31)

### L37 Lift.GalLattice.tateDual

对偶格取 $\operatorname{Hom}_O(L,O(1))$，其中 $O(1)$ 是 $O$ 上乘圆分特征的一维作用。群元素在 Hom 上按 $(g\lambda)(x)=\chi(g)\lambda(g^{-1}x)$ 作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source#L37)

### L41 Lift.InClass

第一个条件要求沿 $\operatorname{nearOne}(\Gamma)\sqcup F$ 固定的周期张成。沿这个上确界最终成立等价于沿两滤子都最终成立。第二个条件要求每个嵌入 $g$ 处重数非零的权 $u$ 落在 $U(g)$。第三个条件要求，若 $K(s,Q)$ 且 $(j(s),0)$ 是 Weil 对，则表示潜在晶体，且在线性 Frobenius 处计算 $Q$ 得到零算子。 [周期张成条件的定义](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l46-isadmissible) · [线性 Frobenius 的消去条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l113-iskilledby) · [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source&end=42#L41)

### L44 Lift.InClass.isPotCrys

有 $\operatorname{nearOne}(\Gamma)\le\operatorname{nearOne}(\Gamma)\sqcup F$，故 `IsAdmissible.mono` 将第一个条件沿滤子限制到 `nearOne`，这就是潜在晶性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source#L44)

### L47 Lift.GalLattice.tensor

取 $Y\otimes_O L$，在纯张量上用 $g(y\otimes l)=(gy)\otimes(gl)$。其有限自由性由两个格的有限自由性及张量积基给出。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source#L47)

### L51 Lift.Pairing

配对资料记录自然数 $m$、$O$ 线性形式 $\psi:Y\otimes_O L\to O(1)$、$\mathbb Z_p$ 线性泛函 $f:O\to\mathbb Z_p$，以及取值在该 Tate 对偶中的晶余循环 $c$。相容条件为每个 $g$ 都有 $p^m c(g)=g\psi-\psi$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source&end=53#L51)

### L59 Lift.Pairing.modPairing

将 $\psi$ 在纯张量上柯里化，并把两个输入都限制为 $\mathbb Z_p$ 标量。再对值施以 $f$ 及模 $p^m$ 商映射，得到双线性配对 $b(y,l)=f(\psi(y\otimes l))\bmod p^m$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source&end=60#L59)

### L64 Lift.Pairing.CupBounds

对 $(g,h)$ 计算 $b(a(g),\rho_L(g)c(h))$，然后以 `zmodPowToUnits` 将值送入写成加法的 $\overline{\mathbb Q}_p^\times$。所要求的是这个函数属于 `B2`，即等于一个连续一上链的二余边界，群作用经 $j$ 给定。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source&end=65#L64)

### L72 Lift.cupOrthogonal

取所有函数 $c:\Gamma\to L$，要求对每个满足 $\mathcal Q(Y)$ 的格 $Y$、每个配对 $P$ 和每个晶余循环 $a$，对应杯积都属于 `B2`。零函数给零余边界。对 $c$ 的加法由配对的加法性和 `B2` 的加法封闭性处理。对 $o\in O$，$L$ 的作用为 $O$ 线性，且配对在取 $\mathbb Z_p$ 值前由 $O$ 上的张量积给出，故 $b(a(g),g(oc(h)))=b(oa(g),gc(h))$。将假设用于晶余循环 $oa$ 即可。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source&end=75#L72)

### L77 Lift.类型类实例 L77

用 `Module.Free.trans` 沿 $\mathbb Z_p\to O$ 限制标量。$L$ 在 $O$ 上自由，$O$ 在 $\mathbb Z_p$ 上自由，所以 $L$ 在 $\mathbb Z_p$ 上自由。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source#L77)

### L81 Lift.Pairing.thirdPairing

在 $(Y\otimes_O L)^\vee(1)\times O$ 上将 $(\lambda,o)$ 送到 $p^m\lambda+o\psi$，随后可在 $t\in Y\otimes_O L$ 上求值。前项用标量倍乘，后项用以 $\psi$ 为生成元的线性映射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source#L81)

### L86 Lift.Pairing.thirdPairing_equivariant

扩张表示把 $(\lambda,o)$ 送到 $(g\lambda+o c(g),o)$。应用配对后，形式为 $p^m g\lambda+o p^m c(g)+o\psi$。代入 $p^m c(g)=g\psi-\psi$，得到 $g(p^m\lambda+o\psi)$。用 Tate 对偶作用在 $gt$ 上求值，便将原配对值乘上 $\chi(g)$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source&end=88#L86)

### L90 Lift.Pairing.modPairing_rho

在 L86 取 $x=(0,1)$、$t=y\otimes l$，并施以 $f$ 后模掉 $p^m$。左边来自扩张项的 $p^m c(g)$ 被消去。$f$ 与商映射都和 $\mathbb Z_p$ 标量作用相容，故仍有因子 $\chi(g)$，得到所述配对等式。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source&end=92#L90)

### L97 Lift.类型类实例 L97

$L$ 在 $O$ 上有限生成，$O$ 在 $\mathbb Z_p$ 上有限生成。用 `Module.Finite.trans` 传递有限生成性，给出 $L$ 的 $\mathbb Z_p$ 有限模结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FHerr%2FGaloisLattices.lean&view=source#L97)
