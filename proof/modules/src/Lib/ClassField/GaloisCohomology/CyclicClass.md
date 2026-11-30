# 有理数模整数与循环上同调类

### L12 QZ

取有理数加法群除以周期 $1$ 所生成的整数子群。群运算由有理数加法下降。群可除，因为对任意非零整数 $m$ 和由 $r$ 代表的类，$r/m$ 的类的 $m$ 倍为原来的类。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source#L12)

### L14 类型类实例 L14

在 $\mathbb Q/\mathbb Z$ 上取离散拓扑，即所有子集都开。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source#L14)

### L16 类型类实例 L16

L14 直接将拓扑取为离散拓扑，所以 `DiscreteTopology` 的等式由自反性成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source#L16)

### L19 QZ.mk

取商投影 $r\mapsto r+\mathbb Z$。因为两有理数的类相加等于它们的和的类，得到加法同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source#L19)

### L25 QZ.fracRep

利用周期 $1$ 的商与 $[0,1)$ 的代表元等价，取相应有理数作为 `fracRep`。每个类有唯一这样的代表：一个代表 $r$ 减掉 $\lfloor r\rfloor$ 后落入该区间，而该区间内两数之差若为整数就只能为零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source#L25)

### L29 QZ.carry

取两个标准代表之和的下取整。因为每个代表都在 $[0,1)$，和在 $[0,2)$，所以下取整为 $0$ 或 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source#L29)

### L31 QZ.mk_fracRep

L25 的标准代表就是在原类中选取的元素。将其送回商群得到原类，这是该代表元等价的一个逆向等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source#L31)

### L33 QZ.fracRep_mk

小数部分 $r-\lfloor r\rfloor$ 属于 $[0,1)$，且与 $r$ 相差整数。由该区间代表元的唯一性，它就是 $r$ 的类的标准代表。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source#L33)

### L35 QZ.cast_carry

令 $s$ 为两个标准代表之和。由 L31，$s$ 的类等于 $a+b$。用 L33 得 $s-\lfloor s\rfloor=\mathrm{fracRep}(a+b)$，移项便得进位的有理数表示。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source&end=36#L35)

### L38 QZChar

在 $\mathbb Q/\mathbb Z$ 取平凡作用，则连续一次余循环等式就是 $f(gh)=f(g)+f(h)$。所以该记号表示取值于离散 $\mathbb Q/\mathbb Z$ 的连续加法特征群。 [连续一余循环的定义](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l21-z1) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source#L38)

### L44 cyclicClass

对连续特征 $\chi$，取其标准代表函数 $r_\chi(g)\in[0,1)$。由 L35，
$c_\chi(g,h)=r_\chi(g)+r_\chi(h)-r_\chi(gh)$ 是整数，等于 $\chi(g),\chi(h)$ 的进位。它满足

$$
c_\chi(h,k)-c_\chi(gh,k)+c_\chi(g,hk)-c_\chi(g,h)=0
$$

因为代入代表函数后每项相消。若 $w$ 是不变向量，$\rho(g)w=w$，故 $c_\chi(g,h)w$ 满足带 $\rho$ 的二余循环等式。该函数连续，因为进位是离散特征值的函数。就 $w$ 而言逐点线性，故所得类对 $w$ 可加。

给定 $\chi,\psi$，令 $b(g)=\mathrm{carry}(\chi(g),\psi(g))$。由 L35，$r_{\chi+\psi}=r_\chi+r_\psi-b$，故 $c_{\chi+\psi}-c_\chi-c_\psi$ 等于 $b(gh)-b(g)-b(h)$。乘以 $w$ 后，这是连续一上链 $g\mapsto-b(g)w$ 的上边界，仍用 $w$ 不变。因此在 $H^2$ 中三项之差为零，给出对特征的可加性。零特征和零向量显然给零类，于是得到所求的双加法映射。 [进位的恒等式](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean#l35-qzcast_carry) · [由连续一上链得到上边界](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FContinuousCocycles.lean#l35-b2) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicClass.lean&view=source&end=49#L44)
