# 分裂位与避开有限个共轭位

### L13 IsSplitPrimeToDisc.star_ne

设 $w$ 下方的虚二次子域位点分裂且避开判别式。若 $w$ 被共轭固定，则其下方的二次域位点也因 `below_star` 被共轭固定。但该下方位点分裂，按 `star_ne_and_prime_norm` 与其共轭不同，矛盾。因此 $w$ 分裂。 [共轭与降位交换](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l101-below_star) · [二次域位点的分裂与素数范数](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l31-issplitprimetodiscstar_ne_and_prime_norm) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FSplitPlaceCount.lean&view=source&end=14#L13)

### L16 eventually_notMem_star_notMem

$S$ 有限，共轭映像也有限。由于 $\ell\ne0$，含其像的素理想对应的有限位同样只有有限多个。其并的补集正是所列三个条件共同成立的余有限集。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FSplitPlaceCount.lean&view=source&end=18#L16)

### L22 IsSplitPrimeToDisc.exists_place_above_ne

设 $E$ 为含所选虚二次域的稳定无分歧 CM 数域，$u$ 是该二次域中满足分裂并避开判别式条件的位点。反设 $u$ 上方的位点全在 $\{a,\bar a,b,\bar b\}$ 中。$u$ 的剩余域阶为素数 $q$，且在二次域中，它与其共轭是 $q$ 上方的两个位点。由于允许的四点集在共轭下稳定，$E$ 中 $q$ 上方的一切位点都落在该集合中。这也意味着 $E$ 的任意子域中 $q$ 上方至多有四个位点，因为每个这样的位点都可提升到 $E$。

由 $\mathrm{StablyUnram}$，$E$ 含有一个本原 $5040$ 次单位根，因而含有 $m=80,63$ 的分圆子域。若 $q\nmid m$，则 $q$ 在对应分圆子域中不分歧，剩余次数为 $q$ 在 $(\mathbb Z/m\mathbb Z)^\times$ 中的阶。分解 $80=16\cdot5$。奇数 $j$ 满足 $j^2\equiv1\pmod8$，故 $j^4\equiv1\pmod{16}$，而模 $5$ 的单位群阶为 $4$，所以模 $80$ 的单位指数整除 $4$。分解 $63=9\cdot7$，两因子的单位群阶均为 $6$，所以模 $63$ 的单位指数整除 $6$。于是扩张次数等于各位的剩余次数之和，至多为 $4\cdot4$ 或 $4\cdot6$。但次数分别是 $\varphi(80)=32$、$\varphi(63)=36$，都超过相应上界。故 $q$ 必须同时整除 $80$ 和 $63$，与互素矛盾。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FSplitPlaceCount.lean&view=source&end=37#L22)
