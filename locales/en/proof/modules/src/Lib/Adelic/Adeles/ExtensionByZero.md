# Projection onto finitely many places and extension by zero

Let $P$ be a finite set of finite places of a number field $E$. Write $E_P=\prod_{w\in P}E_w$ and let $\mathbb A_{E,f}$ be the ring of finite adeles. Extension by zero at the other places gives a section of the projection onto $P$, which allows us to compare measures on the local product and on the finite adeles. [Restricted product topology on the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean)

### L17 evalPlaces

Define $\operatorname{ev}_P(x)=(x_w)_{w\in P}$. Since the ring operations are componentwise, these coordinate projections together give a ring homomorphism $\mathbb A_{E,f}\to E_P$. [Lean source · Take the product of finitely many coordinate ring homomorphisms](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=17#L15)

### L21 adeleOfLocal

For $y=(y_w)_{w\in P}$, define $j_P(y)$ to equal $y_w$ at places in $P$ and zero elsewhere. The remaining coordinates are all integral, so this family belongs to the restricted product. The componentwise operations show that $j_P$ preserves zero, addition, and multiplication. It sends the identity of $E_P$ to the idempotent supported on $P$. [Lean source · Keep the coordinates in the finite set and extend by zero](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=23#L19)

### L25 continuous_adeleOfLocal

The extension-by-zero map lands in the part of the restricted product where nonintegral coordinates are allowed only in $P$. In its product topology, each component in $P$ is a continuous coordinate map, and each component outside $P$ is constantly zero. Thus the extension-by-zero map is continuous. [Lean source · Continuity of each coordinate on a fixed part of the restricted product](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=27#L25)

### L29 continuous_evalPlaces

For each $w$, evaluation at the place $w$ is continuous. The product of the finitely many evaluations is therefore continuous, which gives continuity of $\operatorname{ev}_P$. [Lean source · Take the product of the continuous projections](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=30#L29)

### L32 evalPlaces_adeleOfLocal

Extend by zero and then project back onto the coordinates in $P$. Each coordinate is the original $y_w$, so $\operatorname{ev}_P\circ j_P=\operatorname{id}_{E_P}$. [Lean source · Recover the original coordinates on the chosen set](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=33#L32)

### L35 adeleOfLocal_evalPlaces

Let $e_P$ have coordinate one at each place in $P$ and zero elsewhere. Projecting onto $P$ and then extending by zero gives $x_w$ on the selected places and zero elsewhere, which is the identity $j_P(\operatorname{ev}_P(x))=e_Px$. [Lean source · Express projection followed by extension as multiplication by the supporting idempotent](/?file=src%2FLib%2FAdelic%2FAdeles%2FExtensionByZero.lean&view=source&end=36#L35)
