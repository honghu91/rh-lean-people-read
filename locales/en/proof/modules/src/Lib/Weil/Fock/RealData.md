# Inner products and theta values for the archimedean integrated action

Write $I(v,f)$ for the integrated action of the real Heisenberg representation against the Fock vector $v$ on adelic data $f$. Set $P^\infty f=I(e_\infty,f)$, where $e_\infty$ is the archimedean vacuum. [Proof · The integrated action and the vacuum projection](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l136-spaceintegrated)

### L12 Space.dataInner_integrated

Fix $f,f'$ and regard $\langle I(v,f),I(w,f')\rangle$ as a sesquilinear form in $(v,w)$. By $I(\varrho_\infty(y)v,f)=\varrho(\operatorname{realVec}y)I(v,f)$, translating $v,w$ together applies the same isometry in both arguments of the adelic inner product. The form is therefore invariant.

Apply the theorem on invariant forms in the vacuum model, using a Dirac measure on a one-point space as the auxiliary measure. The form is the inner product of the real model times the value of the form with the vacuum in both arguments. This gives the following identity.

$$
\langle I(v,f),I(w,f')\rangle
=\langle v,w\rangle_\infty\langle P^\infty f,P^\infty f'\rangle .
$$

[Proof · Uniqueness of the invariant Heisenberg integral form](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l229-heisenbergisvacuumintegral_form_eq_mul_modelinner) · [Lean source · Apply the invariant-form theorem and compute the vacuum constant](/?file=src%2FLib%2FWeil%2FFock%2FRealData.lean&view=source&end=16#L10)

### L20 Space.theta_integrated

Expand the vector-valued integral $I(v,f)$. The continuous linear functional $\theta$ commutes with integration. Identify $\theta(\varrho(\operatorname{realVec}y)f)$ in the integrand with $\widetilde f(\operatorname{realVec}y)$ to obtain the following expression.

$$
\theta(I(v,f))
=\int c_v(y)\widetilde f(\operatorname{realVec}y)\,d\mu_\infty(y).
$$

[Proof · Continuous linear maps commute with the integrated action](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l182-heisenbergrepmap_integrated_eq_integral) · [Lean source · Move the theta functional inside the integral](/?file=src%2FLib%2FWeil%2FFock%2FRealData.lean&view=source&end=21#L18)
