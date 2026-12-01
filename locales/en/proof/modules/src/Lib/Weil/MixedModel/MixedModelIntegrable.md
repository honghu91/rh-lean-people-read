# Continuity and integrability of mixed-model coefficients

The mixed coefficients use a quotient average along the hyperbolic frame. [Construction of the zero term](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l535-spacesplittingexists_zeroterm) · [Sum estimate for rational mixed coefficients](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le)

### L15 Space.Splitting.continuous_mixedTerm

To obtain the mixed coefficient $f[x]$, first apply Heisenberg translation by $l x$ and then the bounded zero-term operator. The parameter map to $l x$, the Heisenberg action and the zero-term operator are continuous. Thus $x\mapsto f[x]$ is continuous. [Lean source · Composing the Heisenberg translation with the zero-term operator](/?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean&view=source&end=16#L15)

### L20 Space.Splitting.integrable_mixedTerm

Unfold the adelic integral of $\|f[x]\|$ into the integral of its periodized sum on the additive quotient $\mathbb A_E^p/E^p$. At fixed $x$, the mixed-model action gives

$$
\sum_{\xi\in E^p}\|f[x+\xi]\|
=\sum_{\xi\in E^p}\|(\varrho(lx)f)[\xi]\|
\le M\|\varrho(lx)f\|=M\|f\|.
$$

The intermediate inequality is the uniform sum bound for the rational mixed coefficients. The last equality uses invariance of the datum norm under Heisenberg translation. The additive quotient has finite measure, so the adelic integral of the norm is finite. Together with continuity this gives Bochner integrability of the vector-valued function. [Unfolding an orbit integral](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l91-lintegral_orbitmeasure_lintegral) · [Sum bound for the mixed coefficients of the zero term](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean#l592-spacesplittingtsum_enorm_mixedterm_le) · [Lean source · Integrate the uniform lattice-sum bound over the additive quotient](/?file=src%2FLib%2FWeil%2FMixedModel%2FMixedModelIntegrable.lean&view=source&end=25#L18)
