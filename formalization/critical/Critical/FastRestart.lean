import Critical.FastInverse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

variable {A : ℝ → Hamiltonian} {R S : ℝ → Op} {U V P Q : Op} {t : ℝ}

/-- The tangent in the physical parameter at a second fixed gauge
is determined by that at the first gauge.  No differentiability of
the unbounded principal part is needed here. -/
theorem restart_tangent
    (h : ∀ᶠ u in 𝓝 t, IsDomainInverse (addBounded (A u) U) (R u))
    (h' : ∀ᶠ u in 𝓝 t, IsDomainInverse (addBounded (A u) V) (S u))
    (hp : HasDerivAt R P t) :
    HasDerivAt S ((1-S t*(V-U))*P*(1-(V-U)*S t)) t := by
  have he : ∀ᶠ u in 𝓝 t, effectivePotential (V-U) (-R u) = -S u := by
    filter_upwards [h,h'] with u hu hv
    exact response_relation (resolvent_sub hu hv) (by rw [neg_sub]; exact resolvent_sub hv hu)
  have hc : S t - R t = S t * (-(V-U)) * R t := by
    rw [neg_sub]
    exact resolvent_sub h'.self_of_nhds h.self_of_nhds
  obtain ⟨b,hb⟩ := resolvent_unit (resolvent_sub h.self_of_nhds h'.self_of_nhds) hc
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) b
  rw [hb] at hi
  have hS := (((hi.comp_hasDerivAt t
    ((hp.neg.mul_const (V-U)).const_sub 1)).mul hp.neg).neg).congr_of_eventuallyEq
    (f₁ := S) (he.mono fun u hu => by simpa only [neg_neg] using congrArg Neg.neg hu.symm)
  obtain ⟨Q,hq⟩ : ∃ Q, HasDerivAt S Q t := ⟨_,hS⟩
  have eq := (hp.sub hq).unique (((hp.mul_const (V-U)).mul hq).congr_of_eventuallyEq
    (f₁ := fun u => R u - S u) (by
      filter_upwards [h,h'] with u hu hv
      exact resolvent_sub hu hv))
  exact restart_algebra hc eq ▸ hq

theorem restart_at
    (h : ∀ᶠ u in 𝓝 t, IsDomainInverse (addBounded (A u) U) (R u))
    (h' : ∀ᶠ u in 𝓝 t, IsDomainInverse (addBounded (A u) V) (S u))
    (hp : HasDerivAt R P t) (hq : HasDerivAt S Q t) :
    Q = (1-S t*(V-U))*P*(1-(V-U)*S t) :=
  hq.unique (restart_tangent h h' hp)

end Critical.LinearFlow.Meter

