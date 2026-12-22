import Critical.ResidualNear

/-! Spatial decay and compact replacement for the complete
Born polynomial, including the two mass counterterms. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsBornFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsBornTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}


variable {φ W i y}

theorem Controlled.born_local (h : Controlled φ W i y γ c A V J) (hw : 0 < w)
    (ht : y.S=w^2) (hc : 0 ≤ C) (hK : Rapid (y.a.shortGreen y.s) w C κ)
    (hm : Measurable T₀) (he : ∀ z, T₀ z 0 = φ.sample W i.ε z) :
    Local P T₀ (bornPair φ W i y γ c) w (2560*C*charge V J) 4 κ := by
  constructor
  · intro x x' f g R hf hg hr hx
    exact h.budget_pair hw ht hf hg hc (born_meas φ W i y γ c f g)
      (born_far_point φ W i y hK hw ht hc hf hg hr hx γ c)
  intro x x' f g R hf hg hr hx
  let F : Tape j → ℂ := proxy (y.a.shortGreen y.s) γ c f g
  have hh : Measurable F := proxy_meas _ _ _ _ _
  have hn : Measurable (patched T₀ x R F) := hh.comp ((measurable_splice _ _ _).comp hm)
  refine ⟨F,hh,h.budget_pair hw ht hf hg hc ((born_meas φ W i y γ c f g).sub hn) ?_⟩
  intro z
  exact born_near_point φ W i y hK hw ht hc hf hg hr hx γ c z (he z)

end Residual

end Critical.Trajectory.FirstContact.Outer
