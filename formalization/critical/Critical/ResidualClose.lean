import Critical.ResidualApart

/-! Uniform centered error in the initial window. The hypotheses
on the nonlocal part need only a polynomial prefactor in the
logarithmic scale. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsCloseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsCloseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {φ W i y} {V J : ℝ}

theorem centered_window (hd : 0 < D) (hk : 0 < κ) (C : ℝ) (n : ℕ)
    (hv : 0 ≤ V) (hj : 0 ≤ J) (hδ : 0 < δ) :
    ∀ᶠ S in atTop, ∀ {i : Cutoff} {y : Contact Ω δ} {γ c w m d E : ℝ}
      {j : ℕ} {T : Ω → Tape j},
      1 ≤ S*γ^2 → 0 < γ^2 → γ^2 ≤ 64/S → 1 ≤ y.S^2/i.ε^4 →
      y.S^2/i.ε^4 ≤ S^(1/8:ℝ) → 1 ≤ m → m ≤ S → 0 < d → d ≤ 1/100 →
      0 < w → w ≤ 1 → y.S=w^2 → 0 ≤ E → E ≤ C*S^n →
      Controlled φ W i y γ c (amplitudeSq i y.S γ) V J →
      SeparateTape P T (D*w) → Local P T (value φ W i y γ c) w E D κ →
      (∫ z, ‖centeredRead P (probeValue (remainder φ W i y γ c) 0) z‖^2 ∂μ) <
        γ^2*(γ^2*m^(-d)/16384)^2 := by
  have hb := coefficient_one hv hj hδ
  filter_upwards [distant C D n hk,final_rate (coefficient V J δ) κ] with S hf hn
  intro i y γ c w m d E j T hs hg hu ha hx hm hm' hd₀ hd₁ hw hw' ht he he' h hs' hl
  obtain ⟨hl',he''⟩ := hf hs ha hb he'
  obtain ⟨b⟩ := Seed.cover hw
  have hh := h.separated hw ht hw' hd he hk hs' hl b
  rw [show amplitudeSq i y.S γ = γ^2*(y.S^2/i.ε^4) by unfold amplitudeSq;ring] at hh
  exact (hh.total hl' he'' (site_sum φ W i y γ c b)).trans_lt (hn hg hu ha hx hm hm' hd₀ hd₁)

end Residual

end Critical.Trajectory.FirstContact.Outer
