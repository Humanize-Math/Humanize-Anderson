import Critical.ResidualPair

/-! Local second moment estimate of the full remainder with
arbitrary L² probes. In particular probes may be restricted to
two different cells. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance rsValueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance rsValueTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


def valuePrice (V J δ : ℝ) := 2*(1+V)+J*V+δ⁻¹*gapPrice V J

structure RMS (P : ProbabilityMeasure Ω) (X : Ω → ℂ) (A : ℝ) : Prop where
  meas : Measurable X
  energy : Modulation.Energy P (fun z => ‖X z‖) A

theorem second_of {F : Ω → ℝ} (h : Modulation.Energy P F A)
    (hx : Measurable X) (hu : ∀ z, t*‖X z‖ ≤ F z) (ht : 0 < t) (ha : A ≤ t*B) :
    RMS P X B := by
  have hh (z) : ‖X z‖^2 ≤ (t⁻¹)^2*F z^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((le_inv_mul_iff₀ ht).mpr (hu z)) 2
  have hs := h.int.const_mul (t⁻¹^2)
  have hi : Integrable (fun z => ‖X z‖^2) μ := by
    refine hs.mono' (hx.norm.pow_const _).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hh z
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_right (h.pos.trans ha) ht
  refine ⟨hx,hb,fun _ => norm_nonneg _,hx.norm,hi,(integral_mono hi hs hh).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr ht.le) h.pos) ((inv_mul_le_iff₀ ht).mpr ha) _

variable {φ W i y} {V J : ℝ}

theorem Controlled.value_second (h : Controlled φ W i y γ c A V J) (f g : H) :
    RMS P (value φ W i y γ c f g)
      (valuePrice V J δ*A^2*‖f‖*‖g‖/y.S) := by
  have hv := h.cost
  have ha := h.pos
  have hc : 0 ≤ gapPrice V J := by unfold gapPrice;positivity
  have h₁ := energy_pair (h.toFree.trial f) (h.extra g)
    (show 0 ≤ 2*(1+V)*A^2*‖f‖*‖g‖ by positivity) (by
      have hh := le_self_pow₀ (by linarith only [hv] : 1 ≤ 2*(1+V)) (by decide : (2:ℕ) ≠ 0)
      have hz := mul_le_mul_of_nonneg_right hh (show 0 ≤ A^4*‖f‖^2*‖g‖^2 by positivity)
      linarith only [hz])
  have h₂ := energy_pair (h.toFree.first f) (h.toFree.first g)
    (show 0 ≤ V*A*‖f‖*‖g‖ by positivity) (by exact le_of_eq (by ring))
  have h₃ := energy_pair (h.defect f) (h.defect g)
    (show 0 ≤ gapPrice V J*A^2*‖f‖*‖g‖ by positivity) (by exact le_of_eq (by ring))
  have hm := (h₁.add (h₂.scale (mul_nonneg h.nn ha))).add (h₃.scale (inv_nonneg.mpr y.pos.le))
  refine second_of hm (value_meas φ W i y γ c f g) (value_bound φ W i y h.mass f g) y.positive ?_
  rw [mul_div_cancel₀ _ y.positive.ne']
  exact le_of_eq (by unfold valuePrice;ring)

end Residual

end Critical.Trajectory.FirstContact.Outer
