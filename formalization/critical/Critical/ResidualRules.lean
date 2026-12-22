import Critical.ResidualResponse

/-! Quadratic units for sums, products and deterministic images. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseRulesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseRulesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {V : Ω → H}

theorem Fourth.second (h : Fourth P U A) : Stay.Second μ U A := by
  have hc : Modulation.Energy P (fun _ => 1) 1 :=
    ⟨zero_le_one,fun _ => zero_le_one,measurable_const,integrable_const _,by simp⟩
  have hh := hc.cross h
  simp only [one_mul] at hh
  exact ⟨hh.1,hh.2⟩

theorem Fourth.image (h : Fourth P U A) (hm : Measurable V) (_hb : 0 ≤ B)
    (hu : ∀ z, ‖V z‖ ≤ B*‖U z‖) : Fourth P V (B^2*A) := by
  refine fourth_of (Modulation.Energy.scale h (sq_nonneg B)) hm ?_ le_rfl
  intro z
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu z) _

theorem Fourth.combine (h : Fourth P U A) (h' : Fourth P V B) {Z : Ω → H}
    (hm : Measurable Z) (hz : ∀ z, ‖Z z‖ ≤ ‖U z‖+‖V z‖) : Fourth P Z (2*(A+B)) := by
  refine fourth_of ((Modulation.Energy.add h h').scale (by norm_num : (0:ℝ) ≤ 2)) hm ?_ le_rfl
  intro z
  exact (pow_le_pow_left₀ (norm_nonneg _) (hz z) 2).trans (by
    linarith only [sq_nonneg (‖U z‖-‖V z‖)])

theorem Fourth.price (h : Fourth P U A) (hc : A ≤ B) : Fourth P U B :=
  ⟨h.pos.trans hc,h.nn,h.meas,h.int,h.bound.trans (pow_le_pow_left₀ h.pos hc 2)⟩

theorem Fourth.product (h : Fourth P U A) (h' : Fourth P V B)
    (hm : Measurable X) (hx : ∀ z, ‖X z‖ ≤ ‖U z‖*‖V z‖) :
    Integrable (fun z => ‖X z‖^2) μ ∧ (∫ z, ‖X z‖^2 ∂μ) ≤ A*B := by
  have hz (z) : ‖X z‖^2 ≤ ‖U z‖^2 * ‖V z‖^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx z) _
  obtain ⟨hi,hb⟩ := Modulation.Energy.cross h h'
  have hu : Integrable (fun z => ‖X z‖^2) μ := by
    refine hi.mono' (hm.norm.pow_const _).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz z
  exact ⟨hu,(integral_mono hu hi hz).trans hb⟩

end Residual

end Critical.Trajectory.FirstContact.Outer
