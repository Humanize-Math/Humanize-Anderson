import Critical.TangentFlowFrame


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

attribute [local instance] Critical.fourier_separable
variable {A : Ω → ℝ} {K : ℝ} {V : ℝ → Ω → Op} {D D' : ℝ → Ω → I → H}

/-! Bounds at the two *external* frequencies suffice for the marked
source at every internal frequency. Self-adjointness moves the tested
unbounded row to the left when the inserted heat line is on its right. -/

theorem frame_equation (hA : ∀ z, 0 ≤ A z) (hi : Integrable A μ)
    (h : ∀ᶠ u in 𝓝 t, Frame a u K V D D')
    (hd : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 t, ∀ z, ‖D u z i‖ ≤ C*A z ∧ ‖D' u z i‖ ≤ C*A z) :
    Equation μ a t A (ledger a V D) := by
  have hk := h.self_of_nhds.positive
  constructor
  intro i j
  refine ⟨hi,?_,?_⟩
  · let U : ℝ → Random Ω := fun s => (ledger a V D s i j).value
    let F : ℝ → I → Random Ω := fun s l =>
      (ledger a V D s i l).value * (ledger a V D s l j).value
    refine Curve.of_traces (U:=U) (F:=F) (A:=1) (C:=K+K*K)
      (fun z => zero_le_one) (by positivity) ?_
    filter_upwards [h] with u hu
    refine ⟨hu.measured i j,fun l => (hu.measured i l).mul (hu.measured l j),
      fun z => (hu.law z).ordinary.trace i j,?_,?_⟩
    · intro z
      rw [Pi.one_apply,mul_one]
      exact (hu.raw z i j).trans (le_add_of_nonneg_right (by positivity))
    intro l z
    rw [Pi.one_apply,mul_one]
    change ‖entry (V u z) i l * entry (V u z) l j‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hu.raw z i l) (hu.raw z l j) (norm_nonneg _) hk).trans
      (le_add_of_nonneg_left hk)
  obtain ⟨C,hc,h₁⟩ := hd i
  obtain ⟨E,he,h₂⟩ := hd j
  let U : ℝ → Random Ω := fun s => (ledger a V D s i j).tangent
  let F : ℝ → I → Random Ω := fun s l =>
    ((ledger a V D s i l).chain (ledger a V D s l j)).tangent
  refine Curve.of_traces (U:=U) (F:=F) (C:=K*E+(K*C*K+K*(K*E))) hA (by positivity) ?_
  filter_upwards [h,h₁,h₂] with u hu hc' he'
  refine ⟨hu.measuredD i j,fun l =>
    ((hu.measuredD i l).mul (hu.measured l j)).add
      ((hu.measured i l).mul (hu.measuredD l j)),fun z => (hu.law z).trace i j,?_,?_⟩
  · intro z
    refine (hu.right z i j).trans ((mul_le_mul_of_nonneg_left (he' z).1 hk).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hA z)
  intro l z
  change ‖marked a u (V u z) (D u z) i l * entry (V u z) l j +
    entry (V u z) i l * marked a u (V u z) (D u z) l j‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hv := (hu.left z i l).trans (mul_le_mul_of_nonneg_left (hc' z).2 hk)
  have hw := (hu.right z l j).trans (mul_le_mul_of_nonneg_left (he' z).1 hk)
  refine (add_le_add (mul_le_mul hv (hu.raw z l j) (norm_nonneg _)
      (mul_nonneg hk (mul_nonneg hc (hA z))))
    (mul_le_mul (hu.raw z i l) hw (norm_nonneg _) hk)).trans ?_
  rw [add_mul (K*E),add_mul (K*C*K),mul_right_comm (K*C) K (A z)]
  simp only [mul_assoc]
  exact le_add_of_nonneg_left (mul_nonneg hk (mul_nonneg he (hA z)))


end Critical.Tangent.Cubic
