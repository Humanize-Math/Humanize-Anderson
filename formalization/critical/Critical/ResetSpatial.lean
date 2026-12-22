import Critical.ResetHeat
import Critical.ResetCells

/-! The spatial power bound may fail on a measurable exceptional
set. On that set use only the global Hilbert space norm. The bound
is a measurable majorant, so no measurability of a choice of exceptional
pointwise representatives of the L² solutions is needed. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 420000
local notation "ν" => (volume : Measure UnitTorus)

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {n : ℕ} {u : Z → UnitTorusL2} {C K D p A σ ε : ℝ} {hσ : 0 < σ}
  {Φ : UnitTorusOperator}

structure Spatial (μ : Measure Z) (u : Z → UnitTorusL2) (C K D : ℝ) : Prop where
  bound : ∀ z, ‖u z‖ ≤ C
  high : ∃ E : Set Z, MeasurableSet E ∧ μ.real E ≤ D ∧
    ∀ z ∉ E, Integrable (fun x => ‖u z x‖^16) ν ∧ (∫ x, ‖u z x‖^16 ∂ν) ≤ K

theorem Spatial.cell (h : Spatial μ u C K D) (b : CellsData Z n)
    (hc : Screen.CutHeat σ hσ Φ ε)
    (hb : (∫ z, weight (b.m z) ∂μ) ≤ p) (hA : 0 < A) (hk : 0 ≤ K) :
    ∃ F : Z → ℝ, Integrable F μ ∧ (∀ z,
      (⟪Φ (u z),Screen.multiplication (b.m z) (Φ (u z))⟫_ℂ).re ≤ F z) ∧
      (∫ z, F z ∂μ) ≤ 2*A*p + 2*(K/A^7) + C^2*D := by
  obtain ⟨E,he,hp,hh⟩ := h.high
  let F : Z → ℝ := fun z => 2*A*weight (b.m z) + 2*(K/A^7)
  let G : Z → ℝ := E.indicator (fun _ => C^2)
  have hi : Integrable (fun z => 2*A*weight (b.m z)) μ :=
    (weight_integrable b).const_mul _
  have hf : Integrable F μ := hi.add (integrable_const _)
  have hg : Integrable G μ := (integrable_const _).indicator he
  refine ⟨fun z => F z + G z,hf.add hg,?_,?_⟩
  · intro z
    by_cases hz : z ∈ E
    · have hF : 0 ≤ F z := add_nonneg
        (mul_nonneg (by positivity) (weight_range (b.range z)).1) (by positivity)
      refine le_trans ?_ (le_add_of_nonneg_left hF)
      unfold G
      rw [indicator_of_mem hz]
      refine ((Screen.multiplication_mask (b.m z) (b.range z)).upper _).trans
        (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      exact (Φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hc.contract).trans
        (h.bound z))
    change _ ≤ F z + G z
    unfold G
    rw [indicator_of_not_mem hz,add_zero]
    obtain ⟨hi,hk'⟩ := hh z hz
    refine (masked hc _ (b.range z) (u z) hA hi).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hk' (by positivity)) (by positivity)
  rw [integral_add hf hg]
  unfold F G
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const,
    show μ.real univ = 1 by simp,one_smul,integral_indicator he,setIntegral_const,smul_eq_mul,mul_comm _ (C^2)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl)
    (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

end Critical.Shield.Reset
