import Critical.AnnulusEvenSums
import Critical.ModulationVector

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 230000

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
variable {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] {P : ProbabilityMeasure Ω}
  {m : Measure Γ} [IsFiniteMeasure m] {B A : ℝ} {F : Γ → Ω → ℂ}
local notation "μ₀" => (P : Measure Ω)

theorem slice_power {n : ℕ} (hn : n ≠ 0)
    (hm : Measurable (Function.uncurry F)) (_ha : 0 ≤ A)
    (hh : ∀ᵐ x ∂m, Bound μ₀ n (F x) A) :
    Integrable (fun z => ∫ x, ‖F x z‖^n ∂m) μ₀ ∧
    (∫ z, (∫ x, ‖F x z‖^n ∂m) ∂μ₀) ≤ m.real univ*A^n := by
  let G := fun p : Γ × Ω => ‖F p.1 p.2‖^n
  have he : AEStronglyMeasurable G (m.prod μ₀) :=
    (hm.norm.pow_const n).aestronglyMeasurable
  have hi : Integrable G (m.prod μ₀) := by
    refine (integrable_prod_iff he).mpr ⟨?_,?_⟩
    · filter_upwards [hh] with x hx
      exact hx.mem.integrable_norm_pow hn
    refine (integrable_const (A^n)).mono' he.norm.integral_prod_right' ?_
    filter_upwards [hh] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [G,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hx.moment hn
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ z, (∫ x, G (x,z) ∂m) ∂μ₀) ≤ _
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  refine le_trans (integral_mono_ae hi.integral_prod_left (integrable_const (A^n)) ?_) ?_
  · filter_upwards [hh] with x hx
    exact hx.moment hn
  rw [integral_const,smul_eq_mul]

theorem slice_energy (hm : Measurable (Function.uncurry F)) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : m.real univ ≤ B^2)
    (hh : ∀ᵐ x ∂m, Bound μ₀ 2 (F x) A) :
    Energy P (fun z => Real.sqrt (∫ x, ‖F x z‖^2 ∂m)) (B*A) := by
  obtain ⟨hi,he⟩ := slice_power (by decide : (2:ℕ) ≠ 0) hm ha hh
  have hs (z) := Real.sq_sqrt (integral_nonneg (μ:=m) (fun x => sq_nonneg ‖F x z‖))
  refine ⟨by positivity,fun _ => Real.sqrt_nonneg _,
    (hm.norm.pow_const 2).stronglyMeasurable.integral_prod_left'.measurable.sqrt,?_,?_⟩
  · simp_rw [hs]
    exact hi
  simp_rw [hs]
  rw [mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

end Critical.LinearFlow.Meter
