import Critical.OriginEnvelope

/-! Two labels determine the full pairing on its support even
when taking the difference of two cutoff spectra. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 290000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i j : Cutoff}
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q : ℝ}
open Ward
open Wick


namespace Wick
local notation "Freq" => (Fin 4 → ℤ)
variable {Y : Type*} {s : Finset Y} {h L M D : ℝ} {w : Freq → ℝ}


theorem supported {f : Y → ℂ} (hw : Summable w) (hp : ∀ k, 0 ≤ w k)
    (a c : Y → Freq) (hd : 0 < D) (h : ∀ v, ‖f v‖ ≤ D * (w (a v)*w (c v)))
    (hi : ∀ p q, f p ≠ 0 → f q ≠ 0 → a p = a q → c p = c q → p = q) :
    Cost s f (D*(∑' k, w k)^2) := by
  let g (v : Y) := f v / (D : ℂ)
  have he (v : Y) : ‖g v‖ = ‖f v‖/D := by
    unfold g; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le]
  have hb : Cost s g ((∑' k,w k)^2) := by
    refine support_bound hw hp a c ?_ ?_
    · intro v
      rw [he,div_le_iff₀ hd,mul_comm]
      exact h v
    intro p q hp' hq'
    exact hi p q (fun h => hp' (by unfold g; rw [h,zero_div])) (fun h => hq' (by unfold g; rw [h,zero_div]))
  unfold Cost at hb ⊢
  simp only [he,← Finset.sum_div] at hb
  rw [mul_comm D]
  exact (div_le_iff₀ hd).mp hb

theorem product_step {A B C a b c : ℂ} {X Y : ℝ} (hM : 1 ≤ M)
    (ha : ‖A-a‖ ≤ |h| *X) (hb : ‖B-b‖ ≤ |h| *Y) (hc : ‖C-c‖ ≤ |h| *M)
    (hu : ‖a‖ ≤ X) (hv : ‖B‖ ≤ Y) (hz : ‖b‖ ≤ Y) (hr : ‖C‖ ≤ 1) :
    ‖A*B*C-a*b*c‖ ≤ ((2+M)*|h|)*(X*Y) := by
  have hx := (norm_nonneg _).trans hu
  have hy := (norm_nonneg _).trans hv
  have hm := zero_le_one.trans hM
  rw [show A*B*C-a*b*c = (A-a)*B*C+a*(B-b)*C+a*b*(C-c) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul]
  have hm₁ := mul_le_mul ha hv (norm_nonneg _) (by positivity)
  have hm₂ := mul_le_mul hu hb (norm_nonneg _) hx
  have hm₃ := mul_le_mul hu hz (norm_nonneg _) hx
  exact (add_le_add (add_le_add (mul_le_mul hm₁ hr (norm_nonneg _) (by positivity))
    (mul_le_mul hm₂ hr (norm_nonneg _) (by positivity)))
    (mul_le_mul hm₃ hc (norm_nonneg _) (by positivity))).trans_eq (by ring)

end Wick

end Critical.Trajectory.FirstContact.Outer
