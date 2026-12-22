import PaperAlignment.FiniteBubble
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Part II §17. Absolute integrability of the Fourier difference by
splitting heat time at 1 and subtracting the common high-time term. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 1400000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries}

private theorem time_moment {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), t * Real.exp (-t*r)) = 1/r^2 := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 2) hr
  have hg : Real.Gamma 2 = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  rw [hg,mul_one,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num] at he
  simp only [Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at he
  rw [show (1:ℝ)/r^2 = (1/r)^(2:ℝ) by norm_cast; ring,← he]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t _ => by rw [neg_mul,mul_comm t r])

def diff (Q : Entries) (p : X) :=
  (density m p - density n p) / (matrixForm (Matrix.of Q) p)^2

theorem regular_difference (hQ : Q ∈ cube) :
    Integrable (diff m n Q) ∧ regular m Q - regular n Q = ∫ p, diff m n Q p := by
  have h₁ := (low_budget m le_rfl).finite (low_order m 1) hQ
  have h₂ := (low_budget n le_rfl).finite (low_order n 1) hQ
  have h₃ := (high_budget m le_rfl).finite (high_order m le_rfl) hQ
  have h₄ := (high_budget n le_rfl).finite (high_order n le_rfl) hQ
  let f := term exponent (lo m) Q - term exponent (lo n) Q
  let g := term exponent (hi n) Q - term exponent (hi m) Q
  have hlo : Integrable f (loMeasure 1) := h₁.sub h₂
  have hhi : Integrable g (hiMeasure 1) := h₄.sub h₃
  have he : regular m Q - regular n Q =
      (∫ z, f z ∂loMeasure 1) + ∫ z, g z ∂hiMeasure 1 := by
    unfold regular laplace f g
    simp only [Pi.sub_apply,integral_sub h₁ h₂,integral_sub h₄ h₃]
    ring
  unfold loMeasure at hlo he
  unfold hiMeasure at hhi he
  rw [integral_prod_symm _ hlo,integral_prod_symm _ hhi,
    ← integral_add hlo.integral_prod_right hhi.integral_prod_right] at he
  suffices hh : (fun p : X => (∫ t in Ioc (0:ℝ) 1, f (t,p)) +
      (∫ t in Ioi (1:ℝ), g (t,p))) =ᵐ[volume] diff m n Q from
    ⟨(hlo.integral_prod_right.add hhi.integral_prod_right).congr hh,he.trans (integral_congr_ae hh)⟩
  have hn : ∀ᵐ p : X ∂volume, p ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hlo.prod_left_ae,hhi.prod_left_ae,hn] with p hp hp' hne
  let r := matrixForm (Matrix.of Q) p
  let a := fun t => (density m p - density n p) * (t * Real.exp (-t*r))
  have hf : (fun t => f (t,p)) = a := by
    funext t
    simp only [f,Pi.sub_apply,term_value,lo,a,r]
    ring
  have hg : (fun t => g (t,p)) = a := by
    funext t
    simp only [g,Pi.sub_apply,term_value,hi,a,r]
    ring
  rw [hf] at hp
  rw [hg] at hp'
  change (∫ t in Ioc (0:ℝ) 1, f (t,p)) + (∫ t in Ioi (1:ℝ), g (t,p)) = _
  rw [hf,hg,← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hp hp',
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  unfold a diff r
  rw [integral_const_mul,time_moment (form_positive hQ hne)]
  ring

end Critical.TwoLoop.Return.FinitePart
