import Critical.OuterMode
import PAM4D.StochasticWard
import FixedMass.QuadraticTightnessTerminalCumulants

/-!
# Wick's fourth-moment formula for the unclipped Fourier modes

All four modes are evaluated on a single sample. Real and imaginary
components are observations of the same white noise against deterministic
tests. The real recurrence counts positions and so permits repeated modes.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)

namespace Components

private theorem real_four (a b c d : RealTorusL2) :
    (∫ x, W.evaluate a x * W.evaluate b x * W.evaluate c x * W.evaluate d x ∂(P : Measure Ω)) =
      ⟪a,b⟫_ℝ * ⟪c,d⟫_ℝ + ⟪a,c⟫_ℝ * ⟪b,d⟫_ℝ + ⟪a,d⟫_ℝ * ⟪b,c⟫_ℝ := by
  let f : Fin 3 → RealTorusL2 := ![b,c,d]
  let s : Finset (Fin 3) := {0,1,2}
  have h := W.integral_marked_product a f s
  have h0 : s.erase 0 = {1,2} := by decide
  have h1 : s.erase 1 = {0,2} := by decide
  have h2 : s.erase 2 = {0,1} := by decide
  have hs (F : Fin 3 → ℝ) : ∑ j ∈ s, F j = F 0 + F 1 + F 2 := by
    simp [s,add_assoc]
  rw [hs,h0,h1,h2] at h
  simpa [f,s,mul_assoc,W.integral_product_pair] using h

private def test (j : Grid 4) (b : Bool) : RealTorusL2 :=
  ∫ z, unitTorusMicroscopicModeTest j 0 b z • φ.test i.positive z

private def factor (b : Bool) : ℂ := if b then Complex.I else 1

private def term (a : RealTorusL2) (u : ℂ) (x : Ω) : ℂ := (W.evaluate a x : ℂ) * u

private def part (j : Grid 4) (b : Bool) := term W (test φ i j b) (factor b)

private theorem component (j : Grid 4) (b : Bool) :
    (fun x => modeComponentValue b (ξ φ W i j x)) =ᵐ[(P : Measure Ω)] W.evaluate (test φ i j b) := by
  filter_upwards [ae_integral_mollified_actual_noise_test W φ i.positive
    (unitTorusMicroscopicModeTest j 0 b)] with x hx
  have he := normalized_microscopicModeComponent_eq_integral φ W i.ε
    (by norm_num : (1:ℝ) ≠ 0) j 0 b x
  simp only [Complex.ofReal_one,one_smul,inv_one,one_mul] at he
  exact he.trans hx

private theorem expand (j : Grid 4) :
    ξ φ W i j =ᵐ[(P : Measure Ω)] (fun x => ∑ b, part φ W i j b x) := by
  filter_upwards [component φ W i j false,component φ W i j true] with x hr hi
  simp only [part,term,← hr,← hi,Fintype.sum_bool,factor,modeComponentValue,
    if_true,Bool.false_eq_true,if_false,mul_one]
  rw [add_comm,Complex.re_add_im]

private theorem term_two (a b : RealTorusL2) (u v : ℂ) :
    Integrable (fun x => term W a u x * term W b v x) (P : Measure Ω) ∧
    (∫ x, term W a u x * term W b v x ∂(P : Measure Ω)) = (⟪a,b⟫_ℝ:ℂ) * (u*v) := by
  have he (x) : term W a u x * term W b v x =
      ((W.evaluate a x * W.evaluate b x : ℝ):ℂ) * (u*v) := by
    rw [Complex.ofReal_mul,term,term,mul_mul_mul_comm]
  simp_rw [he]
  refine ⟨((whiteNoise_terminal_memLp_two W a).integrable_mul
    (whiteNoise_terminal_memLp_two W b)).ofReal.mul_const _,?_⟩
  rw [integral_mul_const,integral_complex_ofReal,W.integral_product_pair]

private theorem term_four (a b c d : RealTorusL2) (u v w z : ℂ) :
    Integrable (fun x => term W a u x * term W b v x * term W c w x * term W d z x)
      (P : Measure Ω) ∧
    (∫ x, term W a u x * term W b v x * term W c w x * term W d z x ∂(P : Measure Ω)) =
      (∫ x, term W a u x * term W b v x ∂(P : Measure Ω)) *
        (∫ x, term W c w x * term W d z x ∂(P : Measure Ω)) +
      (∫ x, term W a u x * term W c w x ∂(P : Measure Ω)) *
        (∫ x, term W b v x * term W d z x ∂(P : Measure Ω)) +
      (∫ x, term W a u x * term W d z x ∂(P : Measure Ω)) *
        (∫ x, term W b v x * term W c w x ∂(P : Measure Ω)) := by
  let f : Fin 4 → RealTorusL2 := ![a,b,c,d]
  have hi := integrable_prod_real_cast_of_moments (fun n => W.evaluate (f n))
    (fun n => W.measurable_evaluate (f n))
    (fun n m => whiteNoise_terminal_abs_moment_integrable W (f n) m)
  have he (x) : term W a u x * term W b v x * term W c w x * term W d z x =
      ((W.evaluate a x * W.evaluate b x * W.evaluate c x * W.evaluate d x : ℝ):ℂ) *
        (u*v*w*z) := by
    simp only [term,Complex.ofReal_mul]
    ring
  simp_rw [he]
  constructor
  · apply Integrable.mul_const
    simpa [f,Fin.prod_univ_succ,mul_assoc] using hi
  · rw [integral_mul_const,integral_complex_ofReal,real_four,
      (term_two W a b u v).2,(term_two W c d w z).2,(term_two W a c u w).2,
      (term_two W b d v z).2,(term_two W a d u z).2,(term_two W b c v w).2]
    simp only [Complex.ofReal_add,Complex.ofReal_mul]
    ring

private def pair (j k : Grid 4) (p : Bool × Bool) (x : Ω) :=
  part φ W i j p.1 x * part φ W i k p.2 x

private def cov (j k : Grid 4) (p : Bool × Bool) :=
  ∫ x, pair φ W i j k p x ∂(P : Measure Ω)

private theorem pair_decomp (j k : Grid 4) :
    (fun x => ξ φ W i j x * ξ φ W i k x) =ᵐ[(P : Measure Ω)]
      (fun x => ∑ p, pair φ W i j k p x) := by
  filter_upwards [expand φ W i j,expand φ W i k] with x hj hk
  rw [hj,hk,Finset.sum_mul,Fintype.sum_prod_type]
  simp only [pair,Finset.mul_sum]

private theorem pair_int (j k : Grid 4) (p : Bool × Bool) :
    Integrable (pair φ W i j k p) (P : Measure Ω) :=
  (term_two W (test φ i j p.1) (test φ i k p.2) (factor p.1) (factor p.2)).1

private theorem pair_exp (j k : Grid 4) :
    (∫ x, ξ φ W i j x * ξ φ W i k x ∂(P : Measure Ω)) = ∑ p, cov φ W i j k p := by
  rw [integral_congr_ae (pair_decomp φ W i j k),integral_finset_sum _ (fun p _ =>
    pair_int φ W i j k p)]
  rfl

private def quad (j k l m : Grid 4) (p q : Bool × Bool) (x : Ω) :=
  part φ W i j p.1 x * part φ W i k p.2 x * part φ W i l q.1 x * part φ W i m q.2 x

private theorem quad_decomp (j k l m : Grid 4) :
    (fun x => ξ φ W i j x * ξ φ W i k x * ξ φ W i l x * ξ φ W i m x) =ᵐ[(P : Measure Ω)]
      (fun x => ∑ p, ∑ q, quad φ W i j k l m p q x) := by
  filter_upwards [pair_decomp φ W i j k,pair_decomp φ W i l m] with x h₁ h₂
  rw [mul_assoc (_*_),h₁,h₂,Finset.sum_mul]
  simp only [quad,pair,Finset.mul_sum,mul_assoc]

private theorem quad_int (j k l m : Grid 4) (p q : Bool × Bool) :
    Integrable (quad φ W i j k l m p q) (P : Measure Ω) :=
  (term_four W (test φ i j p.1) (test φ i k p.2) (test φ i l q.1) (test φ i m q.2)
    (factor p.1) (factor p.2) (factor q.1) (factor q.2)).1

private theorem quad_exp (j k l m : Grid 4) (p q : Bool × Bool) :
    (∫ x, quad φ W i j k l m p q x ∂(P : Measure Ω)) =
      cov φ W i j k p * cov φ W i l m q +
      cov φ W i j l (p.1,q.1) * cov φ W i k m (p.2,q.2) +
      cov φ W i j m (p.1,q.2) * cov φ W i k l (p.2,q.1) :=
  (term_four W (test φ i j p.1) (test φ i k p.2) (test φ i l q.1) (test φ i m q.2)
    (factor p.1) (factor p.2) (factor q.1) (factor q.2)).2

private theorem quad_sum_int (j k l m : Grid 4) (p : Bool × Bool) :
    Integrable (fun x => ∑ q, quad φ W i j k l m p q x) (P : Measure Ω) :=
  integrable_finset_sum _ (fun q _ => quad_int φ W i j k l m p q)

end Components
open Components

theorem ξ_two_integrable (j k : Grid 4) :
    Integrable (fun x => ξ φ W i j x * ξ φ W i k x) (P : Measure Ω) :=
  (integrable_finset_sum _ (fun p _ => pair_int φ W i j k p)).congr
    (pair_decomp φ W i j k).symm

theorem ξ_four_integrable (j k l m : Grid 4) :
    Integrable (fun x => ξ φ W i j x * ξ φ W i k x * ξ φ W i l x * ξ φ W i m x)
      (P : Measure Ω) :=
  (integrable_finset_sum _ (fun p _ => quad_sum_int φ W i j k l m p)).congr
    (quad_decomp φ W i j k l m).symm

/-- Fourth Gaussian identity for actual complex noise coefficients, with no
assumptions of distinctness or independence between the frequencies. -/
theorem gaussian_four (j k l m : Grid 4) :
    (∫ x, ξ φ W i j x * ξ φ W i k x * ξ φ W i l x * ξ φ W i m x ∂(P : Measure Ω)) =
      (∫ x, ξ φ W i j x * ξ φ W i k x ∂(P : Measure Ω)) *
        (∫ x, ξ φ W i l x * ξ φ W i m x ∂(P : Measure Ω)) +
      (∫ x, ξ φ W i j x * ξ φ W i l x ∂(P : Measure Ω)) *
        (∫ x, ξ φ W i k x * ξ φ W i m x ∂(P : Measure Ω)) +
      (∫ x, ξ φ W i j x * ξ φ W i m x ∂(P : Measure Ω)) *
        (∫ x, ξ φ W i k x * ξ φ W i l x ∂(P : Measure Ω)) := by
  rw [integral_congr_ae (quad_decomp φ W i j k l m),integral_finset_sum _ (fun p _ =>
    quad_sum_int φ W i j k l m p)]
  have he (p) := integral_finset_sum Finset.univ (fun q _ => quad_int φ W i j k l m p q)
  simp_rw [he,quad_exp,pair_exp]
  simp only [Fintype.sum_prod_type,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
end Critical.Trajectory.FirstContact.Outer
