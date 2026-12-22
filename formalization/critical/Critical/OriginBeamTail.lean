import Critical.OriginBeamMode

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q c : ℝ}
open Ward
open Wick



theorem primary_four (g : ℝ) :
    Integrable (fun z => (primary φ W i g z)^4) μ ∧
      (∫ z, (primary φ W i g z)^4 ∂μ) = 3*g^4 := by
  let F := ξ φ W i 0
  let Y := primary φ W i g
  have he (z) : (Y z ^ 4 : ℝ) = ((g:ℂ)^4 * (F z * F z * F z * F z)).re := by
    conv_lhs => rw [← Complex.ofReal_re (Y z ^ 4),Complex.ofReal_pow]
    simp only [Y,primary_eq,F,mul_pow,show ∀ x:ℂ,x*x*x*x=x^4 by intro x;ring]
  have h₄ : Integrable (fun z => Y z ^ 4) μ := by
    simp_rw [he]
    exact ((ξ_four_integrable φ W i 0 0 0 0).const_mul ((g:ℂ)^4)).re
  refine ⟨h₄,?_⟩
  have h₂ : (∫ z,F z*F z ∂μ) = 1 := by
    have hu := (primary_square φ W i 1).2
    have hx (z) : F z * F z = ((primary φ W i 1 z ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow,primary_eq,Complex.ofReal_one,one_mul,sq]
    simp_rw [hx,integral_complex_ofReal,hu,one_pow,Complex.ofReal_one]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h₃ (z) : ((primary φ W i g z ^ 4:ℝ):ℂ) =
      (g:ℂ)^4 * (F z * F z * F z * F z) := by
    rw [Complex.ofReal_pow,primary_eq,mul_pow]; unfold F; ring
  simp_rw [h₃,integral_const_mul]
  have hh := gaussian_four φ W i 0 0 0 0
  change (∫ z,F z*F z*F z*F z ∂μ) = _ at hh
  rw [hh]
  unfold F at h₂
  rw [h₂]
  push_cast
  ring

open Tangent.Origin
variable {E : Set Ω} {A : ℝ}

theorem primary_outside (hg : 0 < g) (he : MeasurableSet E)
    (hp : (μ).real Eᶜ ≤ Real.exp (-100*A)) (ha : 1 ≤ A) :
    SquareBound μ (Eᶜ.indicator (primary φ W i g)) (g/2000) := by
  let F := primary φ W i g
  let v := Eᶜ.indicator (fun _ => (1:ℝ))
  have hi : SquareBound μ v (Real.exp (-50*A)) := by
    have hv (z) : ‖v z‖^2 = v z := by
      by_cases hz : z ∈ E <;> simp [v,hz]
    refine ⟨(Real.exp_pos _).le,?_,?_⟩ <;> simp_rw [hv]
    · exact (integrable_const _).indicator he.compl
    unfold v
    rw [integral_indicator he.compl,setIntegral_const,smul_eq_mul,mul_one,← Real.exp_nat_mul]
    exact hp.trans_eq (by congr 1;push_cast;ring)
  have hh : SquareBound μ (fun z => F z ^ 2) (2*g^2) := by
    refine ⟨by positivity,?_,?_⟩ <;> simp only [Real.norm_eq_abs,sq_abs,← pow_mul]
    · exact (primary_four φ W i g).1
    change (∫ z, primary φ W i g z ^ 4 ∂μ) ≤ _
    rw [(primary_four φ W i g).2]
    linarith only [sq_nonneg (g^2)]
  have heq (z) : ‖Eᶜ.indicator F z‖^2 = ‖v z‖ * ‖F z ^ 2‖ := by
    by_cases hz : z ∈ E <;> simp [v,hz,Real.norm_eq_abs,sq_abs,abs_of_nonneg (sq_nonneg (F z))]
  refine ⟨by positivity,?_,?_⟩ <;> unfold F at heq
  · simp_rw [heq]
    exact (hi.cross hh).1
  simp_rw [heq]
  have ht : Real.exp (-50*A) ≤ 1/10000000 := by
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    refine one_div_le_one_div_of_le (by norm_num) (le_trans ?_
      (Real.exp_le_exp.mpr (by linarith only [ha] : (50:ℝ)*1 ≤ 50*A)))
    rw [mul_one,show (50:ℝ)=↑(50:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (10000000:ℝ) ≤ 2^50)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _)
  exact (hi.cross hh).2.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans
    (by linarith only [sq_nonneg g]))

end Critical.Trajectory.FirstContact.Outer

