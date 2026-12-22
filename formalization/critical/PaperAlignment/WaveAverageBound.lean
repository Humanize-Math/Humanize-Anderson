import PaperAlignment.WaveAverageField

/-! Quadratic cancellation from equal cosines. The weighted covariance
bound is over all four spatial endpoints. -/
noncomputable section
namespace Critical.Waves
namespace Kernel
open PAM4D FixedMass MeasureTheory Filter Stay.Source.EndpointKernel
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

open Trajectory.FirstContact.Contact
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "νₑ" => endpointVolume
local notation "ρ₂" => (endpointVolume.prod endpointVolume)
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {V : Ω → Edge → ℂ} {n : ℕ}
local notation "μ" => (Q : Measure Ω)

variable {X Y : Ω → ℝ} {k : WaveIndex n} {u η : ℝ} {B R : ℝ} {W : Two → ℝ}

def loss (n : ℕ) (R η : ℝ) := η + 2 * (8*Real.pi*(n:ℝ))^2 * R^2

theorem phase_cost (hu : |u| ≤ 2) (he : |u^2-1| ≤ η) (k : WaveIndex n)
    (x y : UnitTorus) {w : ℝ} (hw : 1 ≤ w) (hd : dist x y ^ 2 ≤ R^2 * w) :
    |u*u*phase k x y - 1| ≤ loss n R η * w := by
  have ha := (abs_nonneg _).trans he
  have hx : u^2 ≤ 4 := by nlinarith only [sq_abs u,pow_le_pow_left₀ (abs_nonneg _) hu 2]
  have hg := mul_le_mul_of_nonneg_left hd (sq_nonneg (8*Real.pi*(n:ℝ)))
  rw [show u*u*phase k x y - 1 = u^2*(phase k x y - 1) + (u^2-1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (add_le_add (mul_le_mul hx (phase_width k x y) (abs_nonneg _) (by norm_num)) he).trans ?_
  unfold loss
  linarith only [hg,mul_le_mul_of_nonneg_left hw ha]

structure PairCost (Q : ProbabilityMeasure Ω) (V : Ω → Edge → ℂ) (R B : ℝ) : Prop where
  bound : ∃ W : Two → ℝ, (∀ p, 1 ≤ W p) ∧
    (∀ p, dist p.1.1 p.2.1 ^ 2 ≤ R^2*W p) ∧
    Integrable (fun p => W p * ‖cov Q V p‖) ρ₂ ∧
    (∫ p, W p * ‖cov Q V p‖ ∂ρ₂) ≤ B

theorem zero_test (h : Field Q V) (hY : Represents νₑ V Y (fun _ => 1)) :
    Complex.ofReal (∫ ω, Y ω ^ 2 ∂μ) = ∫ z, cov Q V z ∂ρ₂ := by
  have ht := second_test h.regular hY hY continuous_const continuous_const
    (B:=1) (fun _ => by simp [two])
  simpa only [two,map_one,one_mul,sq] using ht

theorem Field.bias (h : Field Q V) (hB : PairCost Q V R B)
    (hX : Represents νₑ V X (legTest k u))
    (hY : Represents νₑ V Y (fun _ => 1)) (hu : |u| ≤ 2) (he : |u^2-1| ≤ η) :
    |(∫ ω, X ω ^ 2 ∂μ) - (∫ ω, Y ω ^ 2 ∂μ)| ≤ loss n R η * B := by
  have ht := covariance_formula h.stationary h.regular hX hX hu hu
  simp only [if_true] at ht
  have hi : Integrable (cov Q V) ρ₂ := h.regular.covariance.integral_prod_right
  obtain ⟨W,hw,hd,hI,hC⟩ := hB.bound
  let f (z : Two) := ((u*u*phase k z.1.1 z.2.1:ℝ):ℂ)
  have hc : 0 ≤ loss n R η := by
    have := (abs_nonneg _).trans he
    unfold loss
    positivity
  have hpoint (z : Two) :
      ‖(f z - 1) * cov Q V z‖ ≤ loss n R η * (W z * ‖cov Q V z‖) := by
    rw [norm_mul,← mul_assoc,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (phase_cost hu he k _ _ (hw _) (hd _)) (norm_nonneg _)
  have hm : Measurable f := by
    have hs := (mode_cont (momentum k)).measurable
    unfold f phase
    fun_prop
  have hj : Integrable (fun z => (f z - 1) * cov Q V z) ρ₂ :=
    (hI.const_mul _).mono' ((hm.sub measurable_const).aestronglyMeasurable.mul hi.1)
      (.of_forall hpoint)
  have hk : (∫ z, (f z - 1) * cov Q V z ∂ρ₂) =
      Complex.ofReal ((∫ ω, X ω ^ 2 ∂μ) - (∫ ω, Y ω ^ 2 ∂μ)) := by
    have hx : Complex.ofReal (∫ ω, X ω ^ 2 ∂μ) = ∫ z, f z * cov Q V z ∂ρ₂ := by
      simpa only [f,sq] using ht
    rw [Complex.ofReal_sub,hx,zero_test h hY,eq_sub_iff_add_eq]
    erw [← integral_add hj hi]
    apply integral_congr_ae
    filter_upwards with z
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,← hk]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hj.norm (hI.const_mul _) hpoint).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hC hc

end Kernel
end Critical.Waves
end
