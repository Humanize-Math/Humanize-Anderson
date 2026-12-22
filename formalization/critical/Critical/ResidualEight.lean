import Critical.ModulationNoise

/-! Eighth moments for a complex Gaussian test of the underlying
real noise. The constant is independent of the number of modes. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance responseEightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance responseEightTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem noise_eight (f : RealTorusL2) :
    Integrable (fun z => W.evaluate f z ^ 8) μ ∧
    (∫ z, W.evaluate f z ^ 8 ∂μ) ≤ 4096*‖f‖^8 := by
  have he := whiteNoise_terminal_even_abs_moment_le W f 4
  have hs : Real.sqrt 8 ^ 8 = 4096 := by
    rw [show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num
  norm_num [Even.pow_abs (by decide : Even 8),mul_pow,hs] at he
  refine ⟨?_,he⟩
  simpa only [Even.pow_abs (by decide : Even 8)] using
    whiteNoise_terminal_abs_moment_integrable W f 8

variable {W}

theorem LinearTest.eight (h : LinearTest W X) :
    Integrable (fun z => ((‖X z‖^2)^2)^2) μ ∧
    (∫ z, ((‖X z‖^2)^2)^2 ∂μ) ≤ (256*(∫ z, ‖X z‖^2 ∂μ)^2)^2 := by
  obtain ⟨v,w,he⟩ := h
  have he' := he.fun_comp (fun a : ℂ => ((‖a‖^2)^2)^2)
  have he₀ := he.fun_comp (fun a : ℂ => ‖a‖^2)
  simp only [Function.comp_def] at he' he₀
  let F (z) := ((‖mixed W v w z‖^2)^2)^2
  have hm := (noise_eight W v).1
  have hn := (noise_eight W w).1
  have hi := (hm.add hn).const_mul (8:ℝ)
  have hb (z) : F z ≤ 8*(W.evaluate v z^8 + W.evaluate w z^8) := by
    unfold F
    rw [mixed_sq]
    have h' (x y : ℝ) : ((x^2+y^2)^2)^2 ≤ 8*(x^8+y^8) := by
      have hh : (x^2+y^2)^2 ≤ 2*(x^4+y^4) := by linarith only [sq_nonneg (x^2-y^2)]
      linarith only [pow_le_pow_left₀ (sq_nonneg _) hh 2,sq_nonneg (x^4-y^4)]
    exact h' _ _
  have hx : Integrable F μ := by
    have hh : Measurable F := by
      simp only [F,mixed_sq]
      exact (((((W.measurable_evaluate v).pow_const 2).add
        ((W.measurable_evaluate w).pow_const 2)).pow_const 2).pow_const 2)
    refine hi.mono' hh.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F z from sq_nonneg _)]
    exact hb z
  refine ⟨hx.congr he'.symm,?_⟩
  have hw (a : RealTorusL2) : (∫ z, W.evaluate a z^2 ∂μ) = ‖a‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [pow_two] using W.integral_noise_product a a
  rw [integral_congr_ae he',integral_congr_ae he₀]
  refine (integral_mono hx hi hb).trans ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add hm hn,mixed_sq,
    integral_add (test_square W v) (test_square W w),hw]
  have hs (x y : ℝ) : x^8 ≤ ((x^2+y^2)^2)^2 := by
    rw [show (8:ℕ) = 2*4 by decide,pow_mul,← pow_mul (x^2+y^2)]
    exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) _
  linarith only [(noise_eight W v).2,(noise_eight W w).2,hs ‖v‖ ‖w‖,hs ‖w‖ ‖v‖]

end Critical.Trajectory.FirstContact.Outer
