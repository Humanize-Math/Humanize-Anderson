import Critical.OriginNorm

/-! Integrability of the full centered cubic and an estimate for
the drift from the first moment of its uncentered increment. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {i j : Cutoff} {h : ℝ}
local notation "μ" => (P : Measure Ω)

theorem field_int (hQ : matrixCube Q (1/8)) (ht : 0 < (ε*ℓ)^2) :
    Integrable (field W φ hQ ε ℓ c g a w h) μ :=
  (raw_dominated φ W (slide ε h) hQ ht _ _ _).int

def centeredField (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8)) (ε ℓ c g a w h : ℝ) :=
  Trajectory.centeredRead P (field W φ hQ ε ℓ c g a w h)

theorem centered_int (hQ : matrixCube Q (1/8)) (ht : 0 < (ε*ℓ)^2) :
    Integrable (fun z => ‖centeredField W φ hQ ε ℓ c g a w h z‖^2) μ := by
  let i := slide ε h
  let q := g^2+h*w
  let F := field W φ hQ ε ℓ c g a w h
  let τ := (ε*ℓ)^2
  let H := returnEnvelope φ W i Q τ (Real.sqrt q) q (c+h*a/τ) 0
  have hh := raw_dominated φ W i hQ ht (Real.sqrt q) q (c+h*a/τ)
  have he (z : Ω) : ‖F z‖ ≤ H z :=
    le_of_tendsto' (hh.limit z).norm fun s => hh.bound s z
  let y := ∫ z, F z ∂μ
  have hu : Integrable (fun z => 2*H z^2+2*‖y‖^2) μ :=
    (hh.second.const_mul 2).add (integrable_const _)
  refine hu.mono' ((hh.int.sub (integrable_const y)).norm.aestronglyMeasurable.pow 2) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖F z-y‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (he z) le_rfl)) 2).trans ?_
  linarith only [sq_nonneg (H z-‖y‖)]

variable {W} {U : Ω → ℝ} {F G : Ω → ℂ} {τ D : ℝ}

theorem scalar_compare (ht : 0 ≤ τ) (hu : Integrable U μ) (hf : Integrable F μ) (hg : Integrable G μ)
    (he : τ*(∫ z, ‖((h*U z:ℝ):ℂ)-(F z-G z)‖ ∂μ) ≤ D) :
    |h*(τ*(∫ z, U z ∂μ))-(τ*(∫ z, F z ∂μ).re-τ*(∫ z, G z ∂μ).re)| ≤ D := by
  have hh : ‖∫ z, ((h*U z:ℝ):ℂ)-(F z-G z) ∂μ‖ ≤
      ∫ z, ‖((h*U z:ℝ):ℂ)-(F z-G z)‖ ∂μ :=
    norm_integral_le_integral_norm _
  have hx : Integrable (fun z => ((h*U z:ℝ):ℂ)) μ := (hu.const_mul h).ofReal
  have hy : Integrable (fun z => F z-G z) μ := hf.sub hg
  rw [integral_sub hx hy,integral_complex_ofReal,integral_const_mul,integral_sub hf hg] at hh
  have hb := (Complex.abs_re_le_norm _).trans hh
  rw [Complex.sub_re,Complex.ofReal_re,Complex.sub_re] at hb
  rw [mul_left_comm h,← mul_sub,← mul_sub,abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left hb ht).trans he

end Critical.Tangent.Origin
