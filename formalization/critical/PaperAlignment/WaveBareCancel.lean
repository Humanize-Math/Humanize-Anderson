import PaperAlignment.WaveMixedRows

/-! The two mixed observations differ from the cancellation kernel only by
a deterministic function of the two test points. Its covariance vanishes.
The bounds needed for integrability come from the reference resolvents. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison.Bare
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β} (p v : Reference y) {w A γ : ℝ}

local notation "Pair" => UnitTorus × UnitTorus
local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)

theorem native_zero (hv : v.heat = y.a) (hs : 0 < y.S/16) (ω : Space Ω) (u : Pair) :
    cancelKernel v hs ω u = 0 := by
  have hz : marker v = 0 := by rw [marker,hv,sub_self]
  simp [cancelKernel,cancelEntry,cancelMiddle,hz]

theorem cancel_offset (hv : v.heat = y.a) (hs : 0 < y.S/16) (u : Pair) :
    ∃ c : ℂ, ∀ ω, cancelKernel p hs ω u = (mixedRead p ω u - mixedRead v ω u) + c := by
  refine ⟨((y.S^3:ℝ):ℂ) * (⟪cancelSource v u.1,physicalHeatVector hs u.2⟫_ℂ -
    ⟪cancelSource p u.1,physicalHeatVector hs u.2⟫_ℂ),fun ω => ?_⟩
  have h := cancel_kernel_eq v v hv hs ω u
  rw [native_zero v hv hs ω u] at h
  rw [cancel_kernel_eq p v hv hs ω u,mixedRead,mixedRead]
  linear_combination -h

theorem read_bound (u : Pair) :
    ∃ C : ℝ, CBound (fun ω => mixedRead p ω u) C := by
  have ht := y.positive
  have hb := y.pos
  refine ⟨‖((y.S^3:ℝ):ℂ)‖ * (‖cancelSource p u.1‖ *
    (y.S/(β/2) * ‖cancelSource p u.2‖)),mixed_meas p u,by positivity,fun ω => ?_⟩
  rw [mixedRead,norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _)
  exact ((p.R ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (p.bound _) (norm_nonneg _))

private theorem scalar_shift {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] {f g : Ξ → ℂ} {B C : ℝ}
    (hf : CBound f B) (hg : CBound g C) (a b : ℂ) :
    (∫ z, (f z+a)*(g z+b) ∂μ) - (∫ z, f z+a ∂μ)*(∫ z, g z+b ∂μ) =
      (∫ z, f z*g z ∂μ) - (∫ z, f z ∂μ)*(∫ z, g z ∂μ) := by
  have h₁ : Integrable f μ := hf.integrable
  have h₂ : Integrable g μ := hg.integrable
  have h₃ : Integrable (fun z => f z * g z) μ := (hf.product hg).integrable
  have he (z) : (f z+a)*(g z+b) = (f z*g z+f z*b)+(a*g z+a*b) := by ring
  simp_rw [he]
  rw [integral_add (h₃.add'' (h₁.mul_const b)) ((h₂.const_mul a).add'' (integrable_const (a*b))),
    integral_add h₃ (h₁.mul_const b),integral_add (h₂.const_mul a) (integrable_const _),
    integral_add h₁ (integrable_const _),integral_add h₂ (integrable_const _),
    integral_mul_const,integral_const_mul]
  simp only [integral_const,measureReal_univ_eq_one,one_smul]
  ring

theorem cancel_covariance (hv : v.heat = y.a) (hs : 0 < y.S/16) (u : Quad) :
    covariance (supply P) (cancelKernel p hs) u =
      covariance (supply P) (fun ω t => mixedRead p ω t - mixedRead v ω t) u := by
  let F (ω : Space Ω) (t : Pair) := mixedRead p ω t - mixedRead v ω t
  have hb (t : Pair) : ∃ C : ℝ, CBound (fun ω => F ω t) C := by
    obtain ⟨C,hC⟩ := read_bound p t
    obtain ⟨D,hD⟩ := read_bound v t
    exact ⟨C+D,hC.meas.sub hD.meas,add_nonneg hC.nonneg hD.nonneg,fun ω =>
      (norm_sub_le _ _).trans (add_le_add (hC.size ω) (hD.size ω))⟩
  obtain ⟨_,h₁⟩ := hb u.1
  obtain ⟨_,h₂⟩ := hb u.2
  obtain ⟨a,ha⟩ := cancel_offset p v hv hs u.1
  obtain ⟨b,hb'⟩ := cancel_offset p v hv hs u.2
  simp only [covariance,ha,hb',map_add]
  exact scalar_shift (supply P) h₁.conjugate h₂ (conj a) b

theorem cancel_falls (hv : v.heat = y.a) (hs : 0 < y.S/16)
    (h : Falls (supply P) (fun ω u => mixedRead p ω u - mixedRead v ω u) w A γ) :
    Falls (supply P) (cancelKernel p hs) w A γ := by
  intro u
  rw [cancel_covariance p v hv hs u]
  exact h u

end Critical.Shield.Reset.Comparison.Bare
