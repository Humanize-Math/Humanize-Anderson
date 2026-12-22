import Critical.ClockWickBinary

/-! The projected two- and three-slot differential equations on a physical arc. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)

variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}

open Return.Difference

variable {t : ℝ}


namespace Character
open Quadrature Shield.Method


open Shield.Alarm.Mass.Force
variable [IsProbabilityMeasure μ]

def triangle (r : v.Retained) (j : ℕ) (t : ℝ) (m k : Grid 4) :=
  2 * (joined₂ μ (r.field j t) v.p.a t (k,m) (m,k)).re / r.profile j t

def edgeRate (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  Mass.multiplier v.p.a t k * M r j k t

def loopRate (r : v.Retained) (j : ℕ) (t : ℝ) :=
  triangle r j t 0 0 + 4*edgeRate r j t 0

def twoRate (r : v.Retained) (j : ℕ) (t : ℝ) (m k : Grid 4) :=
  triangle r j t m k +
    (2*(edgeRate r j t k+edgeRate r j t m)-loopRate r j t)*axisRatio r j t m k

def boxTerm (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  thirdJoined μ (r.field j t) v.p.a t k / (radiusTime t * r.profile j t ^ 2)

def binaryTerm (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  binary μ (r.field j t) v.p.a t k / (radiusTime t * r.profile j t ^ 2)

def threeRate (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  binaryTerm r j t k + boxTerm r j t k +
  (4*edgeRate r j t 0 + 2*edgeRate r j t k - 2*loopRate r j t)*thirdRatio r j t k

omit [IsProbabilityMeasure μ] in
theorem real_spectrum (h : Valid r j) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    axisSpectrum r j t 0 0 = r.profile j t := by
  obtain ⟨⟨he⟩,_⟩ := h.moments 0
  have hh : Measurable (Kernel.constant (r.field j t)) := he.meas _ ht
  rw [Visit.Retained.profile,ProbabilityTheory.variance_eq_integral hh.aemeasurable,axisSpectrum]
  apply integral_congr_ae
  filter_upwards with z
  have hc : ⟪unitVector,r.field j t z unitVector⟫_ℂ =
      (Kernel.constant (r.field j t) z:ℂ) := by
    have hw : conj ⟪unitVector,r.field j t z unitVector⟫_ℂ =
        ⟪unitVector,r.field j t z unitVector⟫_ℂ :=
      (inner_conj_symm _ _).trans (h.symm t ht z _ _)
    have hi := congrArg Complex.im hw
    rw [Complex.conj_im] at hi
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      linarith only [hi]
  rw [Mass.coeff,inner_sub_right,inner_smul_right,
    show torusOperatorMode 1 0 = unitVector from rfl,inner_self_eq_norm_sq_to_K,
    show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,
    RCLike.ofReal_one,one_pow,mul_one,hc,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

theorem flux_eq (h : Valid r j) (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1))) :
    flux r j t = pairSpeed r j 0 0 t := by
  have he : (fun s => axisSpectrum r j s 0 0) =ᶠ[𝓝 t] r.profile j :=
    by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact real_spectrum h hs
  exact (h.flux_deriv ht).unique ((h.pair_deriv 0 0 ht).congr_of_eventuallyEq he.symm)

variable (hi : Inputs (r.field j t) (r.velocity j t) v.p.a t)
  (hs : Stationary μ (r.field j t) t)
  (h : Valid r j) (ht : t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)))
  (hp : 0 < r.profile j t)
include hi hs

theorem pair_speed (m k : Grid 4) :
    pairSpeed r j m k t = 2*(joined₂ μ (r.field j t) v.p.a t (k,m) (m,k)).re +
      2*(edgeRate r j t k + edgeRate r j t m)*axisSpectrum r j t m k :=
  pair_output hi hs m k

include h ht hp

theorem loop_rate : flux r j t / r.profile j t = loopRate r j t := by
  rw [flux_eq h ht,pair_speed hi hs,real_spectrum h (Ioo_subset_Icc_self ht),loopRate,triangle,
    add_div,mul_div_cancel_right₀ _ hp.ne']
  ring

theorem pair_rate (m k : Grid 4) :
    slopePair r j t m k = twoRate r j t m k := by
  rw [slopePair,loop_rate hi hs h ht hp,pair_speed hi hs,twoRate,axisRatio,triangle]
  ring

theorem third_rate (hr : Force.Mean.Preserves (r.field j t)) (k : Grid 4) :
    slopeThird r j t k = threeRate r j t k := by
  have he : thirdSpeed r j k t = binary μ (r.field j t) v.p.a t k +
      thirdJoined μ (r.field j t) v.p.a t k +
      ((edgeRate r j t 0 + edgeRate r j t 0) +
        2*(edgeRate r j t k+edgeRate r j t 0))*component μ (r.field j t) k := by
    rw [← binary_eq hi hs hr]
    exact third_output hi hs k
  rw [slopeThird,loop_rate hi hs h ht hp,he,threeRate,thirdRatio,binaryTerm,boxTerm]
  ring

end Character
end Critical.TwoLoop.Physical
