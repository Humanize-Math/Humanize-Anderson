import Critical.OriginTouchCharge

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchZeroFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchZeroTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.RollingNoise.Six

theorem full_real (d : JetSplit φ) (γ a b : ℝ) (z : Ω) :
    ((full φ W i y d γ a b z).re:ℂ) = full φ W i y d γ a b z := by
  have hc (ψ : UnitTorusMollifier) : conj (core W i y ψ γ unitVector unitVector z) =
      core W i y ψ γ unitVector unitVector z :=
    diagonal_real (symmNoise ψ W i γ z) _
  have hm : conj (massFull y z) = massFull y z := by
    rw [massFull,map_mul,map_inv₀,Complex.conj_ofReal,inner_conj_symm]
  have he : conj (full φ W i y d γ a b z) = full φ W i y d γ a b z := by
    simp only [full,dispatch,map_sub,map_add,map_mul,Complex.conj_ofReal,hc,hm]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp he).symm

theorem zero_wave (γ : ℝ) (z : Ω) :
    ⟪unitVector,wave φ W i y γ unitVector z⟫_ℂ =
      (shortAt y 0:ℂ)*(primary φ W i γ z:ℂ) := by
  have h : y.a.shortGreen y.s unitVector = (shortAt y 0:ℂ) • unitVector :=
    y.a.shortGreen_mode _ _
  rw [wave,← y.a.sym_short,h,inner_smul_left,Complex.conj_ofReal,freeNoise,
    ContinuousLinearMap.smul_apply,inner_smul_right,primary_eq]
  have hr := ξ_entry φ W i 0 0 z
  rw [sub_self] at hr
  rw [show ⟪unitVector,torusMultiplication (φ.sample W i.ε z) unitVector⟫_ℂ = _ from hr]

theorem mass_trial (γ : ℝ) (z : Ω) :
    massTrial φ W i y γ z = (y.S:ℂ)⁻¹ +
      ((2*shortAt y 0/y.S:ℝ):ℂ)*(primary φ W i γ z:ℂ) := by
  have h : ⟪wave φ W i y γ unitVector z,unitVector⟫_ℂ =
      (shortAt y 0:ℂ)*(primary φ W i γ z:ℂ) := by
    rw [← inner_conj_symm,zero_wave,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  have hu : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  rw [massTrial,h,zero_wave,inner_self_eq_norm_sq_to_K,hu]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,RCLike.ofReal_one,Complex.ofReal_inv,div_eq_mul_inv]
  ring

theorem primary_rms (hg : 0 < γ) :
    RMS P (fun z => (primary φ W i γ z:ℂ)) γ := by
  have hm : Measurable (fun z => (primary φ W i γ z:ℂ)) := by
    simp_rw [primary_eq];exact measurable_const.mul (ξ_measurable φ W i 0)
  have hc := primary_corr φ W i γ
  exact ⟨hm,hg.le,fun _ => norm_nonneg _,hm.norm,hc.int_sq,hc.diag.le⟩

theorem mass_trial_bounds (hg : 0 < γ) :
    RMS P (massTrial φ W i y γ) (y.S⁻¹+2*γ) ∧
    RMS P (centeredRead P (massTrial φ W i y γ)) (4*γ) := by
  have hh : |2*shortAt y 0/y.S| ≤ 2 := by
    rw [abs_of_pos (div_pos (mul_pos two_pos (short_pos y 0)) y.positive)]
    exact (div_le_iff₀ y.positive).mpr
      (mul_le_mul_of_nonneg_left (cutoffGreenSymbol_le_time (y.a.pos 0)) zero_le_two)
  have hk := scaled (primary_rms φ W i hg) hh
  have hc : RMS P (fun _ => (y.S:ℂ)⁻¹) y.S⁻¹ :=
    RMS.of_bound measurable_const (inv_nonneg.mpr y.positive.le)
      (by intro; rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg y.positive.le])
  constructor
  · rw [show massTrial φ W i y γ = _ from funext (mass_trial φ W i y γ)]
    exact hc.add hk
  let Z (z : Ω) := ((2*shortAt y 0/y.S:ℝ):ℂ)*(primary φ W i γ z:ℂ)
  have he : centeredRead P (massTrial φ W i y γ) = centeredRead P Z := by
    funext z
    simp only [centeredRead,mass_trial]
    rw [integral_add hc.int hk.int,integral_const]
    simp [Z]
  rw [he,show 4*γ = 2*(2*γ) by ring]
  exact hk.center
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

