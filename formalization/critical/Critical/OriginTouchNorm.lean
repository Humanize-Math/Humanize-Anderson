import Critical.OriginTouchVelocity

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchNormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchNormTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem slope_size (hg : 0 < γ) (c a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ z, ∀ L : ℝ, 1 ≤ L →
      ‖φ.sample W i.ε z‖ ≤ L → ‖quotient φ W i.ε h z‖ ≤ L →
      ‖slope φ W i y γ c a b h z‖ ≤ B*L^3 := by
  let K := y.a.shortGreen y.s
  let M := 1+‖K‖+‖massDrift c‖+‖massDot y.S a‖+‖γ‖+‖b/(2*γ)‖+2
  have hm : 1 ≤ M := by unfold M;linarith only [norm_nonneg K,norm_nonneg (massDrift c), norm_nonneg (massDot y.S a),norm_nonneg γ,norm_nonneg (b/(2*γ))]
  have hm₀ := zero_lt_one.trans_le hm
  let T := 2*M
  have ht : M ≤ T := by unfold T;linarith
  have hk : ‖K‖ ≤ T := le_trans (by unfold M;linarith only [norm_nonneg (massDrift c), norm_nonneg (massDot y.S a),norm_nonneg γ,norm_nonneg (b/(2*γ))] : ‖K‖ ≤ M) ht
  have hd : ‖massDrift c‖ ≤ T := le_trans (by unfold M;linarith only [norm_nonneg K, norm_nonneg (massDot y.S a),norm_nonneg γ,norm_nonneg (b/(2*γ))] : ‖massDrift c‖ ≤ M) ht
  have hb : ‖massDot y.S a‖ ≤ T := le_trans (by unfold M;linarith only [norm_nonneg K, norm_nonneg (massDrift c),norm_nonneg γ,norm_nonneg (b/(2*γ))] : ‖massDot y.S a‖ ≤ M) ht
  have hγ : ‖γ‖ < M := by unfold M;linarith only [norm_nonneg K,norm_nonneg (massDrift c), norm_nonneg (massDot y.S a),norm_nonneg (b/(2*γ))]
  have hp : ‖b/(2*γ)‖ < M := by unfold M;linarith only [norm_nonneg K,norm_nonneg (massDrift c), norm_nonneg (massDot y.S a),norm_nonneg γ]
  have hc : ‖massDrift c‖ < M := by unfold M;linarith only [norm_nonneg K,norm_nonneg (massDot y.S a), norm_nonneg γ,norm_nonneg (b/(2*γ))]
  have hu : Continuous (massAt y.S c a) := by unfold massAt massDrift;fun_prop
  have hv := (hu.tendsto 0).norm
  rw [show massAt y.S c a 0 = massDrift c by simp [massAt]] at hv
  refine ⟨11*T^5,by unfold T;positivity,?_⟩
  have hx := ((move_limit hg b).norm.eventually (ge_mem_nhds hγ)).and
    (((ratio_limit hg b).norm.eventually (ge_mem_nhds hp)).and (hv.eventually (ge_mem_nhds hc)))
  filter_upwards [self_mem_nhdsWithin,hx.filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ h : ℝ in 𝓝 0, h < 1 from gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ h : ℝ in 𝓝 0, -1 < h from lt_mem_nhds (neg_neg_of_pos zero_lt_one)).filter_mono nhdsWithin_le_nhds]
      with h hne hh h₁ h₂
  intro z L hL hX hY
  have hL₀ := zero_le_one.trans hL
  have hs : h ≠ 0 := hne
  have hZ : ‖φ.sample W (i.ε*Real.exp (-h)) z‖ ≤ 2*L := by
    have he : φ.sample W (i.ε*Real.exp (-h)) z =
        h • quotient φ W i.ε h z + φ.sample W i.ε z := by
      rw [quotient,smul_inv_smul₀ hs,sub_add_cancel]
    rw [he,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ hX)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨h₂.le,h₁.le⟩)).trans hY
  have hu' {r B : ℝ} {x : FieldSample} (hr : ‖r‖ ≤ M) (h : ‖x‖ ≤ B) :
      ‖(r:ℂ) • torusMultiplication x‖ ≤ M*B := by
    refine (norm_smul_le (r:ℂ) (torusMultiplication x)).trans ?_
    rw [Complex.norm_real]
    exact mul_le_mul hr ((torusMultiplication_norm_le x).trans h) (norm_nonneg _) hm₀.le
  have hT : T*L=M*L+M*L := by unfold T;ring
  have hStep := step_norm (hm.trans ht) hL hk
    ((hu' hγ.le hX).trans (mul_le_mul_of_nonneg_right ht hL₀))
    ((hu' hh.1 hZ).trans_eq (by unfold T;ring)) hd (hh.2.2.trans ht)
    ((norm_add_le _ _).trans ((add_le_add (hu' hh.2.1 hX) (hu' hh.1 hY)).trans_eq hT.symm)) hb
  refine (norm_inner_le_norm _ _).trans ?_
  have hU : ‖unitVector‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  rw [hU,one_mul]
  exact (ContinuousLinearMap.le_of_opNorm_le _ hStep unitVector).trans_eq (by rw [hU,mul_one])
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

