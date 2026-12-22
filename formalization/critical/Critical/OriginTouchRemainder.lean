import Critical.OriginTouchLocal

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchRemainderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchRemainderTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable (ψ : UnitTorusMollifier) {l g s K : ℝ} {Λ : Ω → ℝ} 

variable {U' : Ω → H}

/-- A spatially localized vector with a random envelope. -/
structure Tail (Λ : Ω → ℝ) (U : Ω → H) (x : UnitTorus) (A w B κ : ℝ) : Prop where
  size : ∀ z, ‖U z‖ ≤ w^2*B*Λ z
  short : ∀ z, ∃ d : H, Inside d x (A*w/4) ∧ ‖d‖ ≤ ‖U z‖ ∧
    ‖U z-d‖ ≤ w^2*B*Λ z*Real.exp (-(κ*A))

theorem interaction (hl : Bulk P Λ A) (hb : 0 ≤ B)
    (hu : Tail Λ U x A w B κ) (hv : Tail Λ U' x' A w B κ)
    (ht : ∀ z, ‖T z‖ ≤ Λ z) (hr : Rare P T A w)
    (hf : Fourth P U C) (hg : Fourth P U' D)
    (hm : Measurable X) (hx : ∀ z, w^2*‖X z‖ = ‖⟪U z,T z (U' z)⟫_ℂ‖)
    (hw : 0 < w) {M : ℝ}
    (hc : C+D + (w^2*B)^2*(Real.exp (-(κ*A))*A^6 + A^6*(A^64)⁻¹) ≤ w^2*M) :
    RMS P X M := by
  obtain ⟨E,he,hp,he'⟩ := hr x'
  let e := Real.exp (-(κ*A))
  let Y := fun z => Λ z^3
  have hh := ((hl.third.scale (Real.exp_pos (-(κ*A))).le).add
    (hl.rare he (by positivity) hp)).scale (sq_nonneg (w^2*B))
  refine second_of ((Modulation.Energy.add hf hg).add hh) hm ?_ (sq_pos_of_pos hw) hc
  intro z
  have hl' := hl.nonneg z
  have ht' := ht z
  have hs : ‖U z‖*‖U' z‖ ≤ ‖U z‖^2+‖U' z‖^2 := by
    nlinarith only [sq_nonneg (‖U z‖-‖U' z‖),sq_nonneg (‖U z‖+‖U' z‖)]
  rw [hx]
  change ‖⟪U z,T z (U' z)⟫_ℂ‖ ≤ ‖U z‖^2 + ‖U' z‖^2 +
    (w^2*B)^2*(e*Y z + E.indicator Y z)
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hu.size z)
      (((T z).le_of_opNorm_le ht' _).trans (mul_le_mul_of_nonneg_left (hv.size z) hl'))
      (norm_nonneg _) (by positivity)).trans ?_)
    refine le_trans (b := (w^2*B)^2*Y z) (le_of_eq (by unfold Y;ring)) ?_
    have he₀ : 0 ≤ e*Y z := by unfold e Y;positivity
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he₀) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  obtain ⟨d,hd,hd',hd₀⟩ := hv.short z
  rw [Set.indicator_of_not_mem hz,add_zero]
  have h₀ : ‖⟪U z,T z d⟫_ℂ‖ ≤ ‖U z‖^2 + ‖U' z‖^2 :=
    (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      ((he' z hz hd).trans hd') (norm_nonneg _)).trans hs)
  rw [show T z (U' z) = T z d + T z (U' z-d) by rw [map_sub,add_sub_cancel],
    inner_add_right]
  refine (norm_add_le _ _).trans (add_le_add h₀ ((norm_inner_le_norm _ _).trans ?_))
  refine (mul_le_mul (hu.size z) (((T z).le_of_opNorm_le ht' _).trans
    (mul_le_mul_of_nonneg_left hd₀ hl')) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold Y e
  ring

def rest (γ : ℝ) (f : H) (z : Ω) :=
  liftOp y z f-wave φ W i y γ f z

theorem rest_meas (γ : ℝ) (f : H) : Measurable (rest φ W i y γ f) :=
  (lift_meas y f).sub (wave_meas φ W i y γ f)

theorem cut_sub (f g : H) (x : UnitTorus) (R : ℝ) :
    cut x R (f - g) = cut x R f - cut x R g := by
  apply Lp.ext
  filter_upwards [cut_ae x R (f-g),cut_ae x R f,cut_ae x R g,
    Lp.coeFn_sub (cut x R f) (cut x R g),Lp.coeFn_sub f g] with a h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃]
  by_cases h : a ∈ Shield.testing (R/4) x
  · rw [Set.indicator_of_mem h,h₅,Pi.sub_apply,Set.indicator_of_mem h,Set.indicator_of_mem h]
  · simp [h]

end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

