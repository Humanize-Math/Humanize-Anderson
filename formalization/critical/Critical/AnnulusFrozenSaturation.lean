import Critical.AnnulusFrozenCeiling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenSaturationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator

local notation "n₀" => (⌊A⌋₊:ℝ)


private theorem admissible_patch (d : Shield.Density) {r : ℝ} (hr : 0 < r)
    {F : UnitTorus → ℝ} {M : ℝ} (hm : 0 ≤ M) (x : UnitTorus)
    (hf : ∀ y, dist y x ≤ r → ‖F y‖ ≤ M) : ‖d.spread hr F x‖ ≤ M := by
  by_cases hi : Integrable (fun y => F y • d.sectionAt hr y) volume
  · have hc : Continuous (fun y => d.ρ hr (x,y)) :=
      (d.continuous hr).comp (continuous_const.prodMk continuous_id)
    have hρ := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    change ‖ContinuousMap.evalCLM ℝ x (d.spread hr F)‖ ≤ _
    rw [Shield.Density.spread,← (ContinuousMap.evalCLM ℝ x).integral_comp_comm hi]
    refine (norm_integral_le_integral_norm _).trans ?_
    have he : M = ∫ y, M * d.ρ hr (x,y) ∂volume := by
      rw [integral_const_mul,d.unit,mul_one]
    refine le_trans ?_ he.ge
    refine integral_mono ((ContinuousMap.evalCLM ℝ x).integrable_comp hi).norm
      (hρ.const_mul M) ?_
    intro y
    change ‖F y * d.ρ hr (x,y)‖ ≤ M * d.ρ hr (x,y)
    rw [norm_mul,Real.norm_of_nonneg (d.nonneg hr x y)]
    rcases le_or_gt (dist y x) r with hy|hy
    · exact mul_le_mul_of_nonneg_right (hf y hy) (d.nonneg hr x y)
    rw [d.support hr x y (by rwa [dist_comm]),mul_zero,mul_zero]
  · rw [Shield.Density.spread,integral_undef hi,ContinuousMap.zero_apply,norm_zero]
    exact hm



private theorem admissible_score {n : ℕ} [NeZero n] (x u : Fin n → ℝ) :
    ‖fderiv ℝ score x u‖ ≤ ‖u‖ := by
  have hl : LipschitzWith 1 (score (m := n)) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    exact score_stable a b fun i => (norm_le_pi_norm (a-b) i)
  have he : ‖fderiv ℝ score x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ score x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)

private theorem admissible_first {L H : ℝ} (hL : 0 ≤ L) (hs : Switch L) (hh : 0 < H)
    (x u : ℝ) : ‖fderiv ℝ (first H) x u‖ ≤ L/H*‖u‖ := by
  have hl : LipschitzWith ⟨L/H,by positivity⟩ (first H) :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hh]
      change L*(|a-b|/H) ≤ L/H*|a-b|
      exact le_of_eq (by ring)
  have he : ‖fderiv ℝ (first H) x‖ ≤ L/H := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ (first H) x).le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

private theorem admissible_activate {L : ℝ} (hL : 0 ≤ L) (hs : Switch L)
    (η f g : C(UnitTorus,ℝ))
    (x : UnitTorus) : ‖activateRate η f g x‖ ≤ 2*L*‖g x‖ := by
  have hl : LipschitzWith ⟨2*L,by positivity⟩ ψ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      change L*(2*|a-b|) ≤ 2*L*|a-b|
      exact le_of_eq (by ring)
  let y := f x + Shield.j₀ (η x)
  have he : ‖fderiv ℝ ψ y‖ ≤ 2*L := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ ψ y).le_opNorm (g x)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))



theorem capped_rate (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op) (x : UnitTorus) :
    |h.maskRate j z v D x| ≤ responseGain m * (2*(2*m.H+1+1)*
      formPrice τ (δ₀) (q.setup.potential/s.startTime) v D) := by
  let L := switch_exists.choose
  have hL : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have hh := m.pos
  have hR := formPrice_nonneg (s.grid.pos (j+1)) (mul_pos (by norm_num : (0:ℝ)<10) q.setup.pos)
    (div_nonneg q.setup.bound s.startTime_pos.le) v D
  rw [← Real.norm_eq_abs,maskRate,responseGain,mul_assoc]
  refine (admissible_activate hL hs _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (admissible_patch m.d _ (by positivity) x ?_) (by positivity))
  intro y _
  rcases le_or_gt (2*m.H) (score (h.vector j z y)) with h₁|h₁
  · have hm : IsLocalMax (first m.H) (score (h.vector j z y)) := by
      refine .of_forall fun _ => ?_
      rw [first_on hh h₁]
      exact Real.smoothTransition.le_one _
    rw [outputRate,hm.fderiv_eq_zero,ContinuousLinearMap.zero_apply,norm_zero]
    positivity
  refine (admissible_first hL hs hh _ _).trans
    (mul_le_mul_of_nonneg_left ((admissible_score _ _).trans ?_) (by positivity))
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  rw [Real.norm_eq_abs]
  exact h.capped_slope hj z v D _ _ (by
    change h.vector j z y i ≤ 2*m.H+1
    linarith only [h₁,score_lower (h.vector j z y) i])

end Room
end Gauge
end Critical.Shield.Method.Vary

