import Critical.TransitCloudScaled

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitCloudSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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

private theorem density_patch (d : Shield.Density) {r : ℝ} (hr : 0 < r)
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



private theorem score_price {n : ℕ} [NeZero n] (x u : Fin n → ℝ) :
    ‖fderiv ℝ score x u‖ ≤ ‖u‖ := by
  have hl : LipschitzWith 1 (score (m := n)) := LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]
    exact score_stable a b fun i => (norm_le_pi_norm (a-b) i)
  have he : ‖fderiv ℝ score x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ score x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)

private theorem first_price {L H : ℝ} (hL : 0 ≤ L) (hs : Switch L) (hh : 0 < H)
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

private theorem activate_price {L : ℝ} (hL : 0 ≤ L) (hs : Switch L)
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


def responseGain (m : Method q.setup) :=
  (2*switch_exists.choose)*(switch_exists.choose/m.H)

theorem responseGain_nonneg (m : Method q.setup) : 0 ≤ responseGain m := by
  have hh := m.pos
  have hL := switch_exists.choose_spec.1
  unfold responseGain
  positivity

theorem Room.local_sensor (h : s.Room w) (z : ℕ → Ω) (v : Input) (V : UnitTorusOperator)
    {M : ℝ} (hm : 0 ≤ M) (x : UnitTorus)
    (hu : ∀ y, dist y x ≤ Real.sqrt (s.grid.t (j+1)) → ‖h.vectorRate j z v V y‖ ≤ M) :
    |h.maskRate j z v V x| ≤ responseGain m * M := by
  let L := switch_exists.choose
  have hL : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have hh := m.pos
  rw [← Real.norm_eq_abs,Room.maskRate,responseGain,mul_assoc]
  refine (activate_price hL hs _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (density_patch m.d _ (by positivity) x ?_) (by positivity))
  intro y hy
  exact (first_price hL hs hh _ _).trans
    (mul_le_mul_of_nonneg_left ((score_price _ _).trans (hu y hy)) (by positivity))

end Gauge
end Critical.Shield.Method.Vary
