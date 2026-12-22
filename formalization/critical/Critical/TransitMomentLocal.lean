import Critical.TransitMomentStable

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Strip

theorem unit_inner (f : UnitTorusL2) :
    ‖⟪unitVector,f⟫_ℂ‖ ≤ ‖f‖ := by
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [show ‖unitVector‖ = 1 from (torusOperatorMode_orthonormal 1).norm_eq_one _,one_mul]

theorem local_inner {x : UnitTorus} {R : ℝ} (hr : 0 < R)
    {u : UnitTorusDomain} (hu : Screen.Supported u (testing R x)) :
    ‖⟪unitVector,(u:UnitTorusL2)⟫_ℂ‖ ≤ (4*R)^2*‖(u:UnitTorusL2)‖ := by
  let E := Metric.ball x (2*R)
  have he : MeasurableSet E := measurableSet_ball
  have hh : ⟪unitVector,(u:UnitTorusL2)⟫_ℂ = ⟪piece E he,(u:UnitTorusL2)⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Alarm.Mass.unit_ae,piece_ae E he,hu] with y hy hp hv
    by_cases hz : y ∈ E
    · rw [hy,hp,indicator_of_mem hz]
    have hn : y ∉ testing R x := fun he' => hz (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp he') (by linarith only [hr])))
    rw [hv hn,inner_zero_right,inner_zero_right]
  rw [hh]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [piece_sq,← pow_mul]
  exact (ball_upper x (by positivity : 0 < 2*R)).trans_eq (by ring)

def slotConst (β : ℝ) := 1+16*(1/β+1)

theorem slotConst_pos (hb : 0 < β) : 0 < slotConst β := by unfold slotConst; positivity

theorem slot_estimate {f : UnitTorusL2} {x : UnitTorus} {S : ℝ}
    (ha : 1 ≤ A) (hs : 0 < S) (hs' : S ≤ 1) (hf : ‖f‖ ≤ S/β)
    {u : UnitTorusDomain} (hu : Screen.Supported u (testing (A^2*Real.sqrt S) x))
    (hh : ‖f - (u:UnitTorusL2)‖ ≤ S*S) :
    ‖⟪unitVector,f⟫_ℂ‖ ≤ slotConst β*A^4*S^2 := by
  have ha' := zero_lt_one.trans_le ha
  have hv : ‖(u:UnitTorusL2)‖ ≤ (1/β+1)*S := by
    rw [norm_sub_rev] at hh
    have hl := norm_sub_le_norm_sub_add_norm_sub (u:UnitTorusL2) f 0
    rw [sub_zero,sub_zero] at hl
    rw [div_eq_mul_inv] at hf ⊢
    linarith only [hl,hf,hh,
      mul_le_of_le_one_right hs.le hs']
  have hl := (local_inner (by positivity) hu).trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
  rw [show (4*(A^2*Real.sqrt S))^2 = 16*A^4*S by
    rw [mul_pow,mul_pow,Real.sq_sqrt hs.le];ring] at hl
  have ht := norm_sub_le_norm_sub_add_norm_sub ⟪unitVector,f⟫_ℂ
    ⟪unitVector,(u:UnitTorusL2)⟫_ℂ 0
  rw [sub_zero,sub_zero,← inner_sub_right] at ht
  unfold slotConst
  linarith only [ht,hl,(unit_inner _).trans hh,
    le_mul_of_one_le_left (sq_nonneg S) (one_le_pow₀ (n := 4) ha)]

end Strip

open Strip

namespace Room

variable (h : s.Room w) {y : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
local notation "c₀" => h.contact hj.le hy
local notation "t₀" => Contact.S (h.contact hj.le hy)
local notation "γ" => 10*q.setup.δ

theorem slot_local {U : ℝ} (hu : 0 ≤ U) (hu' : U ≤ t₀) (hr : s.SlotRitz h hj hy U)
    (z : ℕ → Ω) (x : UnitTorus) (f : UnitTorusL2) (hf : ‖f‖ ≤ 1)
    (hp : ‖Decay.weight (screeningDistanceWeight x (Real.sqrt t₀) 1) f‖ ≤ Real.exp 5) :
    ‖⟪unitVector,(c₀).G z f⟫_ℂ‖ ≤ slotConst β*A^4*t₀^2 := by
  have hδ : 0 < γ := mul_pos (by norm_num) q.setup.pos
  have hS := (c₀).positive
  obtain ⟨u,h₁,h₂⟩ := h.shot_ritz hj hy z (mul_nonneg hδ.le (sq_nonneg _)) (hr z x f hp)
  rw [mul_div_cancel_left₀ _ hδ.ne',Real.sqrt_sq hu] at h₂
  refine slot_estimate (by linarith only [s.large]) hS (h.shot_unit hj hy) ?_ h₁
    (h₂.trans (mul_le_mul_of_nonneg_left hu' hS.le))
  exact (((c₀).G z).le_of_opNorm_le ((c₀).solve z).choose_spec.2 f).trans
    (mul_le_of_le_one_right (div_nonneg hS.le q.beta.le) hf)

end Room

end Gauge
end Critical.Shield.Method.Vary
