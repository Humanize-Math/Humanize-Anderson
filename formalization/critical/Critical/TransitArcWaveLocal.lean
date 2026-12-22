import Critical.TransitArcWaveInner

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPlaneGapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Tangent LinearFlow LinearFlow.Meter TwoLoop.Physical Strip Alarm.OffBall
local notation "t₀" => radiusTime y
local notation "m₀" => refSum (radiusTime y) 0 (0:Grid 4)
variable {n : ℕ}


open TwoLoop.Return
variable {k : Grid 4} {t : ℝ}


local notation "E₀" => UnitTorusL2
local notation "μ" => (volume : Measure UnitTorus)
variable {R : ℝ} {a : UnitTorus}


def phaseCost (β : ℝ) := 2+4096*(1/β+1)

theorem phaseCost_pos (h : 0 < β) : 0 < phaseCost β := by unfold phaseCost; positivity

theorem phase_estimate (ha : 1 ≤ A) (hs : 0 < t) (ht : t ≤ 1) (hk : lowProbe k)
    {f : E₀} (hf : ‖f‖ ≤ t/β)
    {u : UnitTorusDomain} (hu : Screen.Supported u (testing (A^2*Real.sqrt t) a))
    (hh : ‖f - (u:E₀)‖ ≤ t*(t*Real.sqrt t)) :
    ‖⟪dif k a,f⟫_ℂ‖ ≤ phaseCost β*A^6*t^2*Real.sqrt t := by
  have ha' := zero_lt_one.trans_le ha
  have hr := Real.sqrt_pos.mpr hs
  have he : t*Real.sqrt t ≤ 1 := mul_le_one₀ ht hr.le (Real.sqrt_le_one.mpr ht)
  have hv : ‖(u:E₀)‖ ≤ (1/β+1)*t := by
    have hl := norm_sub_le_norm_sub_add_norm_sub (u:E₀) f 0
    rw [sub_zero,sub_zero,norm_sub_rev (u:E₀) f] at hl
    rw [div_eq_mul_inv] at hf ⊢
    linarith only [hl,hf,hh,mul_le_of_le_one_right hs.le he]
  have hl := (phase_inner (by positivity) hk hu).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [show 256*(A^2*Real.sqrt t)*(4*(A^2*Real.sqrt t))^2 = 4096*A^6*t*Real.sqrt t by
    rw [mul_pow,mul_pow,Real.sq_sqrt hs.le];ring] at hl
  have hx := norm_sub_le_norm_sub_add_norm_sub ⟪dif k a,f⟫_ℂ ⟪dif k a,(u:E₀)⟫_ℂ 0
  rw [sub_zero,sub_zero,← inner_sub_right] at hx
  have hy := (norm_inner_le_norm (𝕜:=ℂ) (dif k a) (f - (u:E₀))).trans
    (mul_le_mul (phase_size _ _) hh (norm_nonneg _) (by norm_num))
  unfold phaseCost
  linarith only [hx,hl,hy,le_mul_of_one_le_left
    (by positivity : 0 ≤ t^2*Real.sqrt t) (one_le_pow₀ (n:=6) ha)]

variable (hj : s.grid.firstFace y < s.grid.k) {U : ℝ} (hu : 0 ≤ U)
    (hu' : U ≤ (h.contact p.bound p.arc).S*Real.sqrt (h.contact p.bound p.arc).S)
    (hr : s.IsoRitz h hj p.arc U)

include hu hu' hr in
theorem phase_local (hk : lowProbe k) (z : ℕ → Ω) (f : E₀) (hf : ‖f‖ ≤ 1)
    (hp : ‖Decay.weight (screeningDistanceWeight a (Real.sqrt (a₀).S) 1) f‖ ≤ Real.exp 5) :
    ‖⟪dif k a,(a₀).fixedG z f⟫_ℂ‖ ≤ phaseCost (β/2)*A^6*(a₀).S^2*Real.sqrt (a₀).S := by
  have hδ := half_pos q.beta
  have hS := (a₀).positive
  obtain ⟨u,h₁,h₂⟩ := h.fixed_ritz_close hj p.arc z
    (mul_nonneg hδ.le (sq_nonneg _)) (hr z a f hp)
  rw [mul_div_cancel_left₀ _ hδ.ne',Real.sqrt_sq hu] at h₂
  refine phase_estimate (by linarith only [s.large]) hS (h.shot_unit hj p.arc) hk ?_ h₁
    (h₂.trans (mul_le_mul_of_nonneg_left hu' hS.le))
  exact (((a₀).fixedG z).le_of_opNorm_le ((a₀).fixed_spec h.near q.short z).2 f).trans
    (mul_le_of_le_one_right (div_nonneg hS.le hδ.le) hf)

end Gauge.Shot
end Critical.Shield.Method.Vary
