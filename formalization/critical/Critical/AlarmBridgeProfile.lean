import Critical.AlarmBridgeRestore
import Critical.SpatialStage

/-! A spatial estimate at a physical mass supplies the required fourth
moment for every insertion scale, including the first one. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeProfileInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 255000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace MassRay
variable (b : MassRay W φ m B N) {c v : ℝ} {k : ℕ}

private theorem small_time {t : ℝ} (ht : t ≤ Real.exp (-2*β*N))
    (h : 48 ≤ Real.exp (β*N)) : 24*Real.sqrt t ≤ 1/2 := by
  have hh : Real.sqrt t ≤ Real.exp (-(β*N)) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,ht.trans_eq ?_⟩
    rw [sq,← Real.exp_add]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 24)).trans ?_
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [h]

theorem sufficient (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ (b : MassRay W φ m B N) {c : ℝ}, |c| ≤ 2*Real.exp (2*N) →
    ∀ {y : Contact (Space Ω) β}, Reset.Solution (b.courseAt c) b.r.k (b.r.logPoint b.r.k) y →
    Spatial.Estimate (supply P) y.response (b.courseAt c).τ β N → b.smoothFourth c := by
  filter_upwards [Reset.expected_fourth q.beta (2/β),Reset.eventually_poly q.beta 0 48]
    with N he hu
  rw [pow_zero,mul_one] at hu
  intro b c hc y hy hs k hk
  have hp := b.r.pos (k+1)
  have hn := b.start.good.2.1.1
  have h₁ : 1 ≤ (⌊b.p.i.length⌋₊:ℝ) := by
    exact_mod_cast (show 0 < ⌊b.p.i.length⌋₊ from by exact_mod_cast hn)
  have ht := (div_le_self hp.le (one_le_pow₀ h₁ (n:=2))).trans (b.r.unit (k+1) hk)
  have hl := (Nat.floor_le b.p.i.length_pos.le).trans b.p.size.length.le
  have hi := b.r.first (k+1) hk
  have hb := (Spatial.terminal_micro b.start.hb b.start.hl b.start.bottom b.p.size.length).trans hi
  have hm : (b.courseAt c).τ ≤ 9 * b.r.t (k+1) := hi.trans (by linarith only [hp])
  have hr := Reset.enlarge_estimate hs hp hm (small_time (b.r.last (k+1) hk) hu)
  exact b.restore_fourth hc hy ht (he hp hn ht hl hb y.response_meas hy.response hr)

end MassRay

namespace Gauge
variable {A R u c : ℝ} {a : Course (Space Ω) m} {x : State}

private theorem final_near (ha : 5*R ≤ A) (hi : Interior a P R u) :
    nearCap a P (A*a.i.variance) (coupling a.i.strength a.i.ε) a.r.k
      (a.r.logPoint a.r.k) := by
  have hh (i : ℕ) (h : i ≤ a.r.k) (t : ℝ) (ht : t ∈ a.r.arc i) :=
    (hi.bound _ h t ht).trans_le (mul_le_mul_of_nonneg_right ha a.i.variance_pos.le)
  exact ⟨fun i h => hh i h.le,fun t ht _ => hh _ le_rfl t ht,
    (hh _ le_rfl _ (a.r.arc_left _)).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

private theorem solution (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J N x) :
    ∃ y : Contact (Space Ω) β, Reset.Solution (s.sample x) (s.sample x).r.k
      ((s.sample x).r.logPoint (s.sample x).r.k) y := by
  rw [(s.at_body hx).same.1,(s.at_body hx).same.2.1]
  exact Reset.actual_solution s hx le_rfl (s.grid.arc_left _)

theorem final_fourth (h : Reset.Control W φ m B J A) (ha : 5*R ≤ A) :
    ∀ᶠ N in atTop, ∀ (s : Gauge W φ m B N) {x : State} (hx : Trajectory.Body.Safe β J N x)
      {c u : ℝ}, Trajectory.Body.Safe β J N (c,x.2) →
      Interior (s.sample (c,x.2)) P R u → (s.massRay hx).smoothFourth c := by
  filter_upwards [MassRay.sufficient W φ m B,h.estimate] with N hf he
  intro s x hx c u hc hi
  obtain ⟨y,hy⟩ := solution s hc
  have hs := he s hc ⟨le_rfl,(s.sample _).r.arc_left _⟩ hi.trusted (final_near ha hi) y hy
  rw [s.on_ray hx hc.mass] at hy hs
  exact hf (s.massRay hx) hc.mass hy hs

end Gauge
end Critical.Shield.Method.Vary

