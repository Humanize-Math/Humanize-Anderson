import Critical.ScoreSync
import Critical.RollingOrder

/-! The finite observation estimate is used only while the trajectory
stays under its cap, up to and excluding the measurement face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open Alarm.Selection

def Core (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) : Prop :=
  ∀ {A : ℝ} (s : Gauge W φ m B A), N ≤ A → ∀ {w : Input} (h : s.Room w)
    (v : Gauge W φ m B (-w.1)), A ≤ -w.1 → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    Trajectory.Body.Safe β J (-w.1) w.2.1 → ∀ {y : ℝ}, s.Shot y → y ≤ -β*(-w.1) →
    Through (v.sample w.2.1) P y R → h.Exclusion (s.grid.firstFace y) (crudePrice m)

theorem cores (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : Screens W φ m 2 B (crudePrice m + 13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m B J R N := by
  obtain ⟨l,hl,hr⟩ := ((uniform_closed W φ m 2 (by norm_num) d hb hT).and
    (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  filter_upwards [hr] with R hr
  filter_upwards [hr] with J hr
  obtain ⟨e,he,_⟩ := hl J
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hr.and (hp J (rateAt l) e he))
  filter_upwards [eventually_ge_atTop U] with N hN
  intro A s hn w h v hm hf hs y p hy hc
  let a := v.sample w.2.1
  have ha : a.i.length = -w.1 := v.at_length _
  have hn' := (hN.trans hn).trans hm
  obtain ⟨hu,hp'⟩ := hU _ hn'
  have hw := hu a ha (v.valid hs)
  have heq : s.startTime = a.τ := (h.sync_course (v := v) hm hf).start
  have hy' : y ≤ a.r.logPoint a.r.k := by rw [final_radius]; exact hy
  obtain ⟨hk,ht⟩ := s.grid.first_match a.r heq
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
    (p.arc.2.trans (s.grid.log_terminal _)) hy'
  have h₀ : a.r.logPoint 0 ≤ y := (s.start_order v hm).trans
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
  have hx : Face a y (s.grid.firstFace y) := by
    rw [hk]
    exact ⟨(a.r.first_spec h₀ hy').1,(a.r.first_spec h₀ hy').2⟩
  have hcap := (hc.near (by linarith only [hw.large]) hw.gap hx).1
  have hpr := hw.reliable.2 _ hx.bound hcap
  intro j hj i
  have ho : ObservedRecord W φ q m 2 B J (rateAt l) a j :=
    ⟨v.valid hs,fun l hl => hpr _ (hl.trans hj),fun l hl => hcap l (hl.trans_le hj)⟩
  obtain ⟨r,h₁,h₂,hr⟩ := h.included (v := v) hm hf (fun t h => ht t (h.trans hj))
    (hj.trans_le hx.bound) ho i
  change r.p = a at h₁
  have hv : r.p.i.length = -w.1 := by rw [h₁,ha]
  refine (measureReal_mono hr).trans ((hp' r hv.ge (by rwa [h₁,h₂])).trans ?_)
  rw [hv,neg_mul]
  have hpos : 0 ≤ crudePrice m + 13 := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hm hpos))

end Gauge
end Critical.Shield.Method.Vary
