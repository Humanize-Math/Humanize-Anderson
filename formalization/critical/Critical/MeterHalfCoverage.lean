import Critical.MeterHalfScreen
import Critical.TransitGateActual
import Critical.ScoreBoundary

/-! On the longer mesh the smallness estimate uses the original
layer width and the halved terminal exponent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance halfCoresFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem cores_budget (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hT : TalentiSharpSobolev4) (hp : Screens W φ m 2 B (crudePrice m + 13))
    (hK : 1 ≤ K) (hm : 1 < (β/6)^(1/4:ℝ)*K)
    (hk : 8*(10*q.setup.δ)*K < 1/100) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m B J R N := by
  obtain ⟨l,hl⟩ := (uniform_closed W φ m 2 (by norm_num) d hb hT).exists
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt l)+1)),
    eventually_ge_atTop (40:ℝ)] with R hR hr
  filter_upwards [Vary.large_height φ (rateAt l) q.beta (2*R)] with J hJ
  obtain ⟨e,he,hmean⟩ := hl J
  have hA : 6*R ≤ (rateAt l).height φ β J := by linarith only [hJ,hr]
  have hi := inward (by norm_num) hb d hh hK hk hT he (hmean K hm)
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hi.and (hp J (rateAt l) e he))
  filter_upwards [eventually_ge_atTop U] with N hN
  intro A s hn w h v hm hf hs y p hy hc
  let a := v.sample w.2.1
  have ha : a.i.length = -w.1 := v.at_length _
  have hn' := (hN.trans hn).trans hm
  obtain ⟨hu,hp'⟩ := hU _ hn'
  have hw := hu a ha (v.valid hs) R hR hr hA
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


theorem half_cores (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : Screens W φ m.half 2 B (crudePrice m.half + 13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Core W φ m.half B J R N := by
  obtain ⟨K,hK,hm,hk⟩ := capacity_half q.beta hu
  refine cores_budget d.half hh hb hT hp hK hm ?_
  have h := mul_le_mul_of_nonneg_right
    (by linarith only [hδ] : 8*(10*q.δ) ≤ 8*(10*β)) (zero_le_one.trans hK)
  change 8*(10*q.δ)*K < 1/100
  unfold Critical.Shield.Frozen.margin at hk
  linarith only [hk,h]

theorem half_covered (d : Family m) (hh : 103 < m.H) (hb : 0 < B)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : Screens W φ m.half 2 B (crudePrice m.half + 13))
    (hg : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m B J R N) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Covered W φ m.half B J R N := by
  have he : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop (by norm_num)
  filter_upwards [hg,he.eventually (half_cores d hh hb hδ hu hT hp)] with R hg hc
  filter_upwards [hg,hc,eventually_gt_atTop (0:ℝ)] with J hg hc hj
  filter_upwards [hg,hc,eventually_gt_atTop (64*J)] with N hg hc hn
  exact ⟨hc,hg.have_gauges,hg.switches,by linarith only [hg.radius],hj,hn⟩

end Gauge
end Critical.Shield.Method.Vary
