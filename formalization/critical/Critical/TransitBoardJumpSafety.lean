import Critical.ScoreExclusion
import Critical.TransitFlatActive

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpSafety : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- The endpoint cap covers every insertion in the terminal fiber,
including the observations past the first incident face. -/
theorem full_exclusion (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : Screens W φ m 2 B (crudePrice m + 13)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A}
      {w : Input} (h : s.Room w), -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      Through (s.sample w.2.1) P (-β*A) R → h.Exclusion s.grid.k (crudePrice m) := by
  obtain ⟨l,hl,hr⟩ := ((uniform_closed W φ m 2 (by norm_num) d hb hT).and
    (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  filter_upwards [hr] with R hr
  filter_upwards [hr] with J hr
  obtain ⟨e,he,_⟩ := hl J
  filter_upwards [hr,hp J (rateAt l) e he] with A hu hp' s w h hw hs hc
  subst A
  let a := s.sample w.2.1
  have ha : a.i.length = -w.1 := s.at_length _
  have hw := hu a ha (s.valid hs)
  have heq : s.grid.k = a.r.k := (s.mesh_indices w.2.1).1
  have ht : s.grid.t = a.r.t := (s.mesh_indices w.2.1).2
  have hx : Face a (-β*(-w.1)) a.r.k := by
    refine ⟨le_rfl,?_⟩
    rw [← show a.r.logPoint a.r.k = -β*(-w.1) from final_radius a]
    exact a.r.arc_left _
  have hcap := (hc.near (by linarith only [hw.large]) hw.gap hx).1
  have hpr := hw.reliable.2 _ hx.bound hcap
  intro j hj i
  have hk : j < a.r.k := hj.trans_eq heq
  have ho : ObservedRecord W φ q m 2 B J (rateAt l) a j :=
    ⟨s.valid hs,fun l hl => hpr _ (hl.trans hk),fun l hl => hcap l (hl.trans_le hk)⟩
  obtain ⟨r,h₁,h₂,hr⟩ := h.included (v:=s) le_rfl rfl
    (fun t _ => congrFun ht t) hk ho i
  change r.p = a at h₁
  have hv : r.p.i.length = -w.1 := by rw [h₁,ha]
  refine (measureReal_mono hr).trans ((hp' r hv.ge (by rwa [h₁,h₂])).trans ?_)
  rw [hv,neg_mul]

theorem full_safe (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : Screens W φ m 2 B (crudePrice m + 13))
    (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) (R : ℝ) :
    ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State} {u : ℝ},
      Interior (s.sample x) P R u → Trajectory.Body.Safe β J A x →
      ∀ h : s.Room (-A,x,0),
      (ν₀).real (h.safe s.grid.k)ᶜ ≤ Real.exp (-(crudePrice m+2)*A) := by
  obtain ⟨R',hr,hR⟩ := ((full_exclusion d hh hb hδ hu hT hp).and
    (eventually_ge_atTop R)).exists
  obtain ⟨T,ht⟩ := hc
  filter_upwards [hr] with J hr
  filter_upwards [hr,eventually_ge_atTop T,eventually_ge_atTop |q.setup.loss.K|]
    with A ha hT hK s x u hi hx h
  refine h.safe_price le_rfl hK ?_ (ha h (neg_neg A) hx ?_)
  · have hlen : h.data.i.length = A := (record_length h.pos x).trans (neg_neg A)
    have hclip := ht h.data.i (hT.trans_eq hlen.symm) h.data.size.strength
    rw [hlen,show crudePrice m+2+1 = crudePrice m+3 by ring] at hclip
    exact hclip
  intro j hj t h' _
  exact (hi.bound j hj t h').le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (by norm_num)) (s.sample x).i.variance_pos.le)

end Gauge
end Critical.Shield.Method.Vary
