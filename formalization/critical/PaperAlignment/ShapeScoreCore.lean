import PaperAlignment.ShapeRadialInward
import PaperAlignment.ShapeScoreFinal
import Critical.ScoreExclusion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segMatchCap : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem match_for_cap {w u : ℝ} (hw : 0 < w) (hu : 0 < u) (he : w = u)
    (i : Fin (Seed.cover hw).some.n) :
    ∃ k : Fin (Seed.cover hu).some.n, (Seed.cover hw).some.center i = (Seed.cover hu).some.center k := by
  subst u
  exact ⟨i,rfl⟩

namespace Room
variable (h : s.Room w)
  {v : Gauge W φ m B (-w.1)} {κ : ℝ}

theorem capped_included (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (ht : ∀ l ≤ j+1, s.grid.t l = (v.sample w.2.1).r.t l)
    (hj : j < (v.sample w.2.1).r.k)
    (ho : CappedRecord W q m 2 B J κ φ (v.sample w.2.1) j)
    (i : Fin (s.grid.tiles j).n) :
    ∃ r : Visit (law P : Measure (Space Ω)) (CourseRange W φ m 2 B),
      r.p = v.sample w.2.1 ∧ r.j = j ∧ h.localFailure j i ⊆ (row r).failures (Shield.Frozen.margin m.H) := by
  let a := v.sample w.2.1
  have hh : s.grid.t (j+1) = a.r.t (j+1) := ht _ le_rfl
  obtain ⟨k,hk⟩ := match_for_cap (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (Real.sqrt_pos.mpr (a.r.pos (j+1))) (congrArg Real.sqrt hh) i
  have hc : (s.grid.tiles j).center i = (a.r.tiles j).center k := hk
  let r : Visit (law P : Measure (Space Ω)) (CourseRange W φ m 2 B) :=
    ⟨a,ho.1.origin,j,hj,k,fun p hp => (ho.2.1 p hp).safe⟩
  have hs := h.sync_course (v := v) hl he
  have hb : h.stage j = a.pre j := hs.phase j (fun l h => ht l (h.trans (Nat.le_succ j)))
  have ha : h.symbol = a.a := hs.symbol
  have hn : ⌊A⌋₊ = ⌊a.i.length⌋₊ := by rw [show a.i.length = -w.1 from v.at_length _,he]
  refine ⟨r,rfl,rfl,?_⟩
  rintro z ⟨x,hx,hf⟩
  rw [hc,hh] at hx
  have hs : Screen.Lower a.a (Screen.form ((a.pre j).A z)) (a.r.t (j+1)) (10*q.setup.δ) :=
    ((row r).spot z).gap
  have hd := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  refine ⟨x,hx,?_⟩
  refine Frozen.compare_margin a.a hd q.setup.small (a.r.pos _) (a.pre j) hs
    (m.probes (Real.sqrt (a.r.t (j+1)))) ?_
  unfold failure at hf
  dsimp only at hf
  rw [← h.decision_pick,hh,hb,ha,hn] at hf
  exact hf

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segCore : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Return.FinitePart (segment)
variable {ψ : UnitTorusMollifier}

theorem segment_cores (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : SegmentScreens W φ ψ m 2 B (crudePrice m + 13)) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1),
      Core W (segment φ ψ t₀ ht₀) m B J R N := by
  obtain ⟨l,hr⟩ := (segment_all_inward W φ ψ m 2 (by norm_num) d hh hb hδ hu hT).exists
  filter_upwards [hr] with R hr J
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((hr J (6*R) le_rfl).and (hp J (6*R)))
  filter_upwards [eventually_ge_atTop U] with N hN t₀ ht₀
  intro A s hn w h v hm hf hs y p hy hc
  let a := v.sample w.2.1
  have ha : a.i.length = -w.1 := v.at_length _
  have hn' := (hN.trans hn).trans hm
  obtain ⟨hu,hp'⟩ := hU _ hn'
  have hw := hu ht₀ a ha (v.valid hs)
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
  have ho : CappedRecord W q m 2 B J (6*R) (segment φ ψ t₀ ht₀) a j :=
    ⟨v.valid hs,fun l hl => hpr _ (hl.trans hj),fun l hl => hcap l (hl.trans_le hj)⟩
  obtain ⟨r,h₁,h₂,hr⟩ := h.capped_included (v := v) hm hf (fun t h => ht t (h.trans hj))
    (hj.trans_le hx.bound) ho i
  change r.p = a at h₁
  have hv : r.p.i.length = -w.1 := by rw [h₁,ha]
  refine (measureReal_mono hr).trans ((hp' ht₀ r hv.ge (by rwa [h₁,h₂])).trans ?_)
  rw [hv,neg_mul]
  have hpos : 0 ≤ crudePrice m + 13 := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hm hpos))

end Gauge
end Critical.Shield.Method.Vary
