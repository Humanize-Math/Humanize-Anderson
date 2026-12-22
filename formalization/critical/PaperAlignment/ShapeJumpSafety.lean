import PaperAlignment.ShapeDriftControl
import PaperAlignment.ShapeScoreCore
import PaperAlignment.ShapeDriftInitial
import Critical.SpatialRestartExclusion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpSafety : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem shape_guarded {Y : ℝ} (hY : 0 ≤ Y) (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hp : SegmentScreens W φ ψ m 2 B (Y + 13)) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1),
      GuardedCore W (segment φ ψ t₀ ht₀) m B J R N Y := by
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
  have hpos : 0 ≤ Y + 13 := by linarith only [hY]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hm hpos))


theorem shape_safe {Y : ℝ} (hY : 0 ≤ Y) (d : Family m) (hh : 103 < m.H)
    (hb : 0 < B) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hclip : Alarm.OffBall.SegmentClipping W φ ψ (Y+2) (B/2))
    (hp : SegmentScreens W φ ψ m 2 B (Y+13)) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ᶠ A in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0:ℝ) 1),
      ∀ {s : Gauge W (segment φ ψ t₀ ht₀) m B A} {w : Input} (h : s.Room w),
      -w.1 = A → Trajectory.Body.Safe β J A w.2.1 → Through (s.rolling A w.2.1) P (-A/100) R →
        ∀ {t : ℝ} (_ : s.Shot t), t ≤ -A/100 →
          (ν₀).real (h.safe (s.grid.firstFace t))ᶜ ≤ Real.exp (-(Y+2)*A) := by
  obtain ⟨T,hT'⟩ := hclip
  filter_upwards [shape_guarded hY d hh hb hδ hu hT hp] with R hc J
  filter_upwards [hc J,eventually_ge_atTop |q.setup.loss.K|,eventually_ge_atTop T]
    with A ha hA ht₁ t₀ ht₀ s w h hw hx hy t p ht
  subst A
  refine h.safe_price (D:=Y) p.bound hA ?_ (ha ht₀ s le_rfl h s le_rfl rfl hx p ?_ ?_)
  · have hl := (record_length h.pos w.2.1).ge
    have hc' := hT' _ (ht₁.trans hl) h.data.size.strength ht₀
    refine hc'.trans (Real.exp_le_exp.mpr ?_)
    rw [show Y+2+1 = Y+3 by ring]
    exact mul_le_mul_of_nonpos_left hl (by linarith only [hY])
  · linarith only [ht,s.pos,mul_le_mul_of_nonneg_right hu s.pos.le]
  rw [s.rolling_at_base] at hy
  exact fun i hi z hz hd => hy i hi z hz (hd.trans ht)

end Gauge
end Critical.Shield.Method.Vary
