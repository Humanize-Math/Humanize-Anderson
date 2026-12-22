import Critical.TangentDuoPanelTickets
import Critical.TangentDuoTiming
import Critical.TangentDuoRouteJump

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPanelLoadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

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

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}


open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
local notation "PT" => UnitTorus × UnitTorus

theorem SensorSetup.suffix_jump {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0,
    ∀ θ : ℝ, 0 < θ → ∀ t f : ℕ, 1 ≤ f →
    ∀ᶠ N in atTop, ∀ {A M C D₀ σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A → CommonDecision d.room.self_of_nhds → (-A,x,0) ∈ Plate β J A →
      Regime C A θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      let H := duoScale N σ
      let E := toMeasurable ν₀ (d.room.self_of_nhds.cloud (s.grid.firstFace (-β*A)) n
        (f+2+2*(4*n)))
      ∀ i < p.grid.part.count,
        (e ≠ 0 → p.PanelHistory i X (0,e,0) a H (t+Even.offsetDegree χ A) f n u
          (frozenExponent q m.H K) E) →
        ∀ y : PT, Capped ((ν₀).restrict (d.room.self_of_nhds.safe
          (s.grid.firstFace (p.grid.atTime (i+1))))) 128 (p.insertionRow i X y) (reserve A H) := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have hu : 0 ≤ u := by linarith only [g.large,historyExponent_nonneg m]
  filter_upwards [terminal_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hg,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),
    panel_survey W φ m hB family (frozenExponent_nonneg m K) hu g.motion g.restart hT hh
      hδ hβ hg] with R hc hs hp
  filter_upwards [hc,ht.eventually hs,hp,eventually_ge_atTop (0:ℝ)] with J hc hs hp hJ
  obtain ⟨n,hn,χ,hχ,hp⟩ := hp
  refine ⟨n,hn,χ,hχ,?_⟩
  intro θ hθ t f hf
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hc.and (hs.and ((hp (f+2+2*(4*n))).and
    (panel_history_price g hd family hnorm hh hB hβ hθ hχ t f n hf))))
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N h₀ hN h₂
  intro A M C D₀ σ x s d p hD hdc hP hr hg hq hrun b r v L hσ hm hL hl e X a H E i hi hhistory
  obtain ⟨hc,hs,hp,ht⟩ := hS A (h₀.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨hH,hv,_,ha⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  have hH₀ : 0 ≤ H := hσ.le.trans hH
  have hfwd : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  have hshort : shortSize s (forward (Tangent.Radii.radius A A θ 0) x.2.1 X) ≤ A^9*H := by
    rw [hfwd]
    have hx := (d.compensate_arc hσ hm hL hl hJ h₂).2.2
    have h₁ := s.scheduled d.fit d.small (Nat.zero_le (Tangent.Radii.count N A θ))
    have ht : s.startTime ≤ (Tangent.Radii.radius N A θ 0)^2 := by
      have hu := (s.grid.onArc h₁.bound h₁.arc).before
      change s.grid.t _ ≤ RealAxis.HeatSymbol.time (-Real.log (Tangent.Radii.radius N A θ 0)) at hu
      rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos (Nat.zero_le _))] at hu
      exact s.grid.start.ge.trans ((s.grid.increasing (Nat.zero_le _) h₁.bound).trans hu)
    simp only [Readings.size,compensation,Tangent.expense,abs_zero,zero_mul,zero_add,abs_norm,
      abs_mul,abs_of_nonneg (sq_nonneg (Tangent.Radii.radius N A θ 0)),abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
    refine le_trans ?_ (le_mul_of_one_le_left hH₀ (one_le_pow₀ (by linarith only [s.large])))
    change ‖(0:ℝ)‖ + s.startTime*‖e.1‖ + ‖e.2.1‖ + ‖e.2.2‖ ≤ H
    rw [norm_zero,zero_add,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [hx,mul_le_mul_of_nonneg_right ht (abs_nonneg e.1),abs_nonneg e.2.1]
  refine ht p hD hdc hs₀ (hs _ hs' hrun)
    (fun j hj => hc _ p.room hP hq' hrun _ (p.terminal_before hj)) hr hH₀
    (hp p hs' hrun hdc.mask) (X:=X)
    (hv.trans (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)) hshort i hi ?_
  rw [hfwd]
  intro hv₀
  have hne : e ≠ 0 := by
    intro he
    exact hv₀ (by rw [he];rfl)
  exact ⟨(ha hne).trans hH,hhistory hne⟩

end Board
end Gauge
end Critical.Shield.Method.Vary

