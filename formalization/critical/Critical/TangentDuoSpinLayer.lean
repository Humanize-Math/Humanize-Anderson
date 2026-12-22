import Critical.TangentDuoSpinCosts
import Critical.TangentDuoSpinAccept
import Critical.TangentDuoSpinWhole
import Critical.TangentDuoSpinEvent
import Critical.TangentDuoSpinSettlement
import Critical.TangentDuoSpinPaired
import Critical.TangentDuoTurnOrders

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinLayerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open TwoLoop.Return.Difference

theorem SensorSetup.spin_layer {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hmv : MovingProbes m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A M σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      p.good = d.room.self_of_nhds.safe (s.grid.firstFace (-β*A)) → d.room.self_of_nhds.FrozenMatch → (-A,x,0) ∈ Plate β J A → 0<x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ i, ∀ hi : i < p.grid.part.count,
        p.SpinPoints hi X x.2.1 (duoScale N σ) → p.SpinProjected hi X x.2.1 (duoScale N σ) := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc)] with R hs
  filter_upwards [ht.eventually hs,eventually_ge_atTop (0:ℝ)] with J hs hJ
  intro θ hθ hθ'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D₀ hD₀
  have hnormP : ∀ᶠ A : ℝ in atTop, FreeSum.normalPrice ≤ FreeSum.allowance A θ :=
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually (eventually_ge_atTop _)
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (hs.and
    ((terminal_size W φ m B hnorm (by linarith only [hh])).and
       ((spin_high W φ m B hh).and ((Gauge.account W φ m B).and
       ((FreeSum.shortage D₀ hθ).and (hnormP.and ((annularGain_large 128).and
       (Real.tendsto_exp_atTop.eventually
          (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))))))))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))] with N hn hN h₂
  intro A M σ x s d p hme hfr hP hg hq hrun b r v L hσ hm hL hl e X i hi hpoints
  obtain ⟨hs,hsize,hhigh,ha,hcash,hQ,he,hr⟩ := hT' A (hn.trans d.fit.low)
  have hw' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨ha',hv,_,hf⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw'
  have hH := hσ.le.trans ha'
  have h₁ := hN.trans d.fit.low
  have hv' := hv.trans (mul_le_mul_of_nonneg_left ha' (Real.exp_pos _).le)
  let a := d.room.self_of_nhds
  have hss : (ν₀).real (a.safe (s.grid.firstFace (p.grid.atTime i)))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A) := by
    refine hs a hs' hrun _ ?_
    have hb := p.terminal_levels hi.le
    change s.grid.firstFace (p.grid.atTime i) ≤ s.grid.firstFace (p.grid.atTime p.grid.part.count) at hb
    rwa [p.grid.last] at hb
  have hforward : forward (Tangent.Radii.radius A A θ 0) x.2.1 X = (0,e,0) :=
    Gauge.reading_forward (p.grid.fit.pos (Nat.zero_le _)) hg e
  have hsize' : p.EarlierSize i X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X)
      (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X)
      (duoScale N σ) (2*historyExponent m+60) := by
    by_cases hz : e = 0
    · exact p.spin_quiet_size (by rw [hforward,hz]; rfl) hH i
    exact hsize p hH hs₀ hv' ((hf hz).trans ha') i
  have hsharp := hhigh p hH hs₀ hv' (by
    intro hne
    refine (hf ?_).trans ha'
    intro hz
    change e = 0 at hz
    exact hne (by rw [hforward,hz]; rfl)) i
  letI := p.turn_pos hi
  have hsrc := p.spin_supply hi h₁ hsize' hH (ha s) hr hss hcash hQ
  have hD := zero_lt_one.trans_le hD₀
  exact p.spin_projected hi hmv hfr (p.spin_preserved_safe hmv _ hme)
    hD hcash hg.le hsrc (p.spin_material hi hmv hD hcash hsharp he hsrc hpoints)

end Board
end Gauge
end Critical.Shield.Method.Vary
