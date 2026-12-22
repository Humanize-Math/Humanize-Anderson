import Critical.TangentDuoSpinEndpoint
import Critical.TangentDuoSpinActualLocal
import Critical.AnnulusFreeTerminalDivide
import Critical.SpatialRestartMacroPhysical
import Critical.TangentDuoSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinLocalizedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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


theorem SensorSetup.spin_localized {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hgrad : GradientPlates W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A M σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A → d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ (i : ℕ) (hi : i < p.grid.part.count),
        (∀ k < i, p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ) →
        e ≠ 0 →
        p.SpinNear hi X (duoScale N σ) ∧ p.SpinPrecise hi X (duoScale N σ) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [
    g.spin_divide hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad,
    g.spin_actual_excursions hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad,
    ht.eventually (active_cores (W:=W) (φ:=φ) family hh hB hδ hβ hT)]
    with R hdivide hex ha
  filter_upwards [hdivide,hex,ha,eventually_ge_atTop (0:ℝ)] with J hdivide hex ha hJ
  intro θ hθ hθ₂
  obtain ⟨o,D,ho,hdivide⟩ := hdivide θ hθ hθ₂
  filter_upwards [spin_endpoint W φ m hB hd (2*historyExponent m+60) o D ho] with D₀ hendpoint
  have hlog := (Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop (1:ℝ))
  obtain ⟨T,hT₀⟩ := eventually_atTop.mp
    (ha.and (hendpoint.and (hlog.and (terminal_size W φ m B hnorm (by linarith only [hh])))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (64:ℝ), Tangent.Origin.grows.eventually
      (eventually_ge_atTop (64*(J+40))),hdivide,hex θ hθ hθ₂]
    with N hT₁ hN h₂ hdivide hex
  intro A M σ x s d p hD hsig hline hP hg hq hrun b r v L hσ hm hL hl e X i hi hD₁ hne
  obtain ⟨ha,hendpoint,hlog,hsize⟩ := hT₀ A (hT₁.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  obtain ⟨hG,hv,_,hF⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ _ at hv
  have hscale := hsize p (hσ.le.trans hG) hs₀ (X:=X)
    (hv.trans (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le)) ((hF hne).trans hG) i
  have hdc := SensorLine.common d hline hsig
  specialize ha s (le_refl A) d.room.self_of_nhds
  rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at ha
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have hq₀ := s.grid.first_spec ((s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop) hstop.ge
  have v₀ : s.Shot (-β*A) := ⟨hq₀.1,hq₀.2⟩
  have hact₀ := ha s le_rfl rfl hs' v₀ le_rfl hrun
  have hact : d.room.self_of_nhds.Activation (s.grid.firstFace (p.grid.atTime i)) (Real.exp (-β*A)) :=
    fun j hj => hact₀ j (hj.trans_le (s.grid.first_le ((p.grid.interval i).2.trans v₀.arc.2)))
  refine hendpoint d p hi hP hlog hdc.mask hact (hσ.trans_le hG) hscale
    (hdivide d p hD hsig hline hP hg hq hrun hσ hm hL hl i hi hD₁ hne) ?_
  intro hi₀ k hk
  cases i with
  | zero => omega
  | succ i =>
    exact (hex d p hD hsig hline hP hg hq hrun hσ hm hL hl i hi
      (fun j hj => hD₁ j (Nat.lt_succ_of_le hj)) hne k hk).near (hσ.le.trans hG)

end Board
end Gauge
end Critical.Shield.Method.Vary
