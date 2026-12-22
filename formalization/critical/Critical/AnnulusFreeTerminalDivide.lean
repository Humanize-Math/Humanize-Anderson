import Critical.AnnulusFreeTerminalActualPast
import Critical.TangentDuoSpinInitial
import Critical.TangentDuoTurnField
import Critical.TangentDuoTurnSmall
import Critical.TangentFlowPulseSupply
import Critical.SpatialRestartOrbitTerminalLate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spinDivideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem SensorSetup.spin_divide {u : ℝ} (g : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K) (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B)
    (hgrad : GradientPlates W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ o D : ℕ, 1 ≤ o ∧ ∀ᶠ N in atTop, ∀ {A M D₀ σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      |D₀| ≤ A → d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      ∀ (i : ℕ) (_hi : i < p.grid.part.count),
        (∀ k < i, p.terminalRows.D k X ≤ N^(1/50:ℝ)*σ) →
        e ≠ 0 →
        ((p.grid.scale i)^2 ≤ A^38*s.startTime ∧ p.SpinInitial i X (duoScale N σ) (A^o)) ∨
          ∃ j, p.SpinPast i X (duoScale N σ) j D := by
  have hc' : 0 ≤ crudePrice m := (by linarith only [abs_nonneg m.badRate] :
    0 ≤ |m.badRate|+12).trans (crudePrice_ge m)
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [
    terminal_calibration W φ m hB family g.base g.full g.half hsc hT hh hδ hβ hg,
    ht.eventually (terminal_safe hc' family hh hB hδ hβ hT g.half hsc),
    g.spin_actual_past hcover hsc hB family hnorm hT hh hδ hβ hg hd hgrad] with R hcal hs hpast
  filter_upwards [hcal,ht.eventually hs,hpast,eventually_ge_atTop (0:ℝ)] with J hcal hs hpast hJ
  intro θ hθ hθ₂
  obtain ⟨D,hpast⟩ := hpast θ hθ hθ₂
  obtain ⟨o,ho,hfirst⟩ := spin_initial W φ m hB g.localized 39 hθ (hθ₂.trans (by norm_num))
  refine ⟨o,D,ho,?_⟩
  obtain ⟨T,hT₀⟩ := eventually_atTop.mp (hcal.and (hs.and hfirst))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (64:ℝ), Tangent.Origin.grows.eventually
      (eventually_ge_atTop (64*(J+40))),hpast,eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1)))]
    with N hT₁ hN h₂ hpast hB'
  intro A M D₀ σ x s d p hD hsig hline hP hg hq hrun b r v L hσ hm hL hl e X i hi hD₁ hne
  have ha := d.fit.positive.le.trans d.fit.low
  have ht₀ := p.recorded_start ((hB'.trans d.fit.low).trans
    (le_self_pow₀ ha (by decide)))
  have ht₁ := Real.exp_le_exp.mpr ht₀
  rw [Real.exp_add,show 2*Real.log A=Real.log A+Real.log A by ring,Real.exp_add,
    Real.exp_log s.pos,Mesh.logPoint,min_eq_left (Nat.zero_le _),
    Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at ht₁
  have hsmall : p.grid.scale i ≤ A^17*p.grid.scale 0 ∨
      ∃ j, p.SpinPast i X (duoScale N σ) j D := by
    rcases le_total (p.grid.scale i) (A^17*p.grid.scale 0) with hlow|hhigh
    · exact Or.inl hlow
    cases i with
    | zero =>
      exact Or.inl (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ ha))
    | succ i =>
      exact Or.inr (hpast d p hD hsig hline hP hg hq hrun hσ hm hL hl i hi
        (fun k hk => hD₁ k (Nat.lt_succ_of_le hk)) hne hhigh)
  refine hsmall.imp_left ?_
  intro hlow
  have htime : (p.grid.scale i)^2 ≤ A^38*s.startTime := by
    have hh₀ : p.grid.scale i ≤ A^19*Real.sqrt (s.grid.t 0) :=
      hlow.trans ((mul_le_mul_of_nonneg_left ht₁ (pow_nonneg s.pos.le _)).trans_eq (by ring))
    have hh₁ := pow_le_pow_left₀ (Real.exp_pos _).le hh₀ 2
    rw [mul_pow,←pow_mul,Real.sq_sqrt (s.grid.pos _).le,s.grid.start] at hh₁
    exact hh₁
  obtain ⟨hc,hs,hfirst⟩ := hT₀ A (hT₁.trans d.fit.low)
  have hw : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hg]
  have hs' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hq' : x.2.1^2*A ≤ 128 := by
    linarith only [hq,mul_le_mul_of_nonneg_left d.fit.high (sq_nonneg x.2.1)]
  obtain ⟨hG,hv,_,_⟩ := macro_velocity d.fit p.grid.fit hm hσ hL hl hJ h₂ hg hw
  change ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ _ at hv
  have hden (k : ℕ) (hk : k ≤ i) : 1/(4*A) ≤ |(s.flat_shot p.grid k).denominator d.room.self_of_nhds| :=
    hc d.room.self_of_nhds p.room hP hq' hrun (s.flat_shot p.grid k) (p.terminal_before (hk.trans_lt hi))
  refine ⟨htime,hfirst p hP.1 hD (hs _ hs' hrun) hs₀ (X:=X) (hσ.le.trans hG)
    (hv.trans (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le)) ?_ i hi hden htime (by decide)⟩
  exact (turn_opening_size d p hJ hN h₂ hg hσ hm hL hl).trans
    (mul_le_mul_of_nonneg_left (turn_scale_price d.fit.positive.le hσ.le) (pow_nonneg s.pos.le _))

end Board
end Gauge
end Critical.Shield.Method.Vary
