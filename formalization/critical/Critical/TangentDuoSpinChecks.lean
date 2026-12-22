import Critical.TangentDuoSpinFields

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinChecksInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinChecksSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinChecksBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

theorem projected_checks (hi : i < endIndex) [NeZero ((b.grid.cells ⟨i,hi⟩))] (hn : 64 ≤ A) (hh : 0 ≤ H) (hg : 0 < g)
    (ht : 0 < θ) (hu : θ ≤ 1/100000000)
    (hD : (load₀).D i X ≤ H)
    (hden : g/4 ≤ |b.spinDen i|) (hcal : 1/(4*A) ≤ |b.spinDen i|)
    (hbudget : SpinBudget (h:=h)) (hT : Shot.transportStart β ≤ A) (hn' : Real.exp 100 ≤ A)
    (hp : FreeSum.Price A θ (c₁)) (hq : Shortage A θ D₀)
    (hc : Clearance A θ (c₁) ((b.grid.cells ⟨i,hi⟩)) (L₁))
    (hk : FreeSum.colours (FreeSum.depth A (c₁))^2 ≤ Q₀)
    (hsrc : ∀ t, b.SpinSupply hi X H t) (hrows : b.SpinProjected hi X g H)
    (hprev : b.SpinReceipt hi X H) : b.SpinChecks i X g H (c₁) := by
  intro hi' hl hu' x
  have ha := s.pos
  have hres : 0 ≤ Board.reserve A H := by unfold Board.reserve; positivity
  have hR := add_nonneg (show 0 ≤ (load₀).D i X from ENNReal.toReal_nonneg)
    (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2))
  have he' := (b.turnView hi hl hu').envelope_limit hn hu hp (b.spin_span hi hl hu')
  filter_upwards [hprev hl hu',hrows hl hu',b.spin_identities hi X hq.large] with t hpaid hraw h₀'
  obtain ⟨E,hm,hh₁,hE⟩ := b.spin_screen hi X t hq.scale
  obtain ⟨e,hY,hT₁,hB,h₁,hℓ⟩ := hraw E hm hh₁
  have hv := hE e hB hT₁
  have ht₀ := hsrc t
  obtain ⟨Y,hY',hΔ,hcost⟩ := hpaid
  let f := h₁.data x hv (zero_le_one.trans hq.low) hg hk
    hc.distance hp hc.large hR
    (b.spinBackground_entry i) (b.spinDirection_entry i X) (b.turnTest_entry i)
    (by rw [hY]; exact ht₀.signal) Y hY' (by rw [hY]; exact hΔ)
    (by rw [hℓ]; exact hcost)
    (b.spinCurrent_zero hi.le X hbudget hT hn')
    (fun k => even_matrix h.data.G k) (by
      filter_upwards [b.spin_real i X] with z hz
      exact hz _)
  have hc₀ : Integrable (fun z => b.spinFunctional i z e.constantMode) (ν₀) ∧
      b.spinDen i = ∫ z, b.spinFunctional i z e.constantMode ∂ν₀ := by
    rw [b.spin_constant hi t e hB]
    exact b.spin_uniform_integral i hcal
  have hc₁ := b.spinCurrent_integral hi.le X hbudget hT hn'
  have he : e.Supplied (OffBall.regions W).completed t A θ (c₁)
      ((load₀).D i X + Board.reserve A H/2) (K₀) (b.spinNoise hi t) := by
    have hQ := mul_nonneg (show 0 ≤ Q₀ by unfold FreeSum.allowance; positivity) hR
    refine ⟨?_,ht₀.noise,hq.low,hq.square,?_,by rw [hT₁]; exact ht₀.primitive⟩
    · rw [hY]
      have h₁' := ht₀.signal.centered
      refine ⟨hQ,⟨h₁'.measured,h₁'.mean,h₁'.mem,?_⟩,ht₀.signal.local_meas⟩
      exact fun j => (h₁'.bound j).trans (div_le_self hQ (by norm_num))
    · rw [hB]
      have hpos : (0:ℝ) < (b.grid.cells ⟨i,hi⟩) := by exact_mod_cast NeZero.pos _
      exact fun j => (test_one (last) (FreeSum.tile t j) (inv_pos.mpr hpos)).le
  have hres' : Board.reserve A H ≤ H := by
    have hu'' : A^(1/5000:ℝ)*A^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add ha]
      exact Real.rpow_le_one_of_one_le_of_nonpos hq.large (by norm_num)
    unfold Board.reserve
    linarith only [mul_le_mul_of_nonneg_right hu'' hh,hh]
  have hR' : (load₀).D i X + Board.reserve A H/2 ≤ 2*H := by
    linarith only [hres',hD,hh]
  have he'' := scaled_fee hn hh (b.turnView hi hl hu').envelope_nn he'
  have hi₀ := h₀' e hY hT₁
  refine ⟨e,hY,hT₁,hB,⟨(f.readings hi₀ hc₀ hc₁ he hn ht hu hR hR' hden he'').install hc hR ?_ ?_⟩⟩
  · exact fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (b.ready.cells ⟨i,hi⟩) k y
  · exact fun k y => move_upper (Nat.pos_of_ne_zero (NeZero.ne _)) (b.ready.cells ⟨i,hi⟩) k y

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
