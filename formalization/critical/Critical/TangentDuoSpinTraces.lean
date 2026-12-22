import Critical.TangentDuoSpinBeams
import Critical.TangentDuoSpinCosts
import Critical.AnnulusFreeTwinDrop
import Critical.AnnulusFreeTwinCover
import Critical.AnnulusFreeTwinLoss

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinTracesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinTracesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinTracesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i


local notation "S₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "M₀" => Real.exp ((historyExponent m+18)*A)

variable {j : ℕ} {Y : ℝ}

local notation "u₀" => Real.exp (-((historyExponent m+62)*A))
structure SpinTraces (hj : j < endIndex) (t : UnitTorus) (g κ : ℝ)
    (G : FreeSum.Cell (b.grid.cells ⟨j,hj⟩) → (ℕ → Ω) → (D₁) →L[ℝ] ℝ) : Prop where
  positive : 0 < κ
  small : decayPrice (div_pos positive (by norm_num : (0:ℝ)<128)) ≤ A
  measured : ∀ i, StronglyMeasurable (G i)
  bound : ∀ i z, ‖G i z‖ ≤ M₀
  regular : ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ S₁ ∧
    (∀ i, ∀ᵐ z ∂ν₀, z ∉ S → ‖G i z‖ ≤ (K₀)/8*g/2) ∧
    (∀ i, ∀ᵐ z ∂ν₀, z ∉ S → ∀ k (u : D₁),
      (∀ a, Supported (u a) (closedBall (tile t k) ((((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/16))) →
      |G i z (u - beams ((last)+1) (tile t i) ((((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/4) u)| ≤ sector t i A g κ k * ‖u‖) ∧
    ∀ i, ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t i) ((((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/4))).le,
      z.1 ∉ S → z.2 ∉ S → ∀ u,
        let a := beams ((last)+1) (tile t i) ((((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/4) u
        |G i z.1 a - G i z.2 a| ≤ g/A^10 * ‖a‖

theorem spin_test_cost_low (hq : Shortage A θ D₀) (hu : θ ≤ 1) :
    View.testCost (D₀*Real.log A) ≤ A := by
  have ht := Turn.stop_nonneg
  exact le_trans (le_mul_of_one_le_left (View.testCost_nn _)
    (show 1 ≤ 4*(1+Turn.stop) by linarith)) (hq.budget.trans (spin_cap hq hu))

variable {b}

omit [Nonempty Ω] in
theorem SpinStable.traces (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    {v : View (b.grid.cells ⟨j,hj⟩) A θ} {t : UnitTorus} (hpatt : b.SpinStable hj v t g κ Y)
    (he : ∀ i T, b.spinProbe hj t i T = v.cellMean (D₀*Real.log A) t T i)
    (hr : SpinTowerBudget h) (h₁ : Reading.report_bound.choose ≤ A) (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (hg : 0 < g) (hM : 1 ≤ D₀) :
    b.SpinTraces hj t g κ (b.spinRate hj t) := by
  obtain ⟨S,hS,hd,hz,hpair⟩ := hpatt.regular
  have hcap := zero_lt_one.trans_le hq.low
  have hcost := hpatt.cost.trans (div_le_div_of_nonneg_right (spin_cap hq hu)
    (by norm_num : (0:ℝ) ≤ 16))
  refine ⟨hpatt.positive,hpatt.small,?_,b.spin_maximum hr hj h₁ hq hu t,
    S,hS,hd,?_,?_,?_⟩
  · intro i
    exact ((ContinuousLinearMap.compL ℝ (D₁) (Op) ℝ (b.spinProbe hj t i)).continuous).comp_stronglyMeasurable
      (b.turnTest_meas j)
  · intro i
    filter_upwards [hz] with z hz
    intro hs'
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro u
    change |b.spinProbe hj t i (b.turnTest j z u)| ≤ _
    rw [he]
    refine ((hz hs').cut hpatt.positive hpatt.size hg i u).trans ?_
    calc
      _ = decayVolume hpatt.positive * Y * g * ‖u‖ := by ring
      _ ≤ ((K₀)/16)*g*‖u‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpatt.cost hg.le) (norm_nonneg u)
      _ = _ := by ring
  · intro i
    filter_upwards [hz] with z hz
    intro hs k u hb
    change |b.spinProbe hj t i (b.turnTest j z _)| ≤ _
    rw [he]
    exact View.beam_stripe (hz hs) hpatt.positive hpatt.size hq.large hcost hg hM hpatt.wide hb
  intro i
  filter_upwards [hpair i] with z hz
  intro h₁ h₂ u
  let a := beams ((last)+1) (tile t i) ((((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/4) u
  change |b.spinProbe hj t i (b.turnTest j z.1 a) - b.spinProbe hj t i (b.turnTest j z.2 a)| ≤ _
  rw [he,he]
  exact (v.mean_drop hq.large (mul_nonneg hg.le (norm_nonneg a)) (spin_test_cost_low hq hu)
    t i _ _ (hz h₁ h₂ u)).trans_eq (by ring)

theorem SpinTraces.twin (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    {G : FreeSum.Cell (b.grid.cells ⟨j,hj⟩) → (ℕ → Ω) → (D₁) →L[ℝ] ℝ}
    {t : UnitTorus} (hpatt : b.SpinTraces hj t g κ G)
    (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (hl : 400 ≤ Real.log A) (hg : 0 < g) (ht : g ≤ 1)
    (hc : Clearance A θ (c₁) (b.grid.cells ⟨j,hj⟩) (L₁))
    (hk : FreeSum.colours (FreeSum.depth A (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |b.spinDen j|) (hR : 0 ≤ ((load₀).D j X + Board.reserve A H/2)) (hi : b.SpinSupply hj X H t)
    {H₁ : Set (ℕ → Ω)} (hH : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hy : Even.Bound (ν₀) 256 (fun z => b.spinTotal hj X t z) (Real.exp (36*A)*H))
    (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) :
    eLpNorm (fun z => G i z (b.spinTotal hj X t z) -
      Response.focused ν₀ (OffBall.regions W) H₁ t (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ))) ((K₀)/8*g) G i z (b.spinTotal hj X t z)) 128 (ν₀) ≤
      ENNReal.ofReal (2*(g/A^10)*((Q₀)^6*((A^θ)⁻¹*(((load₀).D j X + Board.reserve A H/2))/g)) +
        2*(M₀)*(2*(u₀)+(u₀))*(Real.exp (36*A)*H)) := by
  obtain ⟨S,hS,hd,hz,hf,hpair⟩ := hpatt.regular
  have hn := zero_lt_one.trans_le hq.large
  have hc' := zero_lt_one.trans_le hq.low
  have ha := hq.large
  have hu' := spin_cap hq hu
  have hl' : 1 ≤ Real.log A := by linarith
  have hv : (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ))) ≤ (FreeSum.depth A (c₁):ℝ)/((b.grid.cells ⟨j,hj⟩):ℝ) :=
    (le_mul_of_one_le_left hc.width.le (show (1:ℝ) ≤ 2 by norm_num)).trans hc.distance
  have hl₀ : 1 ≤ Q₀ := le_trans (by norm_num : (1:ℝ) ≤ 4096) hc.large
  obtain ⟨V,hv₁,hv₂⟩ := cover_sensor (G:=G i) (b.ready.cells ⟨j,hj⟩) (b.spinDen j) i (fun k => (test_one (last) (FreeSum.tile t k)
      (inv_pos.mpr (show (0:ℝ) < b.grid.cells ⟨j,hj⟩ by exact_mod_cast NeZero.pos _))).le) hc.width.le
    (b.beams_basis hj t hl') (b.beams_primitive hj X t hl') hpatt.positive hq.large hg
    hpatt.small (hf i)
    ((aperture_card hv).trans hk) hl₀ (b.beams_budget hj t hl' hi hq hc hg hR hd₀)
  have he' : (fun z => b.spinTotal hj X t z) = whirl (b.ready.cells ⟨j,hj⟩)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X)*b.spinValue hj X t i z) (b.spinNoise hj t) (b.spinBasis hj t)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) • b.spinGradient hj X t i z) (b.spinDen j) :=
    rfl
  have hm : (K₀)/8*g ≤ M₀ := by
    refine le_trans (mul_le_of_le_one_right (by positivity) ht) ?_
    have hp := historyExponent_nonneg m
    have hu'' := mul_nonneg hp (zero_le_one.trans ha)
    refine le_trans ?_ (Real.add_one_le_exp ((historyExponent m+18)*A))
    linarith only [hu',ha,hu'']
  have hs : (ν₀).real S ≤ (u₀)^256 := by
    rw [←Real.exp_nat_mul]
    exact hd.trans_eq (by push_cast; congr 1;ring)
  have hi' : Integrable (G i) (ν₀) := Integrable.mono' (integrable_const (M₀))
    (hpatt.measured i).aestronglyMeasurable (Filter.Eventually.of_forall (hpatt.bound i))
  refine twin_price (r:=OffBall.regions W) (x:=tile t i) (R:=(((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))/4)
    (OffBall.rawInfo W _).le hi' hS hH (by positivity)
    hm (show 0 ≤ g/A^10 by positivity) (hpatt.bound i)
    (hz i) (hpair i) (by positivity) hs hy hv₁ ?_
  filter_upwards [hv₂] with z h'
  simp only [←he'] at h'
  exact h'

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
