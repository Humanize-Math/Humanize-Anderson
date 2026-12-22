import Critical.TangentDuoSpinTracePoints
import Critical.TangentDuoSpinCeiling
import Critical.AnnulusFreeTwinFields
import Critical.AnnulusFreeTwinLoss

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinDischargeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinDischargeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinDischargeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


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

variable {b}

theorem SpinTraces.paid (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    {G : FreeSum.Cell (b.grid.cells ⟨j,hj⟩) → (ℕ → Ω) → (D₁) →L[ℝ] ℝ}
    {t : UnitTorus} (hpatt : b.SpinTraces hj t g κ G)
    (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (hl : 400 ≤ Real.log A) (hg : 0 < g) (ht : g ≤ 1)
    (hc : Clearance A θ (c₁) (b.grid.cells ⟨j,hj⟩) (L₁))
    (hk : FreeSum.colours (FreeSum.depth A (c₁))^2 ≤ FreeSum.allowance A θ)
    (hd₀ : g/4 ≤ |b.spinDen j|) (hi : b.SpinSupply hj X H t)
    {H₁ : Set (ℕ → Ω)} (hM₁ : MeasurableSet H₁) (hH : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hh : 0 ≤ H) (hD : (load₀).D j X ≤ H)
    (hga : 1 ≤ g*A) (hn : 64 ≤ A) (hs : 0 < θ)
    (hσ : normal256 ≤ A) (hτ : Turn.stop ≤ A) {ε : ℝ}
    (hε : 153*H/A^5 ≤ ε) (S : Set (ℕ → Ω)) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) :
    FreeSum.Bill ((ν₀).restrict S) (fun z =>
      G i z (b.spinTotal hj X t z) -
        Response.focused ν₀ (OffBall.regions W) H₁ t (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ))) ((K₀)/8*g) G i z (b.spinTotal hj X t z)) (ε/8) := by
  have hN := zero_lt_one.trans_le hq.large
  have hres : 0 ≤ Board.reserve A H := by unfold Board.reserve; positivity
  have hS₁ : 0 ≤ (load₀).D j X := ENNReal.toReal_nonneg
  have hR : 0 ≤ (load₀).D j X + Board.reserve A H/2 := by positivity
  have hres' : Board.reserve A H ≤ H := by
    have hu' : A^(1/5000:ℝ)*A^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hN]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hn]) (by norm_num)
    unfold Board.reserve
    linarith only [mul_le_mul_of_nonneg_right hu' hh,hh]
  have hR' : (load₀).D j X + Board.reserve A H/2 ≤ 2*H := by
    linarith only [hres',hD,hh]
  have hy := b.spin_total_256 hj t hn hl hh hv hg hga hd₀ hσ hτ
  have hh' : 0 ≤ ε := (show 0 ≤ 153*H/A^5 by positivity).trans hε
  have hsig := hpatt.twin hj (G:=G) hq hu hl hg ht hc hk hd₀ hR hi hH hy i
  have hm := b.spinTotal_meas hj t hi
  have hi' : StronglyMeasurable (Response.focused ν₀ (OffBall.regions W) H₁ t (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ))) ((K₀)/8*g) G i) :=
    aperture_local hM₁ (OffBall.rawInfo W _).le
  refine ⟨by positivity, (beam_link (hpatt.measured i) hm).sub (beam_link hi' hm), ?_⟩
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hsig.trans (ENNReal.ofReal_le_ofReal (twin_loss hn le_rfl hs hg hR hR' hh hε)))


theorem SpinStable.localize (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    {v : View (b.grid.cells ⟨j,hj⟩) A θ} {t : UnitTorus} (hpatt : b.SpinStable hj v t g κ Y)
    (hold : (1/((b.grid.cells ⟨j,hj⟩):ℝ))^2 ≤ v.old)
    (hr : SpinTowerBudget h) (h₁ : Reading.report_bound.choose ≤ A) (hq : Shortage A θ D₀)
    (hu : θ ≤ 1) (hl : 400 ≤ Real.log A) (hg : 0 < g) (ht : g ≤ 1) (hM : 1 ≤ D₀)
    (hc : Clearance A θ (c₁) (b.grid.cells ⟨j,hj⟩) (L₁))
    (hk : FreeSum.colours (FreeSum.depth A (c₁))^2 ≤ FreeSum.allowance A θ)
    (hd₀ : g/4 ≤ |b.spinDen j|) (hi : b.SpinSupply hj X H t)
    {H₁ : Set (ℕ → Ω)} (hM₁ : MeasurableSet H₁) (hH : ∀ᵐ z ∂ν₀, z ∈ H₁)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hh : 0 ≤ H) (hD : (load₀).D j X ≤ H)
    (hga : 1 ≤ g*A) (hn : 64 ≤ A) (hs : 0 < θ)
    (hσ : normal256 ≤ A) (hτ : Turn.stop ≤ A)
    {ε : ℝ} (hε : 153*H/A^5 ≤ ε/2) (S : Set (ℕ → Ω))
    {F : (ℕ → Ω) → Op} (hf : Fields (OffBall.regions W) t (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ))) (FreeSum.allowance A θ*((load₀).D j X + Board.reserve A H/2)/8)
      S v (D₀*Real.log A) ε F) :
    (0 < ε → PointChecks (OffBall.regions W) t (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))
      (FreeSum.allowance A θ*((load₀).D j X + Board.reserve A H/2)/8)
      H₁ S v (D₀*Real.log A) ((K₀)/8*g) ε
      F (fun z => b.turnTest j z (b.spinTotal hj X t z))
      (fun z => b.spinTotal hj X t z)) ∧
    (ε ≤ 0 → LocalSamples (OffBall.regions W) t (((c₁)*Real.log A/((b.grid.cells ⟨j,hj⟩):ℝ)))
      (FreeSum.allowance A θ*((load₀).D j X + Board.reserve A H/2)/8)
      H₁ S v (D₀*Real.log A) ((K₀)/8*g) ε
      F (fun z => b.turnTest j z (b.spinTotal hj X t z))
      (fun z => b.spinTotal hj X t z)) := by
  have hp := hf.lift (U:=fun z => b.turnTest j z (b.spinTotal hj X t z))
    (H₀:=H₁) (Y:=fun z => b.spinTotal hj X t z) (c:=(K₀)/8*g) (by
      intro p hp
      have hq' := hpatt.points hj hold hr h₁ hq hu hg hM hp
      exact ⟨_,hq'.paid hj hq hu hl hg ht hc hk hd₀ hi hM₁ hH hv hh hD hga hn hs hσ hτ hε S⟩)
  refine ⟨fun _ => hp,?_⟩
  intro he
  have hN := zero_lt_one.trans_le hq.large
  have hh' : H = 0 := by
    have hu' := (div_le_iff₀ (show 0 < A^5 by positivity)).mp (hε.trans (by linarith : ε/2 ≤ 0))
    rw [zero_mul] at hu'
    linarith only [hu',hh]
  have hS₁ : 0 ≤ (load₀).D j X := ENNReal.toReal_nonneg
  have hz : (fun z => b.spinTotal hj X t z) =ᵐ[ν₀] 0 := by
    have hy := b.spin_total_256 hj t hn hl hh hv hg hga hd₀ hσ hτ
    refine (eLpNorm_eq_zero_iff hy.measured (show (↑(256:ℕ) : ℝ≥0∞) ≠ 0 by norm_num)).mp ?_
    exact le_antisymm (hy.upper.trans_eq (by simp only [hh',mul_zero,ENNReal.ofReal_zero])) bot_le
  have hres : Board.reserve A H = 0 := by simp [Board.reserve,hh']
  have hn' : (0:ℝ) < b.grid.cells ⟨j,hj⟩ := by exact_mod_cast NeZero.pos _
  exact hp.dormant hn' (mul_pos (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hq.scale))
    (by rw [hres,le_antisymm (hD.trans_eq hh') hS₁]; simp)
    (by have hu' : 0 ≤ ε/2 := (by positivity : 0 ≤ 153*H/A^5).trans hε; linarith)
    hM₁ (b.spinTotal_meas hj t hi) hz (fun V => (OffBall.rawInfo W V).le)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
