import Critical.TangentDuoSpinAlarms
import Critical.SpatialRestartRelayMix
import Critical.TangentDuoTrace
import Critical.SpatialRestartMacroCalm
import Critical.SpatialRestartOrbitTerminalPressure
import Critical.TangentDuoSpinPulse
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinMixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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
variable (d : FlatBoard h θ D₀)
local notation "Ix" => Tag d.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => d.grid.part.count
local notation "level" => fun i => s.grid.firstFace (d.grid.atTime i)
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
local notation "pairs₀" => FlatTape.pairSet d.grid d.ready h

open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical

local notation "L₁" => annulus A θ
local instance duoSpinMixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinMixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => d.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


variable {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ] {k l : ℕ}
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
local notation "rad" => d.grid.scale
local notation "rk" => s.flat_shot d.grid
def spinDelta (i j : ℕ) (X : Column) (p : Ends) (z : Z₀ × Z₀) :=
  let T := d.earlierMark j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i)
  Reading.report (d.front i).positive (T z.1) p -
  Reading.report (d.front i).positive (T z.2) p

theorem spin_trace (i k : ℕ)
    {r κ Y T : ℝ} {Q : Set Z₀}
    (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀)
    (hb : MeasurableSet Q)
    (hrow : HeatRows ((ν₀).restrict Q) (d.earlierMark k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i)) (d.front i).positive Y)
    {x y : UnitTorus}
    (hc : ∀ u : Ends, dist u.1 x + dist u.2 y < R/1000 →
      Capped (μ.restrict (Q ×ˢ Q)) 128 (fun z =>
        Reading.report (d.front i).positive (d.earlierMark k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i) z.1) u -
          Reading.report (d.front i).positive (d.earlierMark k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i) z.2) u)
        (quietRate κ R r*Y))
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hT : 0 ≤ T)
    {F G : Z₀ → H₀} 
    (hF : ∀ z, LocalLeg (warm_pos (d.front i).positive) (F z) x r κ (T/(d.front i).S^2))
    (hG : ∀ z, LocalLeg (warm_pos (d.front i).positive) (G z) y r κ (T/(d.front i).S^2))
    (hF' : ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (d.front i).positive) (F z.1 - F z.2) x r κ (T/(d.front i).S^2 * quietRate κ R r))
    (hG' : ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), LocalLeg
      (warm_pos (d.front i).positive) (G z.1 - G z.2) y r κ (T/(d.front i).S^2 * quietRate κ R r)) :
    Capped (μ.restrict (Q ×ˢ Q)) 128
      (fun z => d.earlierRead k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i) F G z.1 - d.earlierRead k X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i) F G z.2)
      (2*legCost hκ T r (d.front i).S Y R) := by
  let b := d.front i
  have hp := b.positive
  have h₁' := hrow.lift (T:=Q ×ˢ Q) h₁ hb (fun _ hz => hz.1)
  have h₂' := hrow.lift (T:=Q ×ˢ Q) h₂ hb (fun _ hz => hz.2)
  have hq := h₁'.transferred (F:=fun z => F z.1) (G:=fun z => G z.1)
    (F':=fun z => F z.2) (G':=fun z => G z.2) h₂' (fun u hz => by
      have hB : quietRate κ R r*Y ≤ quietRate κ R r*(Y+Y) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrow.nonneg)
        (quietRate_pos κ R r).le
      refine ((hc u hz).mono hB).major (.of_forall fun z => ?_)
      simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
        inner_sub_right,mul_sub,le_refl]) hκ hr hu (div_nonneg hT (sq_nonneg _))
    (.of_forall fun z => hF z.1) (.of_forall fun z => hG z.2) hF' hG'
  have he : b.base^2 ≤ b.S^2 := by
    apply pow_le_pow_left₀ b.base_pos.le
    rw [b.base_eq]
    linarith only [Real.add_one_le_exp (-b.S)]
  simp only [← mul_sub] at hq
  unfold earlierRead
  simp only [← mul_sub]
  exact (scale_result hp he hq).mono (legCost_two hp hr hκ T Y R).le


theorem spin_mix (hd : DecisionJets W φ m B) (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (i k j : ℕ)
    (hv : d.EarlierSize j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H c)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hil : (level) i ≤ (level) k) (p : Ends)
    {Q : Set Z₀} (hQ : MeasurableSet Q)
    (hsafe : Q ⊆ h.safe ((level) k))
    (hrest : ∀ z ∈ Q, ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
       Rest h ((level) i) ((level) k) x (A^2*rad k) z)
    (h₁ : MeasurePreserving Prod.fst μ ν₀)
    (h₂ : MeasurePreserving Prod.snd μ ν₀)
    (he : ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), ∀ x ∈ ({p.1,p.2}:Set UnitTorus),
      ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt ((level) k) w z.1 (v:H₀) = s.potentialAt ((level) k) w z.2 (v:H₀))
    (hR : 0 ≤ R) (a : PulseLensCharges q)
    (hp : Alarm.Thermal.Slender (d.grid.atTime k)) (hb : 4*(d.front i).S ≤ (d.front k).S)
    {Y : ℝ} (hrow : HeatRows ((ν₀).restrict Q) (d.earlierMark j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i)) (d.front i).positive Y)
    (hc : ∀ u : Ends, dist u.1 p.1 + dist u.2 p.2 < R/1000 →
      Capped (μ.restrict (Q ×ˢ Q)) 128 (d.spinDelta i j X u)
        (quietRate a.κ R (rad k)*Y)) :
    Capped (μ.restrict (Q ×ˢ Q)) 128 (d.spinDelta k j X p)
      (2*relayPrice a A c H (d.front i).S (rad k) Y R) := by
  let b := d.front i
  let a' := d.front k
  let f := chilled a' b
  let g := d.earlierRead j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk i) (f p.1) (f p.2)
  have ht : 0 < rad k := Real.exp_pos _
  have ht₀ : a'.S = (rad k)^2 := d.front_radius k
  have hu : rad k ≤ 1 := hp.1
  have hb' : b.S ≤ a'.S := by unfold b a'; linarith only [hb,(d.front i).positive]
  let τi := rk i
  let τk := rk k
  have hl := a.legs h τi.bound τk.bound τi.arc τk.arc hp hb
  obtain ⟨hl₁,hl₂⟩ := hl
  have ht' := d.spin_approx hd hs i k j hv hr hβ hil p hQ hsafe hrest hu a.hD a.hγ
    a.hL a.hκ (a.shell h τk.bound τk.arc hp) hl₁ (fun {_ _} hz => by
      exact a.patch h hil τk.bound τi.arc τk.arc hp hz hb')
  have tr (x : UnitTorus) (hx : x ∈ ({p.1,p.2}:Set UnitTorus)) :
      ∀ᵐ z ∂μ.restrict (Q ×ˢ Q), LocalLeg
        (warm_pos b.positive) (f x z.1 - f x z.2) x (rad k) a.κ
          (a.L/b.S^2 * quietRate a.κ R (rad k)) := by
    filter_upwards [he] with z hz
    exact hl₂ (x:=x) (y:=x) hR (by rw [dist_self]; positivity) (hz x hx)
  have hL := d.spin_trace i j h₁ h₂ hQ hrow hc a.hκ ht hu a.hL
    (F:=f p.1) (G:=f p.2) (hl₁ p.1) (hl₁ p.2) (tr _ (by simp)) (tr _ (by simp))
  have hh : Capped (μ.restrict (Q ×ˢ Q)) 128
      (fun z => ((a'.S^3:ℝ):ℂ)*g z.1 - ((a'.S^3:ℝ):ℂ)*g z.2)
      (2*((rad k)^2)^3 * legCost a.hκ a.L (rad k) b.S Y R) := by
    rw [mul_assoc, mul_left_comm, ←ht₀]
    refine hL.weighted (pow_nonneg a'.positive.le 3) (.of_forall fun z => ?_)
    dsimp only [g]
    rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg a'.positive.le 3)]
  rw [mul_assoc] at hh
  refine relay_add (F:=fun z => Reading.report a'.positive (d.earlierMark j X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) (rk k) z) p)
    (G:=fun z => ((a'.S^3:ℝ):ℂ)*g z) h₁ h₂ hQ ht' hh


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
