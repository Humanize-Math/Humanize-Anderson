import Critical.AnnulusFreeTerminalPatches
import Critical.AnnulusFreeRareExterior

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeTerminalRemoteInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance freeTerminalRemoteSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeTerminalRemoteBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even


def SpinRemoteStep (hi : i < endIndex) (X : Column) (H : ℝ) : Prop :=
  ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    let r := 1/((b.grid.cells ⟨i,hi⟩):ℝ)
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ p : Atom, (ℓ₀)*r < dist p.1 p.2 →
      Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128
        (fun z => (v.kernel (b.turnTest i z (b.spinTotal hi X t z)) p).re)
        ((if dist p.1 p.2 ≤ A^2*r then A^(-14:ℝ)*H else Real.exp (-17*A)*H)/r^6)

def SpinRemoteRoot (hi : i < endIndex) (X : Column) (H : ℝ) : Prop :=
  ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    let r := 1/((b.grid.cells ⟨i,hi⟩):ℝ)
    ∀ p : Atom, (ℓ₀)*r < dist p.1 p.2 →
      Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128
        (fun z => (v.kernel (b.spinRead i X z) p).re)
        ((if dist p.1 p.2 ≤ A^2*r then A^(-14:ℝ)*H else Real.exp (-17*A)*H)/r^6)

theorem spin_sheet (hi : i < endIndex)
    (hb : SpinBudget (h:=h)) (hq : Shortage A θ D₀)
    (ht : θ ≤ 1/100000000) (hN₀ : 14688 ≤ A) (hh : 0 ≤ H)
    (hr : ∀ t, Bound ((ν₀).restrict (h.safe ((level) i))) 128 (b.terminalReading i X t)
      (cellPrice A D₀ * (2*(load₀).D i X + Board.reserve A H)))
    {Y T : ℝ} (hy : b.SpinSharp i X Y)
    (hp : (ν₀).real b.goodᶜ ≤ Real.exp (-256*T))
    (hcost : 9*(2*Shot.readingCost (ℓ₀)*(4/β^2))*Y * Real.exp (-T) ≤ A^(-63:ℝ)*H)
    (hM : 1 ≤ D₀) (hg : 1 ≤ g*(2*A))
    (hscale : RareVolume A) (hord : ((b.grid.cells ⟨i,hi⟩):ℝ) ≤ Real.exp (2*A))
    (hbig : 4*A^260 ≤ Real.exp A)
    (hnear : b.SpinPrecise hi X H) (hD : (load₀).D i X ≤ H)
    (hclip : b.StrictClips X i)
    (hgap : ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
      letI := b.turn_pos hi
      ∀ᵐ t ∂(volume : Measure UnitTorus), b.SpinGapTest hi X (b.turnView hi hl hu) t H)
    (hp₀ : FreeSum.Price A θ (c₁))
    (hs : letI := b.turn_pos hi; ∀ t, b.SpinSupply hi X H t)
    (hk : View.bufferConstant ≤ A)
    (hroot : b.SpinRemoteRoot hi X H)
    (hstep : b.SpinRemoteStep hi X H) :
    b.SpinSheet hi X g H := by
  intro hl hu
  letI := b.turn_pos hi
  let v := b.turnView hi hl hu
  have hw := b.spin_span hi hl hu
  have hn : 64 ≤ A := by linarith
  have hW := hw
  have hN : 0 < A := by linarith
  have hk' : 1 ≤ A := by linarith
  have hc : ((b.grid.cells ⟨i,hi⟩):ℝ)*v.w ≤ 8*A^θ := by
    refine hW.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have half : Real.exp ((1:ℝ)/2) ≤ 2 := by
      rw [show (1:ℝ)/2 = -(-(1/2)) by ring,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity)]
      linarith only [Real.add_one_le_exp (-(1:ℝ)/2)]
    have he := pow_le_pow_left₀ (Real.exp_pos _).le half 2
    rw [sq,←Real.exp_add,add_halves] at he
    linarith only [he]
  have h8 : 8 ≤ Real.sqrt A := by
    rw [Real.le_sqrt (by norm_num) hN.le]
    linarith
  have ht' : A^θ ≤ Real.sqrt A := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk' (by linarith only [ht])
  have hw : ((b.grid.cells ⟨i,hi⟩):ℝ)*v.w ≤ A :=
    hc.trans ((mul_le_mul h8 ht' (by positivity) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hN.le))

  filter_upwards [hstep hl hu,b.spin_gap_budget hi hb hq ht hn hh hr hy hp hcost hM hg
    hscale hord hbig hnear hD hclip (hgap hl hu)] with t hs' hx
  refine ⟨hx,?_⟩
  let V := fun z => b.spinRead i X z + b.turnTest i z (b.spinTotal hi X t z)
  have hm : StronglyMeasurable V := (b.spinRead_strong i X).add <|
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      ((b.turnTest_meas i).prodMk (b.spinTotal_meas hi t (hs t)))
  have htarget : (Board.reserve A H/2)/(2+4*(b.turnView hi hl hu).envelope) =
      (A^(1/5000:ℝ)*A^(-1/8:ℝ)*H/8/2)/(2+4*v.envelope) := by
    unfold Board.reserve v
    ring
  rw [htarget]
  refine View.exterior_buffer hN₀ le_rfl (by linarith only [hN₀]) hbig hord hk hh
    (v.envelope_limit hn ht hp₀ hW) hw ?_
  intro p hfar
  have he : Continuous (fun T => (v.kernel T p).re) := by
    unfold View.kernel physicalHeatSmoothedKernel
    fun_prop
  have hm' := (he.comp_stronglyMeasurable hm).aestronglyMeasurable
    (μ:=(ν₀).restrict (h.safe ((level) (i+1))))
  have h₁ := ((hroot hl hu p hfar).add (hs' p hfar) (by decide))
  have h₂ := Capped.bound (f:=fun z => (v.kernel (V z) p).re) (h₁.major (.of_forall fun z => by
    unfold V v
    simp only [View.kernel,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,
      inner_add_right,Complex.add_re,le_refl])) hm'
  rw [two_mul]
  simpa only [Nat.cast_ofNat] using h₂.upper

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary