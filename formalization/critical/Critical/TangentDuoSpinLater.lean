import Critical.TangentDuoSpinRest
import Critical.TangentDuoSpinStart
import Critical.TangentDuoSpinMix
import Critical.TangentDuoSpinRoom
import Critical.TangentDuoRate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinLaterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinLaterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinLaterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


local notation "size" => 15*(D₀*Real.log A)*b.grid.scale i
local notation "H₀" => UnitTorusL2
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) ((level) j)

theorem spin_later (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hi : i < endIndex) (hw : A ≤ -w.1) (hl : (level) j < (level) i)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ D₀*Real.log A)
    (hr : 15*(D₀*Real.log A) ≤ A^3)
    (hR : 0 < (size)/5+(cost₀))
    (hP : 2*((size)/5+(cost₀))+2*m.padding φ h.data.i s.grid ((level) j) ≤ (size))
    (ha : 16 ≤ Real.exp (β*A)) (hβ : 1/β ≤ Real.exp A)
    (hready : ReadySwitch s) (hsl : Alarm.Thermal.Slender (b.grid.atTime i))
    (a : PulseLensCharges q) {D : ℕ} (hH : 0 < H)
    (hV : b.EarlierSize i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) H c)
    (hb : 4*(b.front j).S ≤ (b.front i).S)
    (htest : b.EarlierTest i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X)
      (s.flat_shot b.grid j) H c (b.grid.scale i) (A^D*H) a.κ ((ℓ₀)*b.grid.scale i))
    (hfee : 2*relayPrice a A c H (b.front j).S (b.grid.scale i) (A^D*H)
      ((ℓ₀)*b.grid.scale i) ≤ A^(-90:ℝ)*H) :
    b.SpinCalm hi X H ((level) j) := by
  intro t u Q ν p hp₁ hp₂
  let x := tile t u
  let R := (ℓ₀)*b.grid.scale i
  let μ := Twin.law (ν₀) (b.spin_local_le hi t u)
  letI : IsProbabilityMeasure μ := Twin.lawProbability _ _
  let v := forward (r₀) w.2.1.2.1 X
  let g := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : SharedPrefix W ((level) i) (testing (size) x) μ := b.spin_prefix hi t u ha
  have hx := (s.flat_shot b.grid i).bound
  have hq : MeasurableSet Q := (h.safe_meas hx).inter (rest_event _ _ _ _ _)
  have he := b.spin_rest hd hs hi X hw hl hM hr hR hP x hc
  have hr' : 0 < b.grid.scale i := Real.exp_pos _
  have h₁ : 2 ≤ D₀*Real.log A := by linarith only [hM,φ.radius_nonneg,m.d.φ.radius_nonneg]
  have h₂ : 0 < R := mul_pos (zero_lt_two.trans_le h₁) hr'
  have heq : (size) = 15*R := by unfold R;ring
  have hsize := mul_le_mul_of_nonneg_right hr hr'.le
  have hsub : Q ⊆ h.safe ((level) j) := fun _ hz => Shot.later_safe h hl.le hz.1
  have hin := Measure.restrict_mono hsub (le_refl ν₀)
  have hrow : HeatRows ((ν₀).restrict Q) (b.earlierMark i X v g (s.flat_shot b.grid j))
      (b.front j).positive (A^D*H) :=
    ⟨htest.row.measured.mono_measure hin,htest.row.nonneg,
      fun y => (htest.row.prices y).mono_measure hin⟩
  have hnear (y : UnitTorus) (hy : y ∈ ({p.1,p.2}:Set UnitTorus)) : dist y x ≤ 2*R := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl
    · exact hp₁.trans (by change 3/2*R ≤ _;linarith only [h₂])
    exact hp₂.trans (by change 3/2*R ≤ _;linarith only [h₂])
  have hhalf : 2*(A^2*b.grid.scale i) ≤ A^3*b.grid.scale i := by
    rw [←mul_assoc,pow_succ' A 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [s.large] : 2 ≤ A) (sq_nonneg _)) hr'.le
  refine Capped.mono (b.spin_mix hd hs j i i hV hready hβ hl.le p hq (fun _ hz => hz.1)
    ?_ hc.left hc.right ?_ h₂.le a hsl hb hrow ?_)
    (hfee.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [s.large]) (by norm_num)) hH.le))
  · intro z hz y hy
    exact Rest.shift hz.2 (by linarith only [hnear y hy,hsize,heq,hhalf,h₂])
  · filter_upwards [ae_restrict_mem (hq.prod hq),ae_mono Measure.restrict_le_self he]
      with z hz hz' y hy f hf
    apply (hz' hz.1 hz.2 f ?_).1
    rw [heq]
    exact spin_rest_inside (hnear y hy) h₂.le le_rfl hf
  intro w hw'
  have hnear' : dist w.2 x ≤ 2*R := by
    refine (dist_triangle w.2 p.2 x).trans ?_
    change dist w.1 p.1 + dist w.2 p.2 < R/1000 at hw'
    change dist p.2 x ≤ 3/2*R at hp₂
    linarith only [hp₂,h₂,hw',show 0 ≤ dist w.1 p.1 from dist_nonneg]
  obtain ⟨L,E,hslot,hfee'⟩ := htest.price
  have hdiam := htest.diameter
  refine ((b.spin_start hd hi hw (hl.trans_le hx) hl hM x hc hR hP ?_ hV hH w ?_
    hslot).mono hfee').mono_measure (Measure.restrict_mono (Set.prod_mono hsub hsub) le_rfl)
  · exact hdiam.trans (by change R ≤ _;linarith only [heq,h₂])
  exact hnear'.trans (by linarith only [heq,h₂])

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
