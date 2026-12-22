import PaperAlignment.EarlierInner
import PaperAlignment.EarlierPath

/-! The same at most 2n local layers pay for masks and derivatives on both samples. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



variable {x : UnitTorus} {z z' : ℕ → Ω}
local notation "UV" => UnitTorusL2
local notation "Q₀" => C(UnitTorus,ℝ)
open Shot

variable {D : Finset ℕ}
local notation "face" => s.grid.firstFace y

include e in
theorem innerCharge_window (hR : R ≤ A^3*Real.exp y) {j : ℕ} (hj : j < face) :
    R/5 + Real.sqrt (s.grid.t (j+1)) ≤ A^3*Real.exp y := by
  have ht := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (face) ≤ RealAxis.HeatSymbol.time (-y) at ht
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht
  have h₂ : Real.sqrt (s.grid.t (j+1)) ≤ Real.exp y :=
    Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, (s.grid.increasing hj e.bound).trans ht⟩
  have h₃ : (2:ℝ) ≤ A^3 := by
    have hh : (2:ℝ) ≤ A := by linarith only [s.large]
    exact hh.trans (le_self_pow₀ (by linarith) (by decide))
  linarith only [hR,h₂,Real.exp_pos y,mul_le_mul_of_nonneg_right h₃ (Real.exp_pos y).le]

def simultaneousCharges (s : Gauge W φ m B A) (x : UnitTorus) (y : ℝ)
    (D H : Finset ℕ) (Q U : ℕ → Q₀) :=
  ∀ R ≤ A^3*Real.exp y, innerCharge s x R D Q U = innerCharge s x R (D ∩ H) Q U

variable [StandardBorelSpace Ω] [Nonempty Ω]

include e in
theorem local_changes {hi : i ≤ endIndex} {X : TangentV}
    (hz : d.ChangeCells i hi X y n x z) (hz' : d.ChangeCells i hi X y n x z') :
    let I := Finset.Ico (ind i) (face)
    ∃ H : Finset ℕ, H.card ≤ 2*n ∧ simultaneousCharges s x y I H (fun j => (h₀).mask j z) (fun j => (h₀).mask j z') ∧
      simultaneousCharges s x y I H (d.inserted hi X z) (d.inserted hi X z') := by
  intro I
  obtain ⟨U,hU,hu⟩ := hz
  obtain ⟨V,hV,hv⟩ := hz'
  let H := (U ∪ V).image Sigma.fst
  have hh (j) (hj : j ∈ I) (hn : j ∉ H) (u) (hd : dist u x ≤ A^3*Real.exp y) :
      (h₀).mask j z' u = (h₀).mask j z u ∧ d.inserted hi X z' j u = d.inserted hi X z j u := by
    have hn' : (⟨j,(s.grid.tiles j).label u⟩ : (l : ℕ) × Fin (s.grid.tiles l).n) ∉ U ∪ V :=
      fun h => hn (Finset.mem_image.mpr ⟨_,h,rfl⟩)
    rw [Finset.mem_union,not_or] at hn'
    obtain ⟨h₁,h₂⟩ := hu j hj u hd hn'.1
    obtain ⟨h₃,h₄⟩ := hv j hj u hd hn'.2
    exact ⟨h₃.trans h₁.symm,h₄.trans h₂.symm⟩
  refine ⟨H, Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by omega)),?_,?_⟩
  · intro R hR
    exact innerCharge_restrict fun j hj hn u hd =>
      (hh j hj hn u (hd.trans (innerCharge_window e hR (Finset.mem_Ico.mp hj).2))).1
  intro R hR
  exact innerCharge_restrict fun j hj hn u hd =>
    (hh j hj hn u (hd.trans (innerCharge_window e hR (Finset.mem_Ico.mp hj).2))).2

end Board
end Gauge
end Critical.Shield.Method.Vary