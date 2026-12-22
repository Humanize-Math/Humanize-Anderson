import PaperAlignment.EarlierPointRate

/-! A single Lᵖ error dominates the errors for the entire candidate
list, before the sample and the pair of endpoints are examined. -/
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

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pack_errors {K₂ : ℝ} (h : (n:ℝ) ≤ A)
    {Y : Fin n → (ℕ → Ω) → ℝ}
    (hy : ∀ i, Bound ν₀ 256 (Y i) (Real.exp (-(K₂+1)*A))) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (Real.exp (-K₂*A)) ∧ ∀ z i, Y i z ≤ Z z := by
  have hh := Bound.uniform_sum (T := fun i z => ‖Y i z‖) (by decide)
    Finset.univ (fun i _ => (hy i).norm)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  refine ⟨_,hh.mono ?_,fun z i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => ‖Y i z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))⟩
  have he : (n:ℝ) ≤ Real.exp A := by linarith only [h,Real.add_one_le_exp A]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

variable {Z K₂ y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus

structure PointTable (d : Board s w N θ M) (hk : k < endIndex)
    (e : s.Shot y) (X : TangentV) (Z : ℝ) (n : ℕ) (g : LegRule q) (K₂ : ℝ) where
  panel : ∀ a : Fin (2*(2*n)+1), d.Panel (k := candidate θ (chosenPower Z) k a)
    ((candidate_le _).trans hk.le) X
  error : (ℕ → Ω) → ℝ
  price : Bound ν₀ 256 error (Real.exp (-K₂*A))
  volume : ∀ a : Fin (2*(2*n)+1),
    let i := candidate θ (chosenPower Z) k a
    let hi : i ≤ endIndex := (candidate_le _).trans hk.le
    let C := pulsePrice (d.point e).S (d.site hi).S g.L A g.κ
    C*(2*A^25+5)^4 * (2*(A^2*(A^2*Real.exp y)))^4 ≤
      A^((largePower θ (chosenPower Z) (2*n))*2*5+123)
  estimate : ∀ᵐ z ∂ν₀, ∀ a : Fin (2*(2*n)+1),
    let i := candidate θ (chosenPower Z) k a
    let hi : i ≤ endIndex := (candidate_le _).trans hk.le
    let r := A^2*Real.exp y
    let C := pulsePrice (d.point e).S (d.site hi).S g.L A g.κ
    z ∈ d.room.self_of_nhds.safe (level s N θ i) →
    ∀ (x : UnitTorus) (p : PT), dist p.1 x ≤ r → dist p.2 x ≤ r →
    (∀ t ∈ ({p.1,p.2} : Set UnitTorus), d.room.self_of_nhds.Vacant z t
      r (2*((d.site hi).S/16)) (level s N θ i) (s.grid.firstFace y)) →
    ‖d.pointOld e hi X z p‖ ≤ scaling w A (Tangent.Radii.radius N A θ 0) X *
      (C * (panel a).sum x r g.κ z + error z)

end Board
end Gauge
end Critical.Shield.Method.Vary