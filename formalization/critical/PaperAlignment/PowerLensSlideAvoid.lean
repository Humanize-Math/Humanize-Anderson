import PaperAlignment.PowerLensSlideData
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlideAvoid : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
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
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot

private def switchPrice (β : ℝ) (n j : ℕ) (u : ℝ) :=
  ((1+β)^j * Real.exp (-2*((n:ℝ)+1))) / (8*u^2) - 4

def switchPrices (β : ℝ) :=
  Set.range (fun x : ℕ × ℕ × ℕ => switchPrice β x.1 x.2.1 (x.2.2:ℝ)⁻¹) ∪
  Set.range (fun x : ℕ × ℕ => switchPrice β x.1 x.2 (Real.exp (-(x.1:ℝ)/100)))

theorem unbounded_switch_choice (β b : ℝ) : ∃ B : ℝ, b < B ∧ B ∉ switchPrices β := by
  by_contra! h
  have hc : (switchPrices β).Countable := (Set.countable_range _).union (Set.countable_range _)
  let f : ℝ → ℝ := fun x => b + Real.exp x
  have hf : Function.Injective f := by
    intro x y he
    exact Real.exp_injective (add_left_cancel he)
  refine Set.not_countable_univ (α:=ℝ)
    (Set.countable_of_injective_of_countable_image (f:=f) hf.injOn (hc.mono ?_))
  rintro _ ⟨x,_,rfl⟩
  exact h _ (lt_add_of_pos_right _ (Real.exp_pos _))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem switch_formula {n : ℕ} (s : Gauge W φ m B (n:ℝ))
    (hβ : q.setup.g = β) {j : ℕ} (hj : j < s.grid.k) :
    s.grid.t j = ((1+β)^j * Real.exp (-2*((n:ℝ)+1))) / (8*(2+1+B+1)) := by
  induction j with
  | zero =>
    rw [s.grid.start,pow_zero,one_mul,micro,record_length,Nat.floor_natCast]
  | succ j ih =>
    rw [←s.grid.full j hj,hβ,ih (Nat.lt_of_succ_lt hj),pow_succ']
    ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem switches_avoid_boundaries {n : ℕ} (s : Gauge W φ m B (n:ℝ))
    (hB : 0 < B) (hβ : q.setup.g = β) (havoid : B ∉ switchPrices β)
    {j : ℕ} (hj : j < s.grid.k) (N θ : ℝ) (k : ℕ) :
    Real.exp (s.grid.logPoint j) ≠ Tangent.Radii.radius N (n:ℝ) θ k := by
  intro he
  let r := Tangent.Radii.radius N (n:ℝ) θ k
  have hr : 0 < r := (Real.exp_pos _).trans_eq he
  have hs : s.grid.t j = r^2 := by
    rw [Mesh.logPoint,min_eq_left hj.le,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at he
    exact (Real.sq_sqrt (s.grid.pos j).le).symm.trans (congrArg (·^2) he)
  rw [switch_formula s hβ hj] at hs
  have hb : B = switchPrice β n j r := by
    unfold switchPrice
    rw [(div_eq_iff (by positivity : 8*(2+1+B+1) ≠ 0)).mp hs]
    field_simp
    ring
  apply havoid
  rw [hb]
  unfold r Tangent.Radii.radius
  split
  · exact Or.inl ⟨(n,j,⌈Real.exp (-Tangent.Radii.phase N (n:ℝ) θ k)⌉₊),rfl⟩
  · exact Or.inr ⟨(n,j),rfl⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
