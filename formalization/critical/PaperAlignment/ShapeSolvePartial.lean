import PaperAlignment.ShapeSolveMesh

/-! Integrating the open-arc forcing only up to the observation clock. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solvePartialOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

variable {D : ℝ} {J : ℕ → ℝ}
local notation "distance₀" => Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1))
local notation "pay" => Cubic.pairCost (2048*(D*g*H))

def Quoted (X : Bloc) (j : ℕ) (g H D : ℝ) (J : ℕ → ℝ) : Prop :=
  0 ≤ D ∧ D ≤ Cubic.allowanceScale N ∧
  Cubic.fare J (indices j) (indices (j+1)) (rtime j) (rtime (j+1)) ≤ Cubic.allowanceScale N ∧
  (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let V := shapeRecords h (rad 0) X l b
      Cubic.ThermalVariation (Cubic.force ν₀ (Readout.reference h.data) b V)
        (radiusTime b) (radiusTime b) (Cubic.pairCost (2048*(D*g*H))) ∧
      Cubic.Entries ν₀ V (radiusTime b) D g H ∧
      radiusTime b*‖Cubic.avg ν₀ (V 0 0).value‖ ≤ D*g^2) ∧
  ∀ l ∈ Set.Ico (indices j) (indices (j+1)), let x := F.grid.logPoint (l+1)
      Cubic.ThermalVariation (Cubic.paired ν₀ (shapeRecords h (rad 0) X (l+1) x) -
        Cubic.paired ν₀ (shapeRecords h (rad 0) X l x))
        (radiusTime x) (radiusTime x) (20480*(2048*(J l*(D*g*H)))) ∧
      Cubic.JumpTerms ν₀ (shapeRecords h (rad 0) X l x) (shapeRecords h (rad 0) X (l+1) x)
        g H x (J l)

variable {h}

theorem Quoted.jump (e : Quoted (N:=N) (τ:=τ) h X j g H D J)
    (hg : 0 ≤ g) (hh : 0 ≤ H) (l : ℕ) (hl : l ∈ Set.Ico (indices j) (indices (j+1))) :
    let x := F.grid.logPoint (l+1)
    Cubic.ThermalVariation (Cubic.paired ν₀ (history (l+1) x) - Cubic.paired ν₀ (history l x))
      (radiusTime x) (radiusTime x) (J l*pay) := by
  obtain ⟨h₁,h₂⟩ := e.2.2.2.2 l hl
  have ht := Stay.traceMass_nonneg
  refine h₁.weaken ?_ (Alarm.Mass.pos _).le
  unfold Cubic.pairCost
  linarith only [mul_nonneg ht (mul_nonneg h₂.positive (mul_nonneg (mul_nonneg e.1 hg) hh))]

include hw in
theorem Quoted.partial {board₀ : Sensor ν₀ N A τ} (e : Quoted (N:=N) (τ:=τ) h X j g H D J)
    (hm : MovingProbes m) (hj : j < endIndex) (hc : Faces h board₀) (hg : 0 ≤ g) (hh : 0 ≤ H)
    {i : ℕ} (hi : i ∈ Set.Icc (indices j) (indices (j+1))) {t : ℝ}
    (hy : t ∈ F.grid.arc i) (hx : t ∈ Set.Icc (rtime j) (rtime (j+1))) :
    Cubic.ThermalVariation (Cubic.paired ν₀ (history i t) - board₀.symbol j X)
      (rad j ^ 2) (radiusTime t) (distance₀ * pay) := by
  have ht := Stay.traceMass_nonneg
  have hd := e.1
  have hD : 0 ≤ pay := by unfold Cubic.pairCost; positivity
  have h₁ := (F.pinned r₀).scheduled board₀.fit hc.small hj.le
  have h₂ := (F.pinned r₀).scheduled board₀.fit hc.small hj
  have he := shape_thermal (X:=X) (σ:=rad 0) (J:=J) h hw hm h₁.arc hy hx.1 hi.1
    (hi.2.trans h₂.bound) hD
    (fun l hl b hb hu => (e.2.2.2.1 l ⟨hl.1,hl.2.trans hi.2⟩ b hb ⟨hu.1,hu.2.trans hx.2⟩).1)
    (fun l hl => e.jump hg hh l ⟨hl.1,hl.2.trans_le hi.2⟩)
  rw [← hc.mean j hj.le X,← board₀.slot_time j hj.le]
  refine he.weaken (mul_le_mul_of_nonneg_right ?_ hD) (Alarm.Mass.pos _).le
  unfold Cubic.fare
  exact add_le_add (sub_le_sub hx.2 le_rfl)
    (Finset.sum_le_sum_of_subset_of_nonneg (by
      intro l hl
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hl
      exact Finset.mem_Ico.mpr ⟨hl,hu.trans_le hi.2⟩)
      (fun l hl _ => (e.2.2.2.2 l (Finset.mem_Ico.mp hl)).2.positive))

end ShapeGauges
end Critical.Shield.Method.Vary
