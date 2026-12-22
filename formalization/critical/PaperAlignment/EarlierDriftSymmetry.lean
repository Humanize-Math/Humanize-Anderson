import PaperAlignment.EarlierDriftBoundary

/-! Either end of a chosen old boundary can pay the separation fee. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3800000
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
variable {θ C : ℝ} {i j k l n f p : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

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
variable {y : ℝ}


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


local notation "UV" => UnitTorusL2

variable {K₂ Z : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "depth" => largePower θ (chosenPower Z) (2*n)

include P W in
theorem earlier_drift_symmetry {d : Board s w N θ M} {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g : EarlierDrift} {g₀ : TrueRule q}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (index : Fin (2*(2*n)+1))
    {z z' : ℕ → Ω} {p : PT} :
    let i := candidate θ (chosenPower Z) k index
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) index.val).trans hk.le
    Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i → rad i ≤ Real.exp y/(n₀)^Z →
    (∀ v, v = z ∨ v = z' → ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      (d.room.self_of_nhds).Vacant v u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) →
    ∀ x : UnitTorus, ∀ R : ℝ, 0 ≤ R → g.test d.room.self_of_nhds e.bound e.arc R x z z' →
    (∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g₀ u z' z) ∧
    (dist x p.1 ≤ R/240 → dist x p.2 ≤ R/240 →
      ∃ hj : (ind i) ≤ s.grid.firstFace y, ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
        g.columns d.room.self_of_nhds hj e.bound (s.scheduled d.fit d.small hi).arc e.arc R u z z') := by
  intro i hi hal hau hv x R _ hs
  have his : i ≤ k := candidate_le _
  obtain ⟨_,hl',hu'⟩ := shot_between (Ω:=Ω) (P:=P) (W:=W) (s:=s) (d:=d) hk hl hu
  have hi'' := (d.level_le hk.le his hr).trans hl'
  obtain ⟨hb,hn⟩ := d.point_ratios hi e hA hZ hal hau
  refine ⟨?_,?_⟩
  · intro u hm
    have H := g₀.solve d.room.self_of_nhds hi'' e.bound
      (s.scheduled d.fit d.small hi).arc e.arc (by linarith only [hA]) t.slender hb u z'
      (d.point_vacant hi hu hu' (hv z' (.inr rfl) u hm))
    exact ⟨H.1,fun v T hT hv' => H.2 hT hv' z
      (d.point_vacant hi hu hu' (hv z (.inl rfl) u hm))⟩
  intro hx hx'
  refine ⟨hi'',?_⟩
  have hc : ∀ u ∈ ({p.1,p.2} : Set UnitTorus),
      g.columns d.room.self_of_nhds hi'' e.bound
        (s.scheduled d.fit d.small hi).arc e.arc R u z z' := by
    intro u hu₀
    have hh v (hw : v = z ∨ v = z') := d.point_vacant hi hu hu' (hv v hw u hu₀)
    have hxu : dist x u ≤ R/240 := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu₀
      rcases hu₀ with rfl|rfl
      · exact hx
      exact hx'
    exact hs hi'' (s.scheduled d.fit d.small hi).arc hb u hxu
      (hh z (.inl rfl)) (hh z' (.inr rfl))
  exact hc

end Board
end Gauge
end Critical.Shield.Method.Vary