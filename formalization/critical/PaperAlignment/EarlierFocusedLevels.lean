import PaperAlignment.EarlierProbePrefix

/-! The finite list can be chosen to consist solely of layers witnessed by
one of the two masks, with every prefix simultaneously covered. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedLevelsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [StandardBorelSpace Ω] [Nonempty Ω]

def EarlierLit (x : UnitTorus) (y : ℝ) (z z' : ℕ → Ω) (j : ℕ) :=
  ∃ a : UnitTorus, dist a x ≤ A^3*Real.exp y ∧
    ((h₀).mask j z a ≠ 0 ∨ (h₀).mask j z' a ≠ 0)

include e in
theorem earlier_lit_list {hi : i ≤ endIndex} {X : TangentV}
    (hz : d.ChangeCells i hi X y n x z) (hz' : d.ChangeCells i hi X y n x z') :
    let I := Finset.Ico (ind i) (face)
    let Q := d.inserted hi X z
    let U := d.inserted hi X z'
    ∃ H : Finset ℕ, H.card ≤ 2*n ∧ H ⊆ I ∧
      (∀ j ∈ H, d.EarlierLit x y z z' j) ∧
      simultaneousCharges s x y I H Q U ∧
      simultaneousCharges s x y I H (fun _ => 0) Q ∧
      simultaneousCharges s x y I H (fun _ => 0) U := by
  classical
  intro I Q U
  obtain ⟨V,hV,hv⟩ := hz
  obtain ⟨T,hT,ht⟩ := hz'
  let H := I.filter (d.EarlierLit x y z z')
  have hs : H ⊆ (V ∪ T).image Sigma.fst := by
    intro j hj
    obtain ⟨hj,a,ha,hm⟩ := Finset.mem_filter.mp hj
    set u : (l : ℕ) × Fin (s.grid.tiles l).n := ⟨j,(s.grid.tiles j).label a⟩
    refine Finset.mem_image.mpr ⟨u,?_,rfl⟩
    rw [Finset.mem_union]
    rcases hm with hm|hm
    · exact Or.inl (Classical.byContradiction fun hh => hm (hv _ hj _ ha hh).1)
    exact Or.inr (Classical.byContradiction fun hh => hm (ht _ hj _ ha hh).1)
  have hc : H.card ≤ 2*n := (Finset.card_le_card hs).trans
    (Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by omega)))
  have hh (j) (hj : j ∈ I) (hn : j ∉ H) (u) (hd : dist u x ≤ A^3*Real.exp y) :
      Q j u = 0 ∧ U j u = 0 := by
    have hh : ¬ ((h₀).mask j z u ≠ 0 ∨ (h₀).mask j z' u ≠ 0) := fun h => hn (Finset.mem_filter.mpr ⟨hj,u,hd,h⟩)
    push_neg at hh
    exact ⟨(h₀).vanishing _ _ _ _ _ hh.1,(h₀).vanishing _ _ _ _ _ hh.2⟩
  refine ⟨H,hc,Finset.filter_subset _ _,fun _ hj => (Finset.mem_filter.mp hj).2,?_,?_,?_⟩
  · intro R hR
    exact innerCharge_restrict fun j hj hn u hd => by
      obtain ⟨h₁,h₂⟩ := hh j hj hn u (hd.trans (innerCharge_window e hR (Finset.mem_Ico.mp hj).2))
      exact h₂.trans h₁.symm
  · intro R hR
    exact innerCharge_restrict fun j hj hn u hd =>
      (hh j hj hn u (hd.trans (innerCharge_window e hR (Finset.mem_Ico.mp hj).2))).1
  intro R hR
  exact innerCharge_restrict fun j hj hn u hd =>
    (hh j hj hn u (hd.trans (innerCharge_window e hR (Finset.mem_Ico.mp hj).2))).2

end Board
end Gauge
end Critical.Shield.Method.Vary