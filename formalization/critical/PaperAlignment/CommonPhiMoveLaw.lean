import PaperAlignment.CommonPhiDelayedEnergy
import Critical.AlarmTapeShift

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMoveLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

section
variable {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Z]
  {μ : Measure X} {f g : X → Y} {u v : X → Z}

private theorem image_mono (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) (he : μ.map f = μ.map g)
    (h : ∀ x y, f x = g y → u x = v y) {S : Set Z} (hS : MeasurableSet S) :
    μ (u ⁻¹' S) ≤ μ (v ⁻¹' S) := by
  have hd : Disjoint (f '' (u ⁻¹' S)) (g '' (v ⁻¹' S)ᶜ) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hy'⟩
    exact hy (show v y ∈ S by rw [← h x y hy'.symm]; exact hx)
  obtain ⟨T,ht,hc,hm⟩ := ((hu hS).analyticSet_image hf).measurablySeparable
    ((hv hS).compl.analyticSet_image hg) hd
  have h₁ : u ⁻¹' S ⊆ f ⁻¹' T := fun x hx => ht (Set.mem_image_of_mem _ hx)
  have h₂ : g ⁻¹' T ⊆ v ⁻¹' S := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hc (Set.mem_image_of_mem g (Set.mem_compl hn)) hx
  refine (measure_mono h₁).trans (le_trans ?_ (measure_mono h₂))
  rw [← Measure.map_apply hf hm,← Measure.map_apply hg hm,he]

/-- Equality in law via translated finite input tapes. The two
functions need only agree on pairs with the same translated input. -/
theorem tape_law (hf : Measurable f) (hg : Measurable g)
    (hu : Measurable u) (hv : Measurable v) (he : μ.map f = μ.map g)
    (h : ∀ x y, f x = g y → u x = v y) :
    μ.map u = μ.map v := by
  ext S hS
  rw [Measure.map_apply hu hS,Measure.map_apply hv hS]
  exact le_antisymm (image_mono hf hg hu hv he h hS)
    (image_mono hg hf hv hu he.symm (fun x y h' => (h y x h'.symm).symm) hS)

end

variable [StandardBorelSpace Ω]
include h in
theorem moved_law {Z : Type} [MeasurableSpace Z]
    (j : ℕ) (y : UnitTorus) {f g : (ℕ → Ω) → Z} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ u v, move y (m.data W φ h.allowed.data.i a.grid j (restore W u)) =
      m.data W φ h.allowed.data.i a.grid j (restore W v) → f u = g v) :
    (P₀).map f = (P₀).map g := by
  let i := h.allowed.data.i
  let T := m.data W φ i a.grid j ∘ restore W
  have ht : Measurable T := (m.data_measurable W φ i a.grid j).comp (restore_measurable W)
  refine tape_law ((move_measurable y j).comp ht) ht hf hg ?_ he
  rw [← Measure.map_map (move_measurable y j) ht]
  unfold T
  rw [m.restore_law W φ i a.grid j]
  exact (tape_preserving W φ i m a.grid j y).map_eq

end PhiPlane
end Critical.Shield.Prescribed
