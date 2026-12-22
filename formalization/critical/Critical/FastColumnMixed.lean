import Critical.FastColumnJet

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastColumnMixedSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastColumnMixedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

/-- Only three nonzero-frequency centered tests are used in a
change of reference. The two orientations of a mixed pair agree. -/
def Joined (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (s A B : ℝ) : Prop :=
  let v := vector d t (line a s) 0
  let T := markedVector d t a P (line a s) 0
  let Y := ordinary d t (line a s) 0
  JetCost μ Y v v t A ∧ JetCost μ Y T v t B ∧
    JetCost μ (tangentEntry d t a P (line a s) 0) v v t B

theorem quadratic_swap {C : Op} (h : Symmetric C) (u v : E₀) :
    quadratic C u v = quadratic C v u := by
  rw [quadratic,quadratic,← h]
  simpa only [inner_conj_symm] using Complex.conj_re (⟪v,C u⟫_ℂ)

theorem JetCost.connector_bound (h : JetCost μ X F G t A) (hx : MemLp X 2 μ)
    (f : FiniteColumn F) (g : FiniteColumn G)
    (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hA : 0 ≤ A) (hs : s ∈ Icc (0:ℝ) 1) :
    |cov μ (fun z => quadratic (connector t a s) (F z) (G z)) X| ≤
      jetPrice*‖a‖*A := by
  rw [cov_swap,← norm_neg a]
  exact h.bound hx f g ht hu (line_norm ha hs) hA (-a)

theorem Safe.joined (h : Safe d t a M) (hp : Mark P) (hu : t ≤ 1)
    (hs : s ∈ Icc (0:ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : Joined μ d t a P s A B) :
    |2*cov μ (energy d t a s 0) (ordinary d t (line a s) 0)| ≤ 2*(jetPrice*‖a‖*A) ∧
    |2*cov μ (markedEnergy d t a P s 0) (ordinary d t (line a s) 0)| +
      |2*cov μ (energy d t a s 0) (tangentEntry d t a P (line a s) 0)| ≤
        6*(jetPrice*‖a‖*B) := by
  let f := (h _ hs).column 0
  let g := FiniteColumn.freeze (h.markedMom hp 0) hs
  have hh := h.origin.positive
  have ha := h.origin.small
  have he := (h _ hs).ordinary_mem (μ := μ) 0
  have hd := (h.tangentMom hp 0).memLp (μ := μ) hs
  have h₁ := hc.1.connector_bound he f f hh hu ha hA hs
  have h₂ := hc.2.1.connector_bound he g f hh hu ha hB hs
  have h₃ := hc.2.2.connector_bound hd f f hh hu ha hB hs
  let U := fun z => quadratic (connector t a s) (markedVector d t a P (line a s) 0 z)
    (vector d t (line a s) 0 z)
  have he' : markedEnergy d t a P s 0 = fun z => 2 * U z := by
    funext z
    rw [markedEnergy,two_mul,quadratic_swap (connector_symmetric hh ha hs)
      (vector d t (line a s) 0 z)]
  rw [he',cov_scale_left]
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · exact mul_le_mul_of_nonneg_left h₁ zero_le_two
  unfold U energy
  linarith only [h₂,h₃]

end Critical.LinearFlow.Meter

