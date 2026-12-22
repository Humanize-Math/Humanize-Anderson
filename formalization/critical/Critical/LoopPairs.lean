import Critical.LoopWick
import Critical.LoopGraphs
import Critical.LoopScalar

/-! Spectral summands in the fourth-order variance, including
the two outer scalar insertions. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable (Q : KineticMatrix) (τ : ℝ)
local notation "I" => Grid 4

def greenAt (Q : KineticMatrix) (τ : ℝ) (j : I) := cutoffGreenSymbol τ (matrixSymbol Q j)

theorem green_even : greenAt Q τ (-k) = greenAt Q τ k := by
  have he : matrixSymbol Q (-k) = matrixSymbol Q k := by
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  rw [greenAt,greenAt,he]

theorem green_zero : greenAt Q τ 0 = 1-Real.exp (-τ) := by
  simp [greenAt,cutoffGreenSymbol,freeHeatSymbol,matrixSymbol,matrixForm,
    periodicFrequency,gridPoint]

def fourthTerm (p : I × I) :=
  greenAt Q τ p.1 * greenAt Q τ p.2 *
    (double_pair φ W i p.1 p.2 + 2*triple_pair φ W i p.1 p.2)

def crossTerm (k : I) :=
  covariance φ i.ε k^2 * greenAt Q τ k^2

def outerTerm (k : I) :=
  2*greenAt Q τ 0*first φ i.ε τ Q k

theorem fourth_decomposition (j : I) :
    fourthTerm φ W i Q τ (k,j) = combined (lattice φ i.ε τ Q)
      (crossTerm φ i Q τ) (outerTerm φ i Q τ) (k,j) := by
  have hg (l : I) : cutoffGreenSymbol τ (matrixSymbol Q l) = greenAt Q τ l := rfl
  simp only [fourthTerm,two_contractions,three_contractions,combined,crossTerm,outerTerm,
    lattice,TwoLoop.Return.first,hg]
  change greenAt Q τ k * greenAt Q τ j * _ = _
  split_ifs with h₁ h₂ h₃ h₄ <;> try subst j
  all_goals try simp only [neg_eq_zero] at *
  all_goals try subst k
  all_goals try simp only [green_even,neg_zero]
  all_goals ring

end Critical.Trajectory.FirstContact.Outer
