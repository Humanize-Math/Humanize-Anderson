import Critical.StayMaximum
import Critical.SeedCut

/-! The lifted anisotropic heat measure is a finite sum of independent
one-dimensional Gaussian shifts. The choice of rank decomposition will
drop out in both the Fourier identity and the tail bound. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

structure Basis (G : KineticMatrix) where
  I : Type
  [finite : Fintype I]
  v : I → X
  identity : ∀ k : Grid 4,
    matrixSymbol G k = 1 + ∑ i : I, (∑ j, periodicFrequency 1 k j * v i j)^2

attribute [instance] Basis.finite

def basis (hG : matrixCube G (1/8)) : Basis G := by
  exact Classical.choice (show Nonempty (Basis G) by
    obtain ⟨I,hI,v,hv⟩ := Stay.Source.matrix_ranks G hG
    exact ⟨@Basis.mk G I hI v hv⟩)

namespace Basis
variable (b : Basis G)

theorem diagonal (j : Fin 4) : (∑ i, (b.v i j)^2) = G j j := by
  let k : Grid 4 := fun l => if l = j then 1 else 0
  have hh (l : Fin 4) : periodicFrequency 1 k l = if l = j then 2*Real.pi else 0 := by
    by_cases h : l = j <;> simp [k,periodicFrequency,gridPoint,h]
  have he := b.identity k
  unfold matrixSymbol matrixForm at he
  simp only [hh,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    mul_ite,mul_zero,mul_pow,← Finset.mul_sum] at he
  apply mul_left_cancel₀ (by positivity : (2*Real.pi)^2 ≠ 0)
  linarith only [he]

def draw (b : Basis G) (z : b.I → ℝ) : X := fun j => ∑ i, z i * b.v i j

theorem draw_continuous : Continuous b.draw := by
  unfold draw
  fun_prop

def source (b : Basis G) (hσ : 0 < σ) :=
  Measure.pi (fun _ : b.I => gaussianReal 0 (⟨2*σ,by positivity⟩ : ℝ≥0))

def law (b : Basis G) (hσ : 0 < σ) : Measure X := (b.source hσ).map b.draw

instance source_probability (b : Basis G) (hσ : 0 < σ) :
    IsProbabilityMeasure (b.source hσ) := by unfold source;infer_instance

instance law_probability (b : Basis G) (hσ : 0 < σ) :
    IsProbabilityMeasure (b.law hσ) :=
  ⟨by rw [law,Measure.map_apply b.draw_continuous.measurable .univ,preimage_univ,measure_univ]⟩

#print axioms diagonal
end Basis
end Critical.Shield.Prescribed.Phi
