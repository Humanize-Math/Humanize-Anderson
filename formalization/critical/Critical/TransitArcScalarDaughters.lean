import Critical.TransitArcScalarChain

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}
variable {ι : Type} {A : ι → Ω → ℝ} {U : ι → ℝ → Random Ω}
    {F : ι → I → Random Ω}


namespace Ordered


def one (X : ι → Slot Ω) (L : Slot Ω) (S : Finset ι) : Option S → Slot Ω :=
  fun j => j.elim L (fun i => X i.1)

def two (X : ι → Slot Ω) (L R : Slot Ω) (S : Finset ι) : Option (Option S) → Slot Ω :=
  fun j => j.elim L (one X R S)

variable (μ) (X : ι → Slot Ω) (L R : Slot Ω) (S : Finset ι)

theorem one_raw : raw μ (one X L S) = oneRootOrderedCumulant μ (values X) L.value S := by
  apply congrArg (uvOrderedCumulant μ)
  funext j
  cases j <;> rfl

theorem two_raw : raw μ (two X L R S) =
    twoRootOrderedCumulant μ (values X) L.value R.value S := by
  apply congrArg (uvOrderedCumulant μ)
  funext j
  rcases j with _|(_|i) <;> rfl

variable [DecidableEq ι]

theorem one_linear : linear μ (one X L S) =
    oneRootOrderedCumulant μ (values X) L.tangent S +
      ∑ j ∈ S, oneRootOrderedCumulant μ (select X j) L.value S := by
  rw [linear,Fintype.sum_option]
  congr 1
  · apply congrArg (uvOrderedCumulant μ)
    funext j
    cases j <;> simp [one,values]
  rw [← Finset.sum_attach S (fun j => oneRootOrderedCumulant μ (select X j) L.value S)]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (uvOrderedCumulant μ)
  funext j
  rcases j with _|j
  · simp [one]
  simp [one,select,Subtype.ext_iff]

theorem two_linear : linear μ (two X L R S) =
    twoRootOrderedCumulant μ (values X) L.tangent R.value S +
    twoRootOrderedCumulant μ (values X) L.value R.tangent S +
      ∑ j ∈ S, twoRootOrderedCumulant μ (select X j) L.value R.value S := by
  rw [linear,Fintype.sum_option,Fintype.sum_option,add_assoc]
  congr 1
  · apply congrArg (uvOrderedCumulant μ)
    funext j
    rcases j with _|(_|j) <;> simp [one,two,values]
  congr 1
  · apply congrArg (uvOrderedCumulant μ)
    funext j
    rcases j with _|(_|j) <;> simp [one,two,values]
  rw [← Finset.sum_attach S (fun j => twoRootOrderedCumulant μ (select X j) L.value R.value S)]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (uvOrderedCumulant μ)
  funext j
  rcases j with _|(_|j) <;> simp [one,two,select,Subtype.ext_iff]

end Ordered
end Critical.Tangent.Cubic
