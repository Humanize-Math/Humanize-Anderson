import Critical.TransitArcScalarDistribute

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
variable [DecidableEq ι]

variable (μ) (X : ι → Slot Ω) (L R : Slot Ω) {H S : Finset ι}

variable [Fintype ι]

def branch (i : ι) :=
  let H := hierarchyRemaining i
  raw μ (two X L R H) + ∑ S ∈ H.powerset, raw μ (one X L S) * raw μ (one X R (H \ S))

def response (i : ι) :=
  let H := hierarchyRemaining i
  linear μ (two X L R H) + ∑ S ∈ H.powerset,
    (linear μ (one X L S) * raw μ (one X R (H \ S)) +
     raw μ (one X L S) * linear μ (one X R (H \ S)))

theorem ordinary_branch (i : ι) :
    orderedCumulantSplitSource μ (values X) i L.value R.value = branch μ X L R i := by
  simp only [orderedCumulantSplitSource,branch,two_raw,one_raw]
  all_goals rw [show (fun i j : ι => Classical.propDecidable (i=j)) =
    (inferInstance : DecidableEq ι) from Subsingleton.elim _ _]

private theorem reorder (a b c d e f : ℂ) :
    a + b + (c+d) + (e+f) = a+c+e + (b+d+f) := by
  abel

theorem marked_branch (i : ι) : joined μ X i L R = response μ X L R i := by
  have he : Finset.univ.erase i = hierarchyRemaining i := by
    ext j
    simp [hierarchyRemaining]
  simp only [joined,orderedCumulantSplitSource,Finset.sum_add_distrib,he,response]
  rw [show (fun i j : ι => Classical.propDecidable (i=j)) =
    (inferInstance : DecidableEq ι) from Subsingleton.elim _ _]
  rw [reorder,two_linear]
  congr 1
  rw [Finset.sum_comm (s:=hierarchyRemaining i), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S hs => pair_linear (H:=hierarchyRemaining i) μ X L R (Finset.mem_powerset.mp hs)

end Ordered
end Critical.Tangent.Cubic
