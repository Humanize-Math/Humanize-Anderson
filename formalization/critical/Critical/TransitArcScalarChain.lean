import Critical.TransitArcScalarJet
import Critical.TransitArcScalarAdd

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
variable [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ]
variable {X : ι → Slot Ω} {L R : Slot Ω} {B : Ω → ℝ}

def values (X : ι → Slot Ω) := fun j => (X j).value
def select (X : ι → Slot Ω) (i : ι) := fun j =>
  if j = i then (X j).tangent else (X j).value

def joined (μ : Measure Ω) (X : ι → Slot Ω) (i : ι) (L R : Slot Ω) :=
  orderedCumulantSplitSource μ (values X) i L.tangent R.value +
  orderedCumulantSplitSource μ (values X) i L.value R.tangent +
  ∑ j ∈ Finset.univ.erase i, orderedCumulantSplitSource μ (select X j) i L.value R.value

theorem raw_chain (X : ι → Slot Ω) (i : ι) (L R : Slot Ω) :
    raw μ (update X i (L.chain R)) = orderedCumulantSplitSource μ (values X) i L.value R.value := by
  have he := Warm.Formal.split (μ:=μ) (values X) L.value R.value i
  rw [show (fun i j : ι => Classical.propDecidable (i=j)) =
    (inferInstance : DecidableEq ι) from Subsingleton.elim _ _] at he
  rw [← he]
  unfold raw
  apply congrArg (uvOrderedCumulant μ)
  funext j
  by_cases hj : j = i
  · subst j; rw [update_self,update_self]; rfl
  rw [update_of_ne hj,update_of_ne hj]
  rfl

theorem linear_chain (hx : ∀ i, Guarded 1 (X i).value)
    (hl : Guarded 1 L.value) (hr : Guarded 1 R.value)
    (hl' : Guarded B L.tangent) (hr' : Guarded B R.tangent)
    (hb : Integrable B μ) (i : ι) :
    linear μ (update X i (L.chain R)) = joined μ X i L R := by
  have hs (Y : ι → Random Ω) (V W : Random Ω) :
      uvOrderedCumulant μ (update Y i (V*W)) = orderedCumulantSplitSource μ Y i V W := by
    have he := Warm.Formal.split (μ:=μ) Y V W i
    rw [show (fun i j : ι => Classical.propDecidable (i=j)) =
      (inferInstance : DecidableEq ι) from Subsingleton.elim _ _] at he
    exact he
  unfold linear joined
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · have he : select (update X i (L.chain R)) i = update (values X) i
        (L.tangent*R.value+L.value*R.tangent) := by
      funext j
      unfold select
      by_cases hj : j = i
      · subst j; rw [if_pos rfl,update_self,update_self]; rfl
      rw [if_neg hj,update_of_ne hj,update_of_ne hj]
      rfl
    have h₀ : Guarded B (L.tangent*R.value) := by simpa only [mul_one] using hl'.mul hr
    have h₁ : Guarded B (L.value*R.tangent) := by simpa only [one_mul] using hl.mul hr'
    change uvOrderedCumulant μ (select (update X i (L.chain R)) i) = _
    rw [he,update_add (X:=values X) hx h₀ h₁ hb,hs,hs]
  apply Finset.sum_congr rfl
  intro j hj
  change uvOrderedCumulant μ (select (update X i (L.chain R)) j) = _
  rw [← hs]
  apply congrArg (uvOrderedCumulant μ)
  funext l
  by_cases he : l = i
  · subst l
    rw [select,if_neg (Ne.symm (Finset.ne_of_mem_erase hj)),update_self,update_self]
    rfl
  rw [select,update_of_ne he,update_of_ne he]
  rfl

end Ordered
end Critical.Tangent.Cubic
