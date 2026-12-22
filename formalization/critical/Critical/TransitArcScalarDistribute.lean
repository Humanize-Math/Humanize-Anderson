import Critical.TransitArcScalarDaughters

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

theorem one_unmarked {j : ι} (hj : j ∉ S) :
    oneRootOrderedCumulant μ (select X j) L.value S =
      oneRootOrderedCumulant μ (values X) L.value S := by
  apply congrArg (uvOrderedCumulant μ)
  funext k
  rcases k with _|k
  · rfl
  have hn : k.1 ≠ j := fun he => hj (he ▸ k.2)
  change select X j k.1 = values X k.1
  rw [select,if_neg hn]
  rfl

omit [MeasurableSpace Ω] in
private theorem collect (hs : S ⊆ H) (f g : ι → ℂ) (u v : ℂ)
    (hf : ∀ j ∈ H \ S, f j = u) (hg : ∀ j ∈ S, g j = v) :
    (∑ j ∈ H, f j * g j) = (∑ j ∈ S, f j) * v + u * (∑ j ∈ H \ S, g j) := by
  rw [← Finset.sum_sdiff hs,Finset.sum_mul,Finset.mul_sum,add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_)
    (Finset.sum_congr rfl fun j hj => ?_)
  · rw [hg j hj]
  rw [hf j hj]

theorem distribute (hs : S ⊆ H) :
    (∑ j ∈ H,
      oneRootOrderedCumulant μ (select X j) L.value S *
      oneRootOrderedCumulant μ (select X j) R.value (H \ S)) =
    (∑ j ∈ S, oneRootOrderedCumulant μ (select X j) L.value S) *
      oneRootOrderedCumulant μ (values X) R.value (H \ S) +
    oneRootOrderedCumulant μ (values X) L.value S *
      (∑ j ∈ H \ S, oneRootOrderedCumulant μ (select X j) R.value (H \ S)) := by
  exact collect hs _ _ _ _ (fun j hj => one_unmarked μ X L (Finset.mem_sdiff.mp hj).2)
    (fun j hj => one_unmarked μ X R (show j ∉ H \ S from fun hn => (Finset.mem_sdiff.mp hn).2 hj))

theorem pair_linear (hs : S ⊆ H) :
    oneRootOrderedCumulant μ (values X) L.tangent S *
      oneRootOrderedCumulant μ (values X) R.value (H \ S) +
    oneRootOrderedCumulant μ (values X) L.value S *
      oneRootOrderedCumulant μ (values X) R.tangent (H \ S) +
    (∑ j ∈ H, oneRootOrderedCumulant μ (select X j) L.value S *
      oneRootOrderedCumulant μ (select X j) R.value (H \ S)) =
    linear μ (one X L S) * raw μ (one X R (H \ S)) +
    raw μ (one X L S) * linear μ (one X R (H \ S)) := by
  rw [distribute μ X L R hs,one_linear,one_linear,one_raw,one_raw,add_mul,mul_add]
  exact add_add_add_comm _ _ _ _

end Ordered
end Critical.Tangent.Cubic
