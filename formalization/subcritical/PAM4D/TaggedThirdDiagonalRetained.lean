import PAM4D.TaggedThirdWilsonPlacement
import PAM4D.TaggedSingletonRegroup

/-!
# Exact retained coefficients of the six physical leading sources
-/

open Function MeasureTheory Finset
open scoped BigOperators Classical

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local instance taggedDiagonalRetainedFin3DecEq : DecidableEq (Fin 3) := Classical.decEq _

/-- For each placement, the exact finite antidiagonal insertion sum
of the physical diagonal product is the same retained multiplication
used by the tagged scalar flow. The raw derivative factor is independent
of the insertion allocation. -/
theorem taggedThirdDiagonalRetained4_sum (X : Fin 3 → ℕ → T → T → Ω → ℂ) (M : ℕ)
    (tag : Fin 3 → Fin 2) (m : Fin 3 → ℂ) (δ r : ℝ) (z : Fin 5 → T) :
    let b (q : Fin 3) (flip : Bool) := taggedThirdBinarySplit4 q flip
    let F (q : Fin 3) (flip : Bool) := Complex.exp (-(m q)*(r^2:ℝ)) *
      compactRelativeMeasureSmoothing4 L (δ*r^2) (taggedFreeThirdRawDerivative4 (r^2) q flip) (fun _ => 1) z
    (∑ n : Fin 3 → Fin (M+1), (∑ q : Fin 3, ∑ flip : Bool, ∑ j : WilsonDegreeSplit (fun v => (n v:ℕ)) q,
      F q flip*taggedDaughterMassProduct4 (P := P) X (fun v => (n v:ℕ)) q j.1.1 j.1.2 (b q flip).1) •
      taggedSlotMonomial M tag (fun v => (n v:ℕ))) =
      ∑ q : Fin 3, ∑ flip : Bool, F q flip •
        (taggedRetainedLeftMass4 (P := P) X M tag q (b q flip).1 *
          taggedRetainedRightMass4 (P := P) X M tag q (hierarchyRemaining q \ (b q flip).1)) := by
  intro b F
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro flip _
  simp_rw [mul_smul,← Finset.smul_sum]
  congr 1
  have hB := taggedDaughterMassProduct4_sum_eq_retained_mul (P := P) X M tag q (b q flip).1
    (Finset.mem_powerset.mp (b q flip).2)
  exact hB

end PAM4D
