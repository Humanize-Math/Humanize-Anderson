import PaperAlignment.AnchorNorm
import PaperAlignment.PowerOrderCumulant

/-! The sum is inside the absolute value. The same definition is the
derivative along regular paths and is invariant under admissible changes. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchInsertFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)

theorem variation_deriv (X Y : ℝ → Kernel Ω) {t ε : ℝ} (hε : 0 < ε) {B : Ω → ℝ}
    (hPow : ∀ j : ℕ, Integrable (fun ω => B ω ^ j) P)
    (hX : ∀ p r, Measurable (X r p)) (hY : ∀ p, Measurable (Y t p))
    (hBound : ∀ ω r, r ∈ Metric.ball t ε → ∀ p, ‖X r p ω‖ ≤ B ω ∧ ‖Y r p ω‖ ≤ B ω)
    (hd : ∀ ω r, r ∈ Metric.ball t ε → ∀ p, HasDerivAt (fun s => X s p ω) (Y r p ω) r)
    (z : Relative (n+1)) :
    HasDerivAt (fun s => value P (X s) z) (variation P (X t) (Y t) z) t := by
  have h := uvOrderedCumulant_hasDerivAt_dominated
    (fun i r => X r (pairs z i)) (fun i r => Y r (pairs z i)) hε hPow
    (fun i => hX _) (fun i => hY _) (fun ω r hr i => hBound ω r hr _)
    (fun ω r hr i => hd ω r hr _)
  convert h using 1
  unfold variation
  refine Finset.sum_congr rfl fun i _ => congrArg (uvOrderedCumulant P) ?_
  have e : (fun a b : Fin (n+1) => Classical.propDecidable (a = b)) =
      instDecidableEqFin (n+1) := Subsingleton.elim _ _
  rw [e]
  rfl

def slots (V T : Kernel Ω) (z : Relative (n+1)) (i : Fin (n+1)) : Cubic.Slot Ω :=
  ⟨V (pairs z i), T (pairs z i)⟩

theorem variation_eq (V T : Kernel Ω) (z : Relative (n+1)) :
    variation P V T z = Cubic.markedCumulant P (slots V T z) := by
  rw [Cubic.markedCumulant_eq_update]
  unfold variation
  refine Finset.sum_congr rfl fun i _ => congrArg (uvOrderedCumulant P) ?_
  have e : (fun a b : Fin (n+1) => Classical.propDecidable (a = b)) =
      instDecidableEqFin (n+1) := Subsingleton.elim _ _
  rw [e]
  rfl

theorem variation_smul (V T : Kernel Ω) (z : Relative (n+1)) (c : ℂ) :
    variation P (c • V) (c • T) z = c^(n+1) * variation P V T z := by
  unfold variation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : update ((c • V) ∘ pairs z) i ((c • T) (pairs z i)) =
      fun j ω => c * update (V ∘ pairs z) i (T (pairs z i)) j ω := by
    funext j ω
    by_cases hj : j = i
    · subst j; rw [update_self,update_self]; rfl
    rw [update_of_ne hj,update_of_ne hj]; rfl
  rw [h,uvOrderedCumulant_mul_slots (fun _ => c)]
  simp

theorem U_preserved (V T T' : Kernel Ω) (r : ℝ) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z : Relative 3,
      Cubic.markedCumulant P (slots (c • V) (c • T) z) =
      Cubic.markedCumulant P (slots (c • V) (c • T') z)) :
    U P V T r = U P V T' r := by
  have e : variation (n:=2) P V T = variation (n:=2) P V T' := by
    funext z
    specialize h z
    rw [← variation_eq,← variation_eq,variation_smul,variation_smul] at h
    exact mul_left_cancel₀ (pow_ne_zero _ hc) h
  rw [U,U,e]

end Critical.Tangent.Anchored
end
