import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Symmetric signs on a countable product of two-element groups.
Normalized Haar measure is invariant under flipping any chosen bit.
Averaging a sum with that flip cancels all odd powers of the bit.
-/

noncomputable section
namespace Critical.Sign
open MeasureTheory TopologicalSpace
set_option maxHeartbeats 600000

abbrev Space (I : Type) := I → ZMod 2

local instance : TopologicalSpace (ZMod 2) := ⊥
local instance : DiscreteTopology (ZMod 2) := ⟨rfl⟩

def law (I : Type) [Countable I] : ProbabilityMeasure (Space I) :=
  ⟨Measure.addHaarMeasure ⊤, ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩⟩

variable {I : Type}

private def bit (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

def sign (i : I) (w : Space I) : ℝ := bit (w i)

private theorem sign_continuous (i : I) : Continuous (sign i) :=
  (show Continuous bit from continuous_of_discreteTopology).comp (continuous_apply i)

theorem measurable (i : I) : Measurable (sign i) :=
  (show Measurable bit from measurable_of_countable bit).comp (measurable_pi_apply i)

theorem abs_sign (i : I) (w : Space I) : |sign i w| = 1 := by
  unfold sign bit
  split <;> simp

private def flip (i : I) : Space I := by
  classical
  exact fun j => if j = i then 1 else 0

private theorem flip_sign (i : I) (w : Space I) :
    sign i (flip i + w) = -sign i w := by
  classical
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  simp only [sign, Pi.add_apply, flip, if_pos rfl]
  rcases two (w i) with h | h <;> rw [h] <;>
    simp [bit, show (1 + 1 : ZMod 2) = 0 by decide]

private def series (a : I → ℝ) (s : Finset I) (w : Space I) :=
  ∑ i ∈ s, a i * sign i w

private theorem cont (a : I → ℝ) (s : Finset I) : Continuous (series a s) :=
  continuous_finset_sum _ (fun i _ => continuous_const.mul (sign_continuous i))

private theorem flip_series [DecidableEq I] {i : I} {s : Finset I} (h : i ∉ s)
    (a : I → ℝ) (w : Space I) :
    series a (insert i s) (flip i + w) = -(a i * sign i w) + series a s w := by
  unfold series
  rw [Finset.sum_insert h,flip_sign,mul_neg]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun he => h (he ▸ hj)
  simp [sign,flip,hji]

variable [Countable I]

private theorem integrable {f : Space I → ℝ} (hf : Continuous f) :
    Integrable f (law I : Measure (Space I)) :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

private theorem average (i : I) {f g : Space I → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ w, f w + f (flip i + w) = g w + g w) :
    (∫ w, f w ∂(law I : Measure (Space I))) = ∫ w, g w ∂(law I : Measure (Space I)) := by
  have hu : Measure.IsAddLeftInvariant (law I : Measure (Space I)) := by
    change Measure.IsAddLeftInvariant (Measure.addHaarMeasure (⊤ : PositiveCompacts (Space I)))
    infer_instance
  have hh : (∫ w, f w + f (flip i + w) ∂(law I : Measure (Space I))) =
      ∫ w, g w + g w ∂(law I : Measure (Space I)) := by
    simp_rw [he]
  have hflip : Integrable (fun w : Space I => f (flip i + w)) (law I : Measure (Space I)) :=
    integrable (hf.comp (continuous_const.add continuous_id))
  rw [integral_add (integrable hf) hflip,
    integral_add_left_eq_self, integral_add (integrable hg) (integrable hg)] at hh
  linarith only [hh]

theorem second (a : I → ℝ) (s : Finset I) :
    (∫ w, (∑ i ∈ s, a i * sign i w)^2 ∂(law I : Measure (Space I))) =
      ∑ i ∈ s, (a i)^2 := by
  classical
  change (∫ w, (series a s w)^2 ∂(law I : Measure (Space I))) = _
  induction s using Finset.induction_on with
  | empty => simp [series]
  | @insert i s hi ih =>
    have he (w : Space I) : (series a (insert i s) w)^2 +
        (series a (insert i s) (flip i + w))^2 =
        ((a i)^2 + (series a s w)^2) + ((a i)^2 + (series a s w)^2) := by
      rw [flip_series hi, show series a (insert i s) w = a i * sign i w + series a s w
        from Finset.sum_insert hi]
      rcases eq_or_eq_neg_of_abs_eq (abs_sign i w) with h | h <;> rw [h] <;> ring
    rw [average i ((cont a _).pow 2) (continuous_const.add ((cont a s).pow 2)) he,
      integral_add (integrable_const _) (integrable ((cont a s).pow 2)), integral_const,
      measureReal_univ_eq_one, one_smul, ih, Finset.sum_insert hi]

theorem fourth (a : I → ℝ) (s : Finset I) :
    (∫ w, (∑ i ∈ s, a i * sign i w)^4 ∂(law I : Measure (Space I))) ≤
      3 * (∑ i ∈ s, (a i)^2)^2 := by
  classical
  change (∫ w, (series a s w)^4 ∂(law I : Measure (Space I))) ≤ _
  induction s using Finset.induction_on with
  | empty => simp [series]
  | @insert i s hi ih =>
    let g (w : Space I) :=
      (a i)^4 + 6*(a i)^2 * (series a s w)^2 + (series a s w)^4
    have hg : Continuous g :=
      (continuous_const.add (continuous_const.mul ((cont a s).pow 2))).add ((cont a s).pow 4)
    have he (w : Space I) : (series a (insert i s) w)^4 +
        (series a (insert i s) (flip i + w))^4 = g w + g w := by
      unfold g
      rw [flip_series hi, show series a (insert i s) w = a i * sign i w + series a s w
        from Finset.sum_insert hi]
      rcases eq_or_eq_neg_of_abs_eq (abs_sign i w) with h | h <;> rw [h] <;> ring
    rw [average i ((cont a _).pow 4) hg he,Finset.sum_insert hi]
    unfold g
    have ht : (∫ w, (series a s w)^2 ∂(law I : Measure (Space I))) =
        ∑ j ∈ s, (a j)^2 := second a s
    have hmul := (integrable ((cont a s).pow 2)).const_mul (6*(a i)^2)
    have hsum : Integrable (fun w : Space I => (a i)^4 + 6*(a i)^2 * (series a s w)^2)
        (law I : Measure (Space I)) := (integrable_const ((a i)^4)).add hmul
    rw [integral_add hsum (integrable ((cont a s).pow 4)),
      integral_add (integrable_const _) hmul, integral_const,measureReal_univ_eq_one,one_smul,
      integral_const_mul,ht]
    linarith only [ih,show 0 ≤ (a i)^4 by positivity]

end Critical.Sign
