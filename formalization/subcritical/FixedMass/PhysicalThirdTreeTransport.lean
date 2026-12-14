import FixedMass.PhysicalThirdTreeFlow
import FixedMass.PhysicalGeneratorRelativeSmoothing
import PAM4D.TaggedThirdRawDuhamelBounded

/-! Extra exterior heat time on the actual third tree and on its
unsmoothed clock derivative. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem physicalSmoothedRawTree_transport {t d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (μ : Fin 3 → Bool → Measure (Fin 5 → UnitTorus)) [∀ q f, IsFiniteMeasure (μ q f)] :
    let F (u : ℝ) (q : Fin 3) (f : Bool) :=
      compactRelativeMeasureSmoothing4 1 u (μ q f) (fun _ ↦ 1)
    compactRelativeSmoothing4 1 d (fun z ↦ ∑ q : Fin 3, (F t q false z + F t q true z)) =
      fun z ↦ ∑ q : Fin 3, (F (d+t) q false z + F (d+t) q true z) := by
  intro F
  have hI (q : Fin 3) (f : Bool) : Integrable (F t q f) :=
    (compactRelativeMeasureSmoothing4_continuous_constant ht (μ q f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let R (q : Fin 3) (z : Fin 5 → UnitTorus) := F t q false z + F t q true z
  have hR (q : Fin 3) : Integrable (R q) := (hI q false).add (hI q true)
  change compactRelativeSmoothing4 1 d (fun z ↦ ∑ q, R q z) = _
  rw [compactRelativeSmoothing4_finset_sum_integrable hd _ _ (fun q _ ↦ hR q)]
  have hQ (q : Fin 3) : compactRelativeSmoothing4 1 d (R q) =
      fun z ↦ F (d+t) q false z + F (d+t) q true z := by
    have hr : R q = fun z ↦ ∑ f : Bool, F t q f z := by
      funext z
      simp only [R,Fintype.sum_bool,add_comm]
    rw [hr,compactRelativeSmoothing4_finset_sum_integrable hd _ _ (fun f _ ↦ hI q f)]
    have hF (f : Bool) : compactRelativeSmoothing4 1 d (F t q f) = F (d+t) q f :=
      funext (compactRelativeMeasureSmoothing4_transport hd ht (μ q f) (integrable_const (1 : ℂ)))
    simp_rw [hF]
    funext z
    simp only [Fintype.sum_bool,add_comm]
  simp_rw [hQ]

theorem physicalThirdTreeAtHeat_transport {t d τ : ℝ} (ht : 0 < t) (hd : 0 < d) :
    compactRelativeSmoothing4 1 d (physicalThirdTreeAtHeat t τ) = physicalThirdTreeAtHeat (d+t) τ := by
  let μ (q : Fin 3) (f : Bool) := taggedFreeThirdRaw4 (L := 1) τ q f
  letI (q : Fin 3) (f : Bool) : IsFiniteMeasure (μ q f) := taggedFreeThirdRaw4_isFiniteMeasure τ q f
  exact physicalSmoothedRawTree_transport ht hd μ

theorem physicalThirdTreeDerivativeAtHeat_transport {t d τ : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hτ : 0 < τ) :
    compactRelativeSmoothing4 1 d (physicalThirdTreeDerivativeAtHeat t τ) =
      physicalThirdTreeDerivativeAtHeat (d+t) τ := by
  let μ (q : Fin 3) (f : Bool) := taggedFreeThirdRawDerivative4 (L := 1) τ q f
  letI (q : Fin 3) (f : Bool) : IsFiniteMeasure (μ q f) := taggedFreeThirdRawDerivative4_isFiniteMeasure hτ q f
  exact physicalSmoothedRawTree_transport ht hd μ

end FixedMass
