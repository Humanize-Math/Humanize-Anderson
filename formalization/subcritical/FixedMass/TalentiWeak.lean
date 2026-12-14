import FixedMass.TalentiWeakCutoff
import FixedMass.RareBaselineFreeForm

/-! The sharp inequality for weak H¹ functions follows from its smooth
compactly supported version. Convolution commutes with the weak gradient,
and each smoothed gradient has no more energy than the original. -/

open Filter MeasureTheory PAM4D
open scoped ContDiff Topology

namespace FixedMass

private theorem talenti_mollify_L2 {u : Coordinates 4 → ℝ} (hu : MemLp u 2 volume) (n : ℕ) :
    MemLp (rareMollify (rareMollifier n) u) 2 volume ∧
      (∫ x, (rareMollify (rareMollifier n) u x)^2) ≤ ∫ x, (u x)^2 := by
  let U := hu.toLp u
  have h : rareMollify (rareMollifier n) u = rareMollify (rareMollifier n) U := by
    funext x
    exact integral_congr_ae (hu.coeFn_toLp.mono fun y hy ↦
      congrArg (· * rareMollifier n (x-y)) hy.symm)
  rw [h]
  refine ⟨rareMollify_memLp_two n U, (rareMollify_integrable_sq_bound U n).2.trans_eq ?_⟩
  exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hy ↦ congrArg (· ^ 2) hy)

/-- Approximate weak gradients by convolution and pass to fourth moments
by Fatou. No regularity or integrability beyond the H¹ hypotheses is needed. -/
theorem sobolev_four_extend {S : ℝ} (hS : 0 < S)
    (h : ∀ u : Coordinates 4 → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      S * Real.sqrt (∫ x, (u x)^4) ≤ gradientEnergy4 (fun i x ↦ fderiv ℝ u x (Pi.single i 1))) :
    ∀ (u : Coordinates 4 → ℝ) (du : Fin 4 → Coordinates 4 → ℝ),
      MemLp u 2 volume → (∀ i, MemLp (du i) 2 volume) → hasWeakGradient4 u du →
      MemLp u 4 volume ∧ S * Real.sqrt (∫ x, (u x)^4) ≤ gradientEnergy4 du := by
  intro u du hu hdu hweak
  let v (n : ℕ) := rareMollify (rareMollifier n) u
  let D (n : ℕ) (i : Fin 4) := rareDirectionalDerivative (Pi.single i (1 : ℝ)) (v n)
  have huLoc := hu.locallyIntegrable (by norm_num)
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    continuousDiff_rareMollify (rareMollifier_contDiff n) (rareMollifier_hasCompactSupport n) huLoc
  have hD (n : ℕ) (i : Fin 4) :
      MemLp (D n i) 2 volume ∧ (∫ x, D n i x ^ 2) ≤ ∫ x, du i x ^ 2 := by
    have he : D n i = rareMollify (rareMollifier n) (du i) :=
      rareMollify_weakGradient hweak huLoc (rareMollifier_contDiff n)
        (rareMollifier_hasCompactSupport n) i
    rw [he]
    exact talenti_mollify_L2 (hdu i) n
  have hv4 (n : ℕ) := talenti_smooth_of_smooth_compact hS h (hv n)
    (talenti_mollify_L2 hu n).1 (fun i ↦ (hD n i).1)
  exact talenti_fourth_fatou hS u v hu.aestronglyMeasurable (fun n ↦ (hv4 n).1)
    (rareMollify_ae_tendsto u huLoc) (fun _ ↦ gradientEnergy4 du) (gradientEnergy4 du)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) tendsto_const_nhds
    (fun n ↦ (hv4 n).2.trans (Finset.sum_le_sum fun i _ ↦ (hD n i).2))

theorem talenti_of_smooth_compact (h : TalentiSmooth4) : TalentiSharpSobolev4 :=
  sobolev_four_extend (S := Real.sqrt sobolevSq) (by unfold sobolevSq; positivity) h

end FixedMass
