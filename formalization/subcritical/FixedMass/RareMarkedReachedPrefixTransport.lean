import FixedMass.RareMarkedFullScheduleGram
import FixedMass.PhysicalNonlinearEarlyPointPullback

/-! Marked fluctuation exclusions on the reached prefix can be used
while selecting the sample in the full physical schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance rareMarkedReachedPrefixUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_full_schedule_marked_fluctuation_exclusions (d : RareRayleighScales)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m α I : ℝ} (hm : 0 < m) (hα : 0 < α)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius)
    (head : ℕ → ℕ) (hHead : ∀ n, head n ≤ N n)
    (cut : ℕ → ℕ → ℕ) (hCut : ∀ j n, cut j n ≤ head n)
    (U : ℕ → ScreeningPotentialSection Ω) (L : ℕ → ℝ)
    (probe : ℕ → EuclideanRealL2) :
    let M n := physicalScreeningProductLaw P (L n) (q n)
    let qHead n := q n ∘ Fin.castLE (hHead n)
    let MHead n := physicalScreeningProductLaw P (L n) (qHead n)
    let K j n := cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)
    let X j n i l p := (d.physicalMarkedProbePair hα j n
      (effectiveMarked (K j n)
        ((physicalScreeningOnSchedulePrefix m hm (U n) (q n) ((hCut j n).trans (hHead n))).operator p))
      (probe i) (probe l)).re
    let Y j n i l p := (d.physicalMarkedProbePair hα j n
      (effectiveMarked (K j n)
        ((physicalScreeningOnSchedulePrefix m hm (U n) (qHead n) (hCut j n)).operator p))
      (probe i) (probe l)).re
    ∀ (Bad : ℕ → ∀ n, Set (Ω × (Fin (head n) → UnitTorusCandidate))),
      (∀ k, ∃ b > I, ∀ᶠ n in atTop, MHead n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-b*L n))) →
      (∀ (θ : ℕ → ℕ) (p : ∀ n, Ω × (Fin (head (θ n)) → UnitTorusCandidate)), StrictMono θ →
        (∀ k, ∀ᶠ n : ℕ in atTop, p n ∉ Bad k (θ n)) →
        ∀ i l, Tendsto (fun v : ℕ × ℕ => centeredKernelStatistic (MHead (θ v.2))
          (Y v.1 (θ v.2) i l) (p v.2)) rareIteratedLimit (𝓝 0)) →
      ∃ FullBad : ℕ → ∀ n, Set (Ω × (Fin (N n) → UnitTorusCandidate)),
        (∀ k, ∃ b > I, ∀ᶠ n in atTop, M n (FullBad k n) ≤ ENNReal.ofReal (Real.exp (-b*L n))) ∧
        ∀ (θ : ℕ → ℕ) (p : ∀ n, Ω × (Fin (N (θ n)) → UnitTorusCandidate)), StrictMono θ →
          (∀ k, ∀ᶠ n : ℕ in atTop, p n ∉ FullBad k (θ n)) →
          ∀ i l, Tendsto (fun v : ℕ × ℕ => centeredKernelStatistic (M (θ v.2))
            (X v.1 (θ v.2) i l) (p v.2)) rareIteratedLimit (𝓝 0) := by
  intro M qHead MHead K X Y Bad hBad hLimit
  let g (n : ℕ) := screeningPrefixView (Ω := Ω) (hHead n)
  have hg (n : ℕ) : MeasurePreserving (g n) (M n) (MHead n) :=
    measurePreserving_screeningPrefixView P (L n) (hHead n) (q n)
  let FullBad k n := g n ⁻¹' toMeasurable (MHead n) (Bad k n)
  use FullBad
  constructor
  · intro k
    obtain ⟨b,hb,hbnd⟩ := hBad k
    refine ⟨b,hb,hbnd.mono fun n hn => ?_⟩
    dsimp only [FullBad]
    rwa [(hg n).measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,measure_toMeasurable]
  · intro θ p hθ hp i l
    let p' (n : ℕ) := g (θ n) (p n)
    have hKeep k : ∀ᶠ n in atTop, p' n ∉ Bad k (θ n) :=
      (hp k).mono fun n hn h => hn (subset_toMeasurable _ _ h)
    have hOp (j n : ℕ) (w : Ω × (Fin (N n) → UnitTorusCandidate)) :
        (physicalScreeningOnSchedulePrefix m hm (U n) (qHead n) (hCut j n)).operator (g n w) =
        (physicalScreeningOnSchedulePrefix m hm (U n) (q n) ((hCut j n).trans (hHead n))).operator w := by
      rw [physicalScreeningOnSchedulePrefix_operator,physicalScreeningOnSchedulePrefix_operator]
      exact physicalScreeningPrefixOperator_comp_prefix (hHead n) (hCut j n) hm (U n) (q n) w
    have hX (j n : ℕ) : X j n i l = Y j n i l ∘ g n := by
      funext w
      simp only [X,Y,Function.comp_apply,hOp j n w]
    have hY (j n : ℕ) : Measurable (Y j n i l) := by
      apply Complex.continuous_re.measurable.comp
      exact measurable_kernelPair (fun v =>
        ((physicalScreeningOnSchedulePrefix m hm (U n) (qHead n) (hCut j n)).measurable_effectiveAction
          m (d.τ j n) hm (d.hτ₀ j n) v).snd.fst) _ _
    refine (hLimit θ p' hθ hKeep i l).congr fun v => ?_
    rw [hX,centeredKernelStatistic_comp_measurePreserving (hg (θ v.2)) _ (hY _ _) (p v.2)]

end RareRayleighScales
end FixedMass
