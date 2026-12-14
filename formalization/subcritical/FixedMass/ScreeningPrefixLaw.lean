import FixedMass.ScreeningLastJump

/-! Projecting the actual finite Poisson schedule to any prefix gives the
physical prefix law, with the original noise variable retained. -/

open Function MeasureTheory PAM4D
noncomputable section
namespace FixedMass

def screeningPrefixView {Ω : Type*} {n ℓ : ℕ} (h : ℓ ≤ n)
    (p : Ω × (Fin n → UnitTorusCandidate)) : Ω × (Fin ℓ → UnitTorusCandidate) :=
  (p.1,p.2 ∘ Fin.castLE h)

theorem measurePreserving_screeningPrefixView {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ) {n ℓ : ℕ} (h : ℓ ≤ n)
    (q : Fin n → ScreeningRadius) :
    MeasurePreserving (screeningPrefixView h) (physicalScreeningProductLaw P L q)
      (physicalScreeningProductLaw P L (q ∘ Fin.castLE h)) := by
  have hSame (j : ℕ) (u : Fin j → ScreeningRadius) :
      MeasurePreserving (screeningPrefixView (Ω := Ω) (Nat.le_refl j))
        (physicalScreeningProductLaw P L u) (physicalScreeningProductLaw P L (u ∘ Fin.castLE (Nat.le_refl j))) := by
    have hCast : Fin.castLE (Nat.le_refl j) = id := by funext i; exact Fin.ext rfl
    simp only [screeningPrefixView,hCast,comp_id,Prod.mk.eta]
    exact MeasurePreserving.id _
  induction n generalizing ℓ with
  | zero =>
    have he : ℓ = 0 := Nat.eq_zero_of_le_zero h
    subst ℓ
    exact hSame 0 q
  | succ n ih =>
    by_cases he : ℓ = n + 1
    · subst ℓ
      exact hSame (n + 1) q
    have h' : ℓ ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h he)
    let q' := q ∘ Fin.castSucc
    let μ := physicalScreeningProductLaw P L q'
    let ν := poissonCandidates unitTorusMarkedCentreLaw ((q (Fin.last n)).poissonRate L)
    letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
    have hF : MeasurePreserving Prod.fst (μ.prod ν) μ := by
      refine ⟨measurable_fst,?_⟩
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    have hComp := (ih h' q').comp (hF.comp (measurePreserving_screeningLastView P L q))
    have hCast : (Fin.castSucc : Fin n → Fin (n+1)) ∘ Fin.castLE h' = Fin.castLE h := by
      funext i
      exact Fin.ext rfl
    have hQ : q' ∘ Fin.castLE h' = q ∘ Fin.castLE h := by
      dsimp only [q']
      rw [comp_assoc,hCast]
    have hView : screeningPrefixView (Ω := Ω) h' ∘ Prod.fst ∘ screeningLastView = screeningPrefixView h := by
      funext p
      simp only [comp_apply,screeningLastView,screeningPrefixView]
      rw [comp_assoc,hCast]
    rwa [hQ,hView] at hComp

end FixedMass
