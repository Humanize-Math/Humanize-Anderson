import FixedMass.RareHilbertSelection

/-! Rare profile extraction on the varying physical sample spaces:
the number of candidate configurations depends on the cutoff. -/

open Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

private theorem measurableEmbedding_rareSampleMk {Ω : ℕ → Type*}
    [M : ∀ n, MeasurableSpace (Ω n)] (n : ℕ) :
    MeasurableEmbedding (Sigma.mk n : Ω n → (Σ j, Ω j)) := by
  have hI : Injective (Sigma.mk n : Ω n → (Σ j, Ω j)) := fun x y h ↦ eq_of_heq (Sigma.mk.inj h).2
  refine ⟨hI,?_,?_⟩
  · intro s hs
    change MeasurableSet[(⨅ i, (M i).map (Sigma.mk i))] s at hs
    exact measurableSet_iInf.mp hs n
  · intro s hs
    change MeasurableSet[(⨅ i, (M i).map (Sigma.mk i))] (Sigma.mk n '' s)
    apply measurableSet_iInf.mpr
    intro i
    change MeasurableSet (Sigma.mk i ⁻¹' (Sigma.mk n '' s))
    by_cases h : i = n
    · subst i
      rw [hI.preimage_image]
      exact hs
    · have hEmpty : Sigma.mk i ⁻¹' (Sigma.mk n '' s) = ∅ := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, _, hy⟩ := hx
          exact (h (congrArg Sigma.fst hy).symm).elim
        · intro hx
          exact hx.elim
      rw [hEmpty]
      exact MeasurableSet.empty

set_option maxHeartbeats 1300000 in
theorem rareHilbertProfile_of_rational_family_mgf_varying_laws_and_exclusions
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {P v : ℝ} (hP : 0 ≤ P) (hv : 0 ≤ v) (A : ∀ n, Set (Ω n))
    (X : ∀ n, Ω n → ℕ → ℝ) (f : ℕ → H)
    (hA : ∀ a > P, ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*L n)) ≤ μ n (A n))
    (hInt : ∀ (s : Finset ℕ) (q : s → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ*L n)*∑ i : s, (q i : ℝ)*X n ω i)) (μ n))
    (hMgf : ∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ i : s, (q i : ℝ)*X n ω i) (μ n) (θ*L n) ≤
        Real.exp ((θ^2*(v*‖∑ i : s, (q i : ℝ) • f i‖^2)/2+η)*L n))
    (Bad : ℕ → ∀ n, Set (Ω n))
    (hBad : ∀ test, ∃ b > P, ∀ᶠ n in atTop, μ n (Bad test n) ≤ ENNReal.ofReal (Real.exp (-b*L n))) :
    ∃ (ρ : ℕ → ℕ) (ω : ∀ n, Ω (ρ n)) (h : H), StrictMono ρ ∧
      (∀ n, ω n ∈ A (ρ n)) ∧ ‖h‖ ≤ Real.sqrt (2*P*v) ∧
      (∀ i, Tendsto (fun n ↦ X (ρ n) (ω n) i) atTop (𝓝 ⟪f i,h⟫_ℝ)) ∧
      ∀ test, ∀ᶠ n in atTop, ω n ∉ Bad test (ρ n) := by
  let Ω' := Σ n, Ω n
  let κ (n : ℕ) : Ω n → Ω' := Sigma.mk n
  have hκ (n : ℕ) : MeasurableEmbedding (κ n) := measurableEmbedding_rareSampleMk n
  let ν (n : ℕ) : Measure Ω' := (μ n).map (κ n)
  letI (n : ℕ) : IsProbabilityMeasure (ν n) := isProbabilityMeasure_map (hκ n).measurable.aemeasurable
  let X' (n : ℕ) (p : Ω') (i : ℕ) : ℝ := if h : p.1 = n then X n (h ▸ p.2) i else 0
  have hX (n : ℕ) (ω : Ω n) (i : ℕ) : X' n (κ n ω) i = X n ω i := by
    simp [X',κ]
  let A' (n : ℕ) : Set Ω' := κ n '' A n
  let Bad' (test n : ℕ) : Set Ω' := κ n '' Bad test n
  have hPush (n : ℕ) (E : Set (Ω n)) : ν n (κ n '' E) = μ n E := by
    dsimp only [ν]
    rw [(hκ n).map_apply,(hκ n).injective.preimage_image]
  have hA' (a : ℝ) (ha : P < a) : ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-a*L n)) ≤ ν n (A' n) := by
    simpa only [A',hPush] using hA a ha
  have hBad' (test : ℕ) : ∃ b > P, ∀ᶠ n in atTop, ν n (Bad' test n) ≤ ENNReal.ofReal (Real.exp (-b*L n)) := by
    simpa only [Bad',hPush] using hBad test
  have hInt' (s : Finset ℕ) (q : s → ℚ) (n : ℕ) (θ : ℝ) :
      Integrable (fun p ↦ Real.exp ((θ*L n)*∑ i : s, (q i : ℝ)*X' n p i)) (ν n) := by
    exact (hκ n).integrable_map_iff.2 (by simpa only [comp_def,hX] using hInt s q n θ)
  have hMgf' (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      mgf (fun p ↦ ∑ i : s, (q i : ℝ)*X' n p i) (ν n) (θ*L n) ≤
        Real.exp ((θ^2*(v*‖∑ i : s, (q i : ℝ) • f i‖^2)/2+η)*L n) := by
    filter_upwards [hMgf s q θ η hη] with n hn
    simp only [mgf,ν,(hκ n).integral_map,hX] at hn ⊢
    exact hn
  obtain ⟨ρ,p,h,hρ,hp,hh,hXlim,hBadLim⟩ :=
    rareHilbertProfile_of_rational_family_mgf_and_exclusions ν L hL hP hv A' X' f hA' hInt' hMgf' Bad' hBad'
  choose ω hω hTag using hp
  refine ⟨ρ,ω,h,hρ,hω,hh,?_,?_⟩
  · intro i
    simpa only [← hTag,hX] using hXlim i
  · intro test
    filter_upwards [hBadLim test] with n hn
    intro hω'
    exact hn ⟨ω n,hω',hTag n⟩

end FixedMass
