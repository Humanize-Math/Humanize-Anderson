import FixedMass.RareChernoff
import FixedMass.RareProfileRepresentation
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Sequences

/-!
# Selection of a Hilbert profile from rare events

Rational finite tests are countable. Exponential exclusions at each
finite stage give an eventually bounded coordinate sequence, and all
the limiting inequalities hold for a single selected profile.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace FixedMass

private abbrev RationalCoordinateTest := Σ s : Finset ℕ, (s → ℚ)

private theorem sum_subtype_singleton (i : ℕ) (f : ℕ → ℝ) :
    (∑ j : ({i} : Finset ℕ), f j) = f i := by
  have h := Finset.sum_attach ({i} : Finset ℕ) f
  rw [Finset.attach_eq_univ, Finset.sum_singleton] at h
  exact h

private theorem rareCoordinateLimits_of_rational_mgf {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {P v : ℝ} (hP : 0 ≤ P) (hv : 0 ≤ v) (A : ℕ → Set Ω)
    (X : ℕ → Ω → ℕ → ℝ)
    (sq : RationalCoordinateTest → ℝ) (hsq : ∀ Q, 0 ≤ sq Q)
    (hA : ∀ a > P, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a * L n)) ≤ μ n (A n))
    (hInt : ∀ (s : Finset ℕ) (q : s → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ * L n) * ∑ i : s, (q i : ℝ) * X n ω i)) (μ n))
    (hMgf : ∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ i : s, (q i : ℝ) * X n ω i) (μ n) (θ * L n) ≤
        Real.exp ((θ ^ 2 * (v * sq ⟨s, q⟩) / 2 + η) * L n))
    (Bad : ℕ → ℕ → Set Ω)
    (hBad : ∀ test, ∃ b > P, ∀ᶠ n in atTop,
      μ n (Bad test n) ≤ ENNReal.ofReal (Real.exp (-b * L n))) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Ω) (a : ℕ → ℝ), StrictMono ρ ∧
      (∀ n, ω n ∈ A (ρ n)) ∧
      (∀ i, Tendsto (fun n ↦ X (ρ n) (ω n) i) atTop (𝓝 (a i))) ∧
      (∀ (s : Finset ℕ) (q : s → ℚ),
        |∑ i : s, (q i : ℝ) * a i| ≤ Real.sqrt (2 * P * v) * Real.sqrt (sq ⟨s, q⟩)) ∧
      ∀ test, ∀ᶠ n in atTop, ω n ∉ Bad test (ρ n) := by
  classical
  letI : Nonempty RationalCoordinateTest := ⟨⟨∅, fun _ ↦ 0⟩⟩
  obtain ⟨q, hq⟩ := exists_surjective_nat RationalCoordinateTest
  let d (stage : ℕ) : ℝ := 1 / ((stage : ℝ) + 1)
  have hdpos (stage : ℕ) : 0 < d stage := by
    dsimp only [d]
    positivity
  have hdle (stage : ℕ) : d stage ≤ 1 := by
    apply (div_le_one₀ (by positivity : 0 < (stage : ℝ) + 1)).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) stage]
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let mass := Real.sqrt (2 * P * v)
  have hmass : 0 ≤ mass := Real.sqrt_nonneg _
  let obs (Q : RationalCoordinateTest) (n : ℕ) (ω : Ω) :=
    ∑ i : Q.1, (Q.2 i : ℝ) * X n ω i
  let threshold (stage test : ℕ) := mass * Real.sqrt (sq (q test)) + d stage
  let B (stage test n : ℕ) := {ω : Ω | threshold stage test ≤ |obs (q test) n ω|}
  have hB (stage test : ℕ) : ∃ b > P, ∀ᶠ n in atTop,
      μ n (B stage test n) ≤ ENNReal.ofReal (Real.exp (-b * L n)) := by
    have hSq : 0 ≤ sq (q test) := hsq _
    have hRoot : Real.sqrt (2 * P * (v * sq (q test))) =
        mass * Real.sqrt (sq (q test)) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * P * v)]
    have hAbove : Real.sqrt (2 * P * (v * sq (q test))) < threshold stage test := by
      rw [hRoot]
      exact lt_add_of_pos_right _ (hdpos stage)
    exact eventually_twoSided_exponent_gt_cost μ L hL (obs (q test))
      hP (mul_nonneg hv hSq) hAbove (hInt (q test).1 (q test).2)
      (hMgf (q test).1 (q test).2)
  let exclusions (stage test n : ℕ) :=
    if test % 2 = 0 then B stage (test / 2) n else Bad (test / 2) n
  have hExclusions (stage test : ℕ) : ∃ b > P, ∀ᶠ n in atTop,
      μ n (exclusions stage test n) ≤ ENNReal.ofReal (Real.exp (-b * L n)) := by
    by_cases hEven : test % 2 = 0
    · simpa only [exclusions, hEven, if_true] using hB stage (test / 2)
    · simpa only [exclusions, hEven, if_false] using hBad (test / 2)
  have hEven (stage test n : ℕ) : exclusions stage (2 * test) n = B stage test n := by
    simp only [exclusions, show (2 * test) % 2 = 0 by omega,
      show 2 * test / 2 = test by omega, if_true]
  obtain ⟨cut, ω, hcut, hSel⟩ :=
    select_outside_exponential_exclusions μ L hL P A exclusions hA hExclusions
  have hProbe (Q : RationalCoordinateTest) : ∀ᶠ stage in atTop,
      |obs Q (cut stage) (ω stage)| ≤ mass * Real.sqrt (sq Q) + d stage := by
    obtain ⟨test, htest⟩ := hq Q
    filter_upwards [eventually_ge_atTop (2 * test)] with stage hs
    have hNot : ω stage ∉ B stage test (cut stage) := by
      simpa only [hEven] using (hSel stage).2 (2 * test) hs
    have h : |obs (q test) (cut stage) (ω stage)| < threshold stage test :=
      lt_of_not_ge hNot
    simpa only [threshold, htest] using h.le
  let single (i : ℕ) : RationalCoordinateTest := ⟨{i}, fun _ ↦ 1⟩
  let R (i : ℕ) := mass * Real.sqrt (sq (single i)) + 1
  have hR (i : ℕ) : 0 ≤ R i :=
    add_nonneg (mul_nonneg hmass (Real.sqrt_nonneg _)) zero_le_one
  have hCoord (i : ℕ) : ∀ᶠ stage in atTop, |X (cut stage) (ω stage) i| ≤ R i := by
    have hObs (n : ℕ) (z : Ω) : obs (single i) n z = X n z i := by
      change (∑ j : ({i} : Finset ℕ), ((1 : ℚ) : ℝ) * X n z j) = _
      simp only [Rat.cast_one, one_mul, sum_subtype_singleton]
    filter_upwards [hProbe (single i)] with stage hs
    rw [hObs] at hs
    exact hs.trans (add_le_add_left (hdle stage) _)
  let clamp (i : ℕ) (x : ℝ) := max (-R i) (min (R i) x)
  let restricted (stage i : ℕ) := clamp i (X (cut stage) (ω stage) i)
  let K : Set (ℕ → ℝ) := pi univ (fun i ↦ Icc (-R i) (R i))
  have hK : IsCompact K := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hRestricted (stage : ℕ) : restricted stage ∈ K := by
    intro i _
    exact ⟨le_max_left _ _, max_le (by linarith only [hR i]) (min_le_left _ _)⟩
  obtain ⟨a, _, k, hk, hLimit⟩ := hK.tendsto_subseq hRestricted
  have hRawLimit (i : ℕ) :
      Tendsto (fun stage ↦ X (cut (k stage)) (ω (k stage)) i) atTop (𝓝 (a i)) := by
    have hclamp : Tendsto (fun stage ↦ restricted (k stage) i) atTop (𝓝 (a i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hLimit
    have hre : ∀ᶠ stage in atTop, restricted stage i = X (cut stage) (ω stage) i := by
      filter_upwards [hCoord i] with stage hs
      have hx := abs_le.mp hs
      change clamp i _ = _
      exact (congrArg (max (-R i)) (min_eq_right hx.2)).trans (max_eq_right hx.1)
    exact hclamp.congr' (hk.tendsto_atTop.eventually hre)
  have hFinal (s : Finset ℕ) (p : s → ℚ) :
      |∑ i : s, (p i : ℝ) * a i| ≤ mass * Real.sqrt (sq ⟨s, p⟩) := by
    let Q : RationalCoordinateTest := ⟨s, p⟩
    have hLeft : Tendsto (fun stage ↦ |obs Q (cut (k stage)) (ω (k stage))|) atTop
        (𝓝 |∑ i : s, (p i : ℝ) * a i|) := by
      exact (tendsto_finset_sum (Finset.univ : Finset s) (fun i _ ↦
        (show Tendsto (fun _ : ℕ ↦ (p i : ℝ)) atTop (𝓝 (p i : ℝ)) from
          tendsto_const_nhds).mul (hRawLimit (i : ℕ)))).abs
    have hRight : Tendsto (fun stage ↦ mass * Real.sqrt (sq Q) + d (k stage)) atTop
        (𝓝 (mass * Real.sqrt (sq Q))) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hd.comp hk.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hLeft hRight (hk.tendsto_atTop.eventually (hProbe Q))
  refine ⟨cut ∘ k, ω ∘ k, a, hcut.comp hk, fun stage ↦ (hSel (k stage)).1, hRawLimit, hFinal, ?_⟩
  intro test
  have hOdd (stage n : ℕ) : exclusions stage (2 * test + 1) n = Bad test n := by
    simp only [exclusions, show (2 * test + 1) % 2 ≠ 0 by omega,
      show (2 * test + 1) / 2 = test by omega, if_false]
  filter_upwards [hk.tendsto_atTop.eventually (eventually_ge_atTop (2 * test + 1))]
    with stage hs
  exact hOdd _ _ ▸ (hSel (k stage)).2 (2 * test + 1) hs

/-- Quadratic log-mgf bounds and a countable family of auxiliary
exclusions select the same subsequence of realizations in the rare events.
The limiting Hilbert profile has the prescribed quadratic cost bound. -/
theorem rareHilbertProfile_of_rational_mgf_and_exclusions {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {P v : ℝ} (hP : 0 ≤ P) (hv : 0 ≤ v) (A : ℕ → Set Ω)
    (X : ℕ → Ω → ℕ → ℝ) (e : HilbertBasis ℕ ℝ H)
    (hA : ∀ a > P, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a * L n)) ≤ μ n (A n))
    (hInt : ∀ (s : Finset ℕ) (q : s → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ * L n) * ∑ i : s, (q i : ℝ) * X n ω i)) (μ n))
    (hMgf : ∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ i : s, (q i : ℝ) * X n ω i) (μ n) (θ * L n) ≤
        Real.exp ((θ ^ 2 * (v * ∑ i : s, (q i : ℝ) ^ 2) / 2 + η) * L n))
    (Bad : ℕ → ℕ → Set Ω)
    (hBad : ∀ test, ∃ b > P, ∀ᶠ n in atTop,
      μ n (Bad test n) ≤ ENNReal.ofReal (Real.exp (-b * L n))) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Ω) (h : H), StrictMono ρ ∧
      (∀ n, ω n ∈ A (ρ n)) ∧ ‖h‖ ≤ Real.sqrt (2 * P * v) ∧
      (∀ i, Tendsto (fun n ↦ X (ρ n) (ω n) i) atTop (𝓝 ⟪e i, h⟫_ℝ)) ∧
      ∀ test, ∀ᶠ n in atTop, ω n ∉ Bad test (ρ n) := by
  obtain ⟨ρ, ω, a, hρ, hω, hCoord, hCosts, hAvoid⟩ :=
    rareCoordinateLimits_of_rational_mgf μ L hL hP hv A X
      (fun Q ↦ ∑ i : Q.1, (Q.2 i : ℝ) ^ 2)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hA hInt hMgf Bad hBad
  obtain ⟨h, hh, hInner⟩ :=
    represented_profile_from_rational_coordinates e a (Real.sqrt_nonneg _) hCosts
  exact ⟨ρ, ω, h, hρ, hω, hh, fun i ↦ by rw [hInner i]; exact hCoord i, hAvoid⟩

/-- Quadratic log-mgf bounds for the rational coordinate probes select a
single subsequence in the rare events. Its limiting Hilbert profile has
the cost bound dictated by the rare-event exponent and variance. -/
theorem rareHilbertProfile_of_rational_mgf {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {P v : ℝ} (hP : 0 ≤ P) (hv : 0 ≤ v) (A : ℕ → Set Ω)
    (X : ℕ → Ω → ℕ → ℝ) (e : HilbertBasis ℕ ℝ H)
    (hA : ∀ a > P, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a * L n)) ≤ μ n (A n))
    (hInt : ∀ (s : Finset ℕ) (q : s → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ * L n) * ∑ i : s, (q i : ℝ) * X n ω i)) (μ n))
    (hMgf : ∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ i : s, (q i : ℝ) * X n ω i) (μ n) (θ * L n) ≤
        Real.exp ((θ ^ 2 * (v * ∑ i : s, (q i : ℝ) ^ 2) / 2 + η) * L n)) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Ω) (h : H), StrictMono ρ ∧
      (∀ n, ω n ∈ A (ρ n)) ∧ ‖h‖ ≤ Real.sqrt (2 * P * v) ∧
      ∀ i, Tendsto (fun n ↦ X (ρ n) (ω n) i) atTop (𝓝 ⟪e i, h⟫_ℝ) := by
  obtain ⟨ρ, ω, h, hρ, hω, hh, hCoord, _⟩ :=
    rareHilbertProfile_of_rational_mgf_and_exclusions μ L hL hP hv A X e hA hInt hMgf
      (fun _ _ ↦ ∅) (fun _ ↦ ⟨P + 1, by linarith,
        Eventually.of_forall fun _ ↦ by simp⟩)
  exact ⟨ρ, ω, h, hρ, hω, hh, hCoord⟩

private theorem represented_profile_from_rational_family {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : ℕ → H) (a : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (s : Finset ℕ) (q : s → ℚ),
      |∑ i : s, (q i : ℝ) * a i| ≤ M * ‖∑ i : s, (q i : ℝ) • f i‖) :
    ∃ h : H, ‖h‖ ≤ M ∧ ∀ i, ⟪f i, h⟫_ℝ = a i := by
  have realBound (s : Finset ℕ) (q : s → ℝ) :
      |∑ i : s, q i * a i| ≤ M * ‖∑ i : s, q i • f i‖ := by
    let left (u : s → ℝ) := |∑ i : s, u i * a i|
    let right (u : s → ℝ) := M * ‖∑ i : s, u i • f i‖
    have hLeft : Continuous left := (continuous_finset_sum _ (fun i _ ↦
      (continuous_apply i).mul continuous_const)).abs
    have hRight : Continuous right := continuous_const.mul (continuous_finset_sum _ (fun i _ ↦
      (continuous_apply i).smul continuous_const)).norm
    have hDense : DenseRange (fun p : s → ℚ ↦ fun i : s ↦ (p i : ℝ)) :=
      DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
    exact hDense.induction_on q (isClosed_le hLeft hRight) (h s)
  let eval := Finsupp.linearCombination ℝ f
  let value := Finsupp.linearCombination ℝ a
  have hBound (u : ℕ →₀ ℝ) : ‖value u‖ ≤ M * ‖eval u‖ := by
    have hLeft := Finset.sum_attach u.support (fun i ↦ u i * a i)
    have hRight := Finset.sum_attach u.support (fun i ↦ u i • f i)
    rw [Finset.attach_eq_univ] at hLeft hRight
    change ‖Finsupp.linearCombination ℝ a u‖ ≤ M * ‖Finsupp.linearCombination ℝ f u‖
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Real.norm_eq_abs, smul_eq_mul]
    rw [← hLeft, ← hRight]
    exact realBound u.support (fun i ↦ u i)
  let K := (LinearMap.range eval).topologicalClosure
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure (LinearMap.range eval)).completeSpace_coe
  let evalK := eval.codRestrict K fun u ↦
    (Submodule.le_topologicalClosure (LinearMap.range eval)) (show eval u ∈ LinearMap.range eval from ⟨u, rfl⟩)
  have hKer : LinearMap.ker evalK ≤ LinearMap.ker value := by
    intro u hu
    have hZero : evalK u = 0 := LinearMap.mem_ker.mp hu
    have hBoundK : ‖value u‖ ≤ M * ‖evalK u‖ := hBound u
    rw [hZero, norm_zero, mul_zero] at hBoundK
    exact LinearMap.mem_ker.mpr (norm_eq_zero.mp (le_antisymm hBoundK (norm_nonneg _)))
  let F : LinearMap.range evalK →ₗ[ℝ] ℝ :=
    ((LinearMap.ker evalK).liftQ value hKer).comp evalK.quotKerEquivRange.symm.toLinearMap
  have hImage (u : ℕ →₀ ℝ) :
      F ⟨evalK u, ⟨u, rfl⟩⟩ = value u := by
    change (LinearMap.ker evalK).liftQ value hKer
      (evalK.quotKerEquivRange.symm ⟨evalK u, ⟨u, rfl⟩⟩) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hOp (z : LinearMap.range evalK) : ‖F z‖ ≤ M * ‖z‖ := by
    rcases z with ⟨_, u, rfl⟩
    rw [hImage]
    exact hBound u
  let G := F.mkContinuous M hOp
  obtain ⟨G', hG', hNorm⟩ := Real.exists_extension_norm_eq (LinearMap.range evalK) G
  let hK := (InnerProductSpace.toDual ℝ K).symm G'
  have hh : ‖hK‖ ≤ M := by
    rw [show ‖hK‖ = ‖G'‖ from (InnerProductSpace.toDual ℝ K).symm.norm_map G', hNorm]
    exact F.mkContinuous_norm_le hM hOp
  refine ⟨hK, hh, fun i ↦ ?_⟩
  let u := Finsupp.single i (1 : ℝ)
  have hfImage : (evalK u : H) = f i := by
    change Finsupp.linearCombination ℝ f (Finsupp.single i 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have haImage : value u = a i := by
    change Finsupp.linearCombination ℝ a (Finsupp.single i 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hEval : G' (evalK u) = a i :=
    (hG' ⟨evalK u, ⟨u, rfl⟩⟩).trans ((hImage u).trans haImage)
  rw [← hfImage]
  change ⟪evalK u, hK⟫_ℝ = a i
  rw [real_inner_comm]
  exact (show ⟪hK, evalK u⟫_ℝ = G' (evalK u) from
    InnerProductSpace.toDual_symm_apply).trans hEval

/-- Rare selection for an arbitrary countable family of Hilbert-space
tests, with the exact quadratic form of their finite linear
combinations. The auxiliary exclusions hold on the same realizations. -/
theorem rareHilbertProfile_of_rational_family_mgf_and_exclusions
    {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {P v : ℝ} (hP : 0 ≤ P) (hv : 0 ≤ v) (A : ℕ → Set Ω)
    (X : ℕ → Ω → ℕ → ℝ) (f : ℕ → H)
    (hA : ∀ a > P, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-a * L n)) ≤ μ n (A n))
    (hInt : ∀ (s : Finset ℕ) (q : s → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ * L n) * ∑ i : s, (q i : ℝ) * X n ω i)) (μ n))
    (hMgf : ∀ (s : Finset ℕ) (q : s → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ i : s, (q i : ℝ) * X n ω i) (μ n) (θ * L n) ≤
        Real.exp ((θ ^ 2 * (v * ‖∑ i : s, (q i : ℝ) • f i‖ ^ 2) / 2 + η) * L n))
    (Bad : ℕ → ℕ → Set Ω)
    (hBad : ∀ test, ∃ b > P, ∀ᶠ n in atTop,
      μ n (Bad test n) ≤ ENNReal.ofReal (Real.exp (-b * L n))) :
    ∃ (ρ : ℕ → ℕ) (ω : ℕ → Ω) (h : H), StrictMono ρ ∧
      (∀ n, ω n ∈ A (ρ n)) ∧ ‖h‖ ≤ Real.sqrt (2 * P * v) ∧
      (∀ i, Tendsto (fun n ↦ X (ρ n) (ω n) i) atTop (𝓝 ⟪f i, h⟫_ℝ)) ∧
      ∀ test, ∀ᶠ n in atTop, ω n ∉ Bad test (ρ n) := by
  obtain ⟨ρ, ω, a, hρ, hω, hCoord, hCosts, hAvoid⟩ :=
    rareCoordinateLimits_of_rational_mgf μ L hL hP hv A X
      (fun Q ↦ ‖∑ i : Q.1, (Q.2 i : ℝ) • f i‖ ^ 2)
      (fun _ ↦ sq_nonneg _) hA hInt hMgf Bad hBad
  obtain ⟨h, hh, hInner⟩ := represented_profile_from_rational_family f a (Real.sqrt_nonneg _)
    (fun s q ↦ by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hCosts s q)
  exact ⟨ρ, ω, h, hρ, hω, hh, fun i ↦ by rw [hInner i]; exact hCoord i, hAvoid⟩

end FixedMass
