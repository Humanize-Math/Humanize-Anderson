import PAM4D.LowCumulantComparison
import Mathlib.Topology.Order.Compact

/-!
# Continuation of the low cumulants in the numerical coupling

The low-channel continuation uses the supremum along the entire clock.
The bound on the local mean therefore needs only its backward estimate.
-/

open Function Set
open scoped Interval

noncomputable section
namespace PAM4D

private theorem continuousOn_trajectorySup {x : ℝ → ℝ → ℝ} {S T : Set ℝ}
    (hT : IsCompact T) (hx : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1 p.2) (S ×ˢ T)) :
    ContinuousOn (fun v ↦ sSup (x v '' T)) S := by
  haveI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let e (p : S × T) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
  have he : Continuous e := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hc : Continuous (fun p : S × T ↦ x p.1 p.2) :=
    hx.comp_continuous he (fun p ↦ ⟨p.1.property, p.2.property⟩)
  rw [continuousOn_iff_continuous_restrict]
  have h : Continuous (fun v : S ↦ sSup ((fun t : T ↦ x v t) '' (univ : Set T))) :=
    (isCompact_univ (X := T)).continuous_sSup hc
  refine h.congr ?_
  intro v
  congr 1
  ext y
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨t, t.property, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, mem_univ _, rfl⟩

private theorem trajectorySup_le_iff {x : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hx : ContinuousOn x (Icc 0 T)) (b : ℝ) :
    sSup (x '' Icc 0 T) ≤ b ↔ ∀ t ∈ Icc 0 T, x t ≤ b := by
  obtain ⟨t, ht, he, hmax⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge (nonempty_Icc.mpr hT) hx
  rw [he]
  exact ⟨fun h t' ht' ↦ (hmax t' ht').trans h, fun h ↦ h t ht⟩

/-- Close the low trajectory once its transport inequalities are known
throughout each hypothesized coupling bootstrap interval. -/
theorem lowCumulant_trajectory_bootstrap {C D : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D)
    (S : ℝ → ℝ → ℝ) (hS : ∀ a b, 0 ≤ S a b) :
    ∃ A₁ A₂ A₀ η : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₀ ∧ 0 < η ∧
      ∀ {h T : ℝ}, 0 < h → 0 ≤ T → h ≤ η → T * h ≤ η →
      ∀ (x₁ x₂ y₁ y₂ a : ℝ → ℝ → ℝ) (q : ℝ → ℝ),
        ContinuousOn (fun p : ℝ × ℝ ↦ x₁ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T) →
        ContinuousOn (fun p : ℝ × ℝ ↦ x₂ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T) →
        ContinuousOn q (Icc 0 1) →
        (∀ t ∈ Icc 0 T, x₁ 0 t = 0 ∧ x₂ 0 t = 0) → q 0 = 0 →
        (∀ v ∈ Icc 0 1, (∀ t ∈ Icc 0 T, x₁ v t ≤ A₁ * h ∧ x₂ v t ≤ A₂ * h) → q v ≤ A₀ * h →
          Continuous (y₂ v) ∧
          (∀ t ∈ Icc 0 T, x₂ v t ≤ C * (D * h + S A₁ A₂ * h ^ 2 * t)) ∧
          (∀ t ∈ Icc 0 T, y₂ v t ≤ C * (D * h * Real.exp (-2 * t) +
            S A₁ A₂ * h ^ 2 * ∫ v in (0 : ℝ)..t, Real.exp (-2 * (t - v)))) ∧
          (∀ t ∈ Icc 0 T, y₁ v t ≤ C * (D * h + ∫ s in (0 : ℝ)..t, y₂ v s + A₁ ^ 2 * h ^ 2)) ∧
          (∀ t ∈ Icc 0 T, a v t ≤ C / 2 * (A₂ * h + A₁ ^ 2 * h ^ 2)) ∧
          (∀ t ∈ Icc 0 T, x₁ v t ≤ y₁ v t + C * a v t) ∧ q v ≤ D * h + a v 0) →
        ∀ v ∈ Icc 0 1, q v < A₀ * h ∧ ∀ t ∈ Icc 0 T, x₁ v t < A₁ * h ∧ x₂ v t < A₂ * h := by
  let B := 2 * C ^ 2
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨A₁, A₂, A₀, η, hA₁, hA₂, hA₀, hη, hThreshold⟩ :=
    low_channel_thresholds D C C B B (C / 2) hD hC₀ hC₀ hB hB (by positivity) S hS
  refine ⟨A₁, A₂, A₀, η, hA₁, hA₂, hA₀, hη, ?_⟩
  intro h T hh hT hhη hThη x₁ x₂ y₁ y₂ a q h₁ h₂ hq hZero hQZero hImprove
  let X (x : ℝ → ℝ → ℝ) (v : ℝ) := sSup ((fun t ↦ x v t / h) '' Icc 0 T)
  let Q (v : ℝ) := q v / h
  have hXcont (x : ℝ → ℝ → ℝ)
      (hc : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T)) :
      ContinuousOn (X x) (Icc 0 1) := continuousOn_trajectorySup isCompact_Icc (hc.div_const h)
  have hXzero (x : ℝ → ℝ → ℝ) (hx : ∀ t ∈ Icc 0 T, x 0 t = 0) : X x 0 = 0 := by
    suffices he : (fun t ↦ x 0 t / h) '' Icc 0 T = {0} by simp [X, he]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp [hx t ht]
    · rintro hz
      simp only [mem_singleton_iff] at hz
      exact ⟨0, ⟨le_rfl, hT⟩, by simp [hx 0 ⟨le_rfl, hT⟩, hz]⟩
  have hXle (x : ℝ → ℝ → ℝ)
      (hc : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T))
      {v : ℝ} (hv : v ∈ Icc 0 1) (b : ℝ) :
      X x v ≤ b ↔ ∀ t ∈ Icc 0 T, x v t / h ≤ b := by
    have hp : Continuous (fun t : ℝ ↦ (v, t)) := continuous_const.prodMk continuous_id
    exact trajectorySup_le_iff hT ((hc.comp hp.continuousOn (fun t ht ↦ ⟨hv, ht⟩)).div_const h) b
  have hAll := threeChannel_bootstrap (hXcont x₁ h₁) (hXcont x₂ h₂) (hq.div_const h)
    hA₁ hA₂ hA₀ (hXzero x₁ fun t ht ↦ (hZero t ht).1) (hXzero x₂ fun t ht ↦ (hZero t ht).2)
    (show Q 0 = 0 by simp [Q, hQZero]) (fun v hv hX₁ hX₂ hQ ↦ by
      have hBoot (t : ℝ) (ht : t ∈ Icc 0 T) : x₁ v t ≤ A₁ * h ∧ x₂ v t ≤ A₂ * h :=
        ⟨(div_le_iff₀ hh).mp ((hXle x₁ h₁ hv A₁).mp hX₁ t ht),
         (div_le_iff₀ hh).mp ((hXle x₂ h₂ hv A₂).mp hX₂ t ht)⟩
      obtain ⟨hy₂, hCov, hCovR, hMeanR, hBack, hLocal, hBare⟩ := hImprove v hv hBoot ((div_le_iff₀ hh).mp hQ)
      obtain ⟨hTwo, hOne, hBare'⟩ := lowCumulant_three_improvements hC hD (hS A₁ A₂) hA₂.le hh hT
        hy₂ hCov hCovR hMeanR hBack hLocal hBare
      obtain ⟨hStrict₂, hStrict₁, hStrict₀⟩ := hThreshold h (T * h) hhη hThη
      exact ⟨((hXle x₁ h₁ hv _).mpr hOne).trans_lt hStrict₁,
        ((hXle x₂ h₂ hv _).mpr hTwo).trans_lt hStrict₂, hBare'.trans_lt hStrict₀⟩)
  intro v hv
  obtain ⟨hx₁, hx₂, hq⟩ := hAll v hv
  refine ⟨(div_lt_iff₀ hh).mp hq, fun t ht ↦ ?_⟩
  exact ⟨(div_lt_iff₀ hh).mp (((hXle x₁ h₁ hv _).mp le_rfl t ht).trans_lt hx₁),
    (div_lt_iff₀ hh).mp (((hXle x₂ h₂ hv _).mp le_rfl t ht).trans_lt hx₂)⟩

/-- Continue the low bootstrap when the auxiliary transported profiles
are evaluated on compact prefixes of the clock. Only the two actual
cumulant norms need a continuous terminal value. -/
theorem lowCumulant_trajectory_bootstrap_of_prefix {C D : ℝ} (hC : 1 ≤ C) (hD : 0 ≤ D)
    (S : ℝ → ℝ → ℝ) (hS : ∀ a b, 0 ≤ S a b) :
    ∃ A₁ A₂ A₀ η : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ 0 < A₀ ∧ 0 < η ∧
      ∀ {h T : ℝ}, 0 < h → 0 < T → h ≤ η → T * h ≤ η →
      ∀ (x₁ x₂ : ℝ → ℝ → ℝ) (q : ℝ → ℝ),
        ContinuousOn (fun p : ℝ × ℝ ↦ x₁ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T) →
        ContinuousOn (fun p : ℝ × ℝ ↦ x₂ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 T) →
        ContinuousOn q (Icc 0 1) →
        (∀ t ∈ Icc 0 T, x₁ 0 t = 0 ∧ x₂ 0 t = 0) → q 0 = 0 →
        (∀ v ∈ Icc 0 1, (∀ t ∈ Icc 0 T, x₁ v t ≤ A₁ * h ∧ x₂ v t ≤ A₂ * h) → q v ≤ A₀ * h →
          ∀ T' ∈ Ico 0 T, ∃ y₁ y₂ a : ℝ → ℝ, Continuous y₂ ∧
            (∀ t ∈ Icc 0 T', x₂ v t ≤ C * (D * h + S A₁ A₂ * h ^ 2 * t)) ∧
            (∀ t ∈ Icc 0 T', y₂ t ≤ C * (D * h * Real.exp (-2 * t) +
              S A₁ A₂ * h ^ 2 * ∫ v in (0 : ℝ)..t, Real.exp (-2 * (t - v)))) ∧
            (∀ t ∈ Icc 0 T', y₁ t ≤ C * (D * h + ∫ s in (0 : ℝ)..t, y₂ s + A₁ ^ 2 * h ^ 2)) ∧
            (∀ t ∈ Icc 0 T', a t ≤ C / 2 * (A₂ * h + A₁ ^ 2 * h ^ 2)) ∧
            (∀ t ∈ Icc 0 T', x₁ v t ≤ y₁ t + C * a t) ∧ q v ≤ D * h + a 0) →
        ∀ v ∈ Icc 0 1, q v < A₀ * h ∧ ∀ t ∈ Icc 0 T, x₁ v t < A₁ * h ∧ x₂ v t < A₂ * h := by
  let B := 2 * C ^ 2
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨A₁, A₂, A₀, η, hA₁, hA₂, hA₀, hη, hThreshold⟩ :=
    low_channel_thresholds D C C B B (C / 2) hD hC₀ hC₀ hB hB (by positivity) S hS
  refine ⟨A₁, A₂, A₀, η, hA₁, hA₂, hA₀, hη, ?_⟩
  intro h T hh hT hhη hThη x₁ x₂ q h₁ h₂ hq hZero hQZero hImprove
  let X (x : ℝ → ℝ → ℝ) (v : ℝ) := sSup ((fun t ↦ x v t / h) '' Icc 0 T)
  let Q (v : ℝ) := q v / h
  have hXcont (x : ℝ → ℝ → ℝ)
      (hc : ContinuousOn (uncurry x) (Icc 0 1 ×ˢ Icc 0 T)) :
      ContinuousOn (X x) (Icc 0 1) := continuousOn_trajectorySup isCompact_Icc (hc.div_const h)
  have hXzero (x : ℝ → ℝ → ℝ) (hx : ∀ t ∈ Icc 0 T, x 0 t = 0) : X x 0 = 0 := by
    have he : (fun t ↦ x 0 t / h) '' Icc 0 T = {0} := by
      rw [image_congr (show EqOn (fun t ↦ x 0 t / h) (fun _ ↦ 0) (Icc 0 T) by
        intro t ht; simp only [hx t ht, zero_div]), (nonempty_Icc.mpr hT.le).image_const]
    simp only [X, he, csSup_singleton]
  have hCont (x : ℝ → ℝ → ℝ) (hc : ContinuousOn (uncurry x) (Icc 0 1 ×ˢ Icc 0 T))
      {v : ℝ} (hv : v ∈ Icc 0 1) : ContinuousOn (fun t ↦ x v t / h) (Icc 0 T) :=
    (hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht ↦ ⟨hv, ht⟩)).div_const h
  have hXle (x : ℝ → ℝ → ℝ) (hc : ContinuousOn (uncurry x) (Icc 0 1 ×ˢ Icc 0 T))
      {v : ℝ} (hv : v ∈ Icc 0 1) (b : ℝ) :
      X x v ≤ b ↔ ∀ t ∈ Icc 0 T, x v t / h ≤ b := trajectorySup_le_iff hT.le (hCont x hc hv) b
  have hAll := threeChannel_bootstrap (hXcont x₁ h₁) (hXcont x₂ h₂) (hq.div_const h)
    hA₁ hA₂ hA₀ (hXzero x₁ fun t ht ↦ (hZero t ht).1) (hXzero x₂ fun t ht ↦ (hZero t ht).2)
    (show Q 0 = 0 by simp [Q, hQZero]) (fun v hv hX₁ hX₂ hQ ↦ by
      have hBoot (t : ℝ) (ht : t ∈ Icc 0 T) : x₁ v t ≤ A₁ * h ∧ x₂ v t ≤ A₂ * h :=
        ⟨(div_le_iff₀ hh).mp ((hXle x₁ h₁ hv A₁).mp hX₁ t ht),
          (div_le_iff₀ hh).mp ((hXle x₂ h₂ hv A₂).mp hX₂ t ht)⟩
      have hPrefix (t : ℝ) (ht : t ∈ Ico 0 T) :
          (∀ s ∈ Icc 0 t, x₂ v s / h ≤ C * D + C * S A₁ A₂ * (t * h)) ∧
          (∀ s ∈ Icc 0 t, x₁ v s / h ≤ B * (D + A₂) +
            B * (A₁ ^ 2 * h + (S A₁ A₂ + A₁ ^ 2) * (t * h))) ∧
          q v / h ≤ D + C / 2 * (A₂ + A₁ ^ 2 * h) := by
        obtain ⟨y₁, y₂, a, hy₂, hCov, hCovR, hMeanR, hBack, hLocal, hBare⟩ :=
          hImprove v hv hBoot ((div_le_iff₀ hh).mp hQ) t ht
        exact lowCumulant_three_improvements hC hD (hS A₁ A₂) hA₂.le hh ht.1
          hy₂ hCov hCovR hMeanR hBack hLocal hBare
      have hExtend (x : ℝ → ℝ → ℝ) (hc : ContinuousOn (uncurry x) (Icc 0 1 ×ˢ Icc 0 T))
          (b : ℝ) (hb : MapsTo (fun t ↦ x v t / h) (Ico 0 T) (Iic b)) : X x v ≤ b := by
        apply (hXle x hc hv b).mpr
        rw [← closure_Ico hT.ne]
        have hClosed := hb.closure_of_continuousOn ((closure_Ico hT.ne).symm ▸ hCont x hc hv)
        rw [isClosed_Iic.closure_eq] at hClosed
        exact hClosed
      have hTwo (t : ℝ) (ht : t ∈ Ico 0 T) : x₂ v t / h ≤ C * D + C * S A₁ A₂ * (T * h) :=
        ((hPrefix t ht).1 t ⟨ht.1, le_rfl⟩).trans (add_le_add_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2.le hh.le)
            (mul_nonneg hC₀ (hS A₁ A₂))) _)
      have hOne (t : ℝ) (ht : t ∈ Ico 0 T) : x₁ v t / h ≤
          B * (D + A₂) + B * (A₁ ^ 2 * h + (S A₁ A₂ + A₁ ^ 2) * (T * h)) := by
        refine ((hPrefix t ht).2.1 t ⟨ht.1, le_rfl⟩).trans ?_
        change B * (D + A₂) + B * (A₁ ^ 2 * h + (S A₁ A₂ + A₁ ^ 2) * (t * h)) ≤ _
        exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2.le hh.le)
            (add_nonneg (hS A₁ A₂) (sq_nonneg _))) _) hB) _
      obtain ⟨hStrict₂, hStrict₁, hStrict₀⟩ := hThreshold h (T * h) hhη hThη
      exact ⟨(hExtend x₁ h₁ _ hOne).trans_lt hStrict₁, (hExtend x₂ h₂ _ hTwo).trans_lt hStrict₂,
        (hPrefix 0 ⟨le_rfl, hT⟩).2.2.trans_lt hStrict₀⟩)
  intro v hv
  obtain ⟨hx₁, hx₂, hQ⟩ := hAll v hv
  refine ⟨(div_lt_iff₀ hh).mp hQ, fun t ht ↦ ?_⟩
  exact ⟨(div_lt_iff₀ hh).mp (((hXle x₁ h₁ hv _).mp le_rfl t ht).trans_lt hx₁),
    (div_lt_iff₀ hh).mp (((hXle x₂ h₂ hv _).mp le_rfl t ht).trans_lt hx₂)⟩

end PAM4D
