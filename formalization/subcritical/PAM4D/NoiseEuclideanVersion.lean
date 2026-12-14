import PAM4D.NoiseContinuousVersion
import PAM4D.NoiseCoupling

/-! Continuous Euclidean white-noise samples obtained by compatible local torus versions. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

noncomputable section

namespace PAM4D

private theorem euclideanWhiteNoise_local_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P) {R B r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B) :
    ∃ Z : Coordinates 4 → Ω → ℝ, Measurable (Function.uncurry Z) ∧
      (∀ x, ‖x‖ < r → Z x =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest hφ.continuous.measurable hSupport hB x)) ∧
      ∀ ω, Continuous (fun x => Z x ω) := by
  let L := 2 * (r + R + 1)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  letI : Fact (0 < L) := ⟨by linarith⟩
  obtain ⟨ξ, hMeas, hξ, hCont⟩ := exists_continuous_periodizedWhiteNoise hL hR
    (centeredPeriodicWhiteNoise W L) hφ hc hSupport hB
  have hProj : Continuous (torusProjection4 L) :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  refine ⟨fun x => ξ (torusProjection4 L x), ?_, ?_, fun ω => (hCont ω).comp hProj⟩
  · exact hMeas.comp ((hProj.measurable.comp measurable_fst).prodMk measurable_snd)
  · intro x hx
    have hClear : ‖x‖ + R < L / 2 := by dsimp [L]; linarith
    have h := hξ (torusProjection4 L x)
    rw [centeredPeriodicWhiteNoise_mollifier_eq hL hR W hφ.continuous.measurable hSupport hB x hClear] at h
    exact h

/-- Euclidean convolution of Gaussian white noise with a compactly
supported (C^1) mollifier has a jointly measurable version whose
sample functions are continuous at every sample point. -/
theorem exists_continuous_euclideanWhiteNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : WhiteNoiseLaw (volume : Measure (Coordinates 4)) P) {R B : ℝ} (hR : 0 ≤ R)
    {φ : Coordinates 4 → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hB : ∀ z, |φ z| ≤ B) :
    ∃ ξ : Coordinates 4 → Ω → ℝ, Measurable (Function.uncurry ξ) ∧
      (∀ x, ξ x =ᵐ[P] W.evaluate (euclideanMollifierNoiseTest hφ.continuous.measurable hSupport hB x)) ∧
      ∀ ω, Continuous (fun x => ξ x ω) := by
  classical
  choose Z hZm hZ hZc using fun n : ℕ =>
    euclideanWhiteNoise_local_version W hR (Nat.cast_nonneg (α := ℝ) n) hφ hc hSupport hB
  have hCompatibility (n m : ℕ) :
      ∀ᵐ ω ∂P, ∀ x : Coordinates 4, ‖x‖ < n → ‖x‖ < m → Z n x ω = Z m x ω := by
    let D := {x : Coordinates 4 | ‖x‖ < n ∧ ‖x‖ < m}
    obtain ⟨J, hJc, hJd⟩ := TopologicalSpace.exists_countable_dense D
    letI : Countable J := hJc
    have hOn : ∀ᵐ ω ∂P, ∀ j : J, Z n j.1.1 ω = Z m j.1.1 ω := by
      refine eventually_countable_forall.mpr fun j => ?_
      exact (hZ n j.1.1 j.1.2.1).trans (hZ m j.1.1 j.1.2.2).symm
    filter_upwards [hOn] with ω hω x hx hx'
    have hDense : DenseRange (fun j : J => (j : D)) := by
      simpa only [DenseRange, Subtype.range_coe] using hJd
    exact congrFun (hDense.equalizer ((hZc n ω).comp continuous_subtype_val)
      ((hZc m ω).comp continuous_subtype_val) (funext hω)) (⟨x, hx, hx'⟩ : D)
  have hAll : ∀ᵐ ω ∂P, ∀ (n m : ℕ) (x : Coordinates 4), ‖x‖ < n → ‖x‖ < m → Z n x ω = Z m x ω :=
    eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr (hCompatibility n)
  obtain ⟨N, hN, hNm, hNnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hAll)
  let k (x : Coordinates 4) := ⌊‖x‖⌋₊ + 1
  have hk (x : Coordinates 4) : ‖x‖ < k x := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ‖x‖
  let ξ (x : Coordinates 4) (ω : Ω) := if ω ∈ N then 0 else Z (k x) x ω
  have hMeas : Measurable (fun z : Coordinates 4 × Ω => Z (k z.1) z.1 z.2) := by
    have h := measurable_from_prod_countable (α := Coordinates 4 × Ω)
      (f := fun z : (Coordinates 4 × Ω) × ℕ => Z z.2 z.1.1 z.1.2) hZm
    exact h.comp (measurable_id.prodMk
      (((Nat.measurable_floor.comp continuous_norm.measurable).add_const 1).comp measurable_fst))
  refine ⟨ξ, Measurable.ite (measurable_snd hNm) measurable_const hMeas, ?_, ?_⟩
  · intro x
    have hOff : ∀ᵐ ω ∂P, ω ∉ N := ae_iff.mpr (by simpa only [not_not] using hNnull)
    filter_upwards [hOff, hZ (k x) x (hk x)] with ω hω hz
    simpa only [ξ, if_neg hω] using hz
  · intro ω
    by_cases hω : ω ∈ N
    · simpa only [ξ, if_pos hω] using (continuous_const : Continuous (fun _ : Coordinates 4 => (0 : ℝ)))
    · have hAgree (n m : ℕ) (x : Coordinates 4) (hx : ‖x‖ < n) (hx' : ‖x‖ < m) :
          Z n x ω = Z m x ω := by
        by_contra hn
        exact hω (hN (fun h => hn (h n m x hx hx')))
      apply continuous_iff_continuousAt.mpr
      intro x
      refine (hZc (k x) ω).continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hk x)] with y hy
      change ‖y‖ < (k x : ℝ) at hy
      simpa only [ξ, if_neg hω] using hAgree (k x) (k y) y hy (hk y)

end PAM4D
