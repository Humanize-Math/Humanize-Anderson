import PAM4D.RG
import Mathlib.Topology.Order.Compact

/-!
# First-exit estimate for the high cumulants

A finite family closes under a causal strict improvement. The large
arity weight absorbs the ultraviolet entry constants before the
smallness conditions on the coupling and retained degrees are chosen.
-/

open Finset Set
open scoped BigOperators

noncomputable section

namespace PAM4D

/-- First exit for finitely many continuous channels. At any first
crossing, all channels obey their weak bound throughout the past. -/
theorem finiteCausalBootstrap {I : Type*} (S : Finset I) (hS : S.Nonempty)
    {T : ℝ} (X : I → ℝ → ℝ)
    (hc : ∀ i ∈ S, ContinuousOn (X i) (Icc 0 T))
    (h₀ : ∀ i ∈ S, X i 0 < 1)
    (hStep : ∀ t ∈ Icc 0 T, (∀ u ∈ Icc 0 t, ∀ i ∈ S, X i u ≤ 1) →
      ∀ i ∈ S, X i t < 1) :
    ∀ t ∈ Icc 0 T, ∀ i ∈ S, X i t < 1 := by
  classical
  let Z (t : ℝ) := S.sup' hS (fun i ↦ X i t)
  have hZ : ContinuousOn Z (Icc 0 T) := by
    change ContinuousOn (fun t ↦ S.sup' hS (fun i ↦ X i t)) (Icc 0 T)
    exact ContinuousOn.finset_sup'_apply hS hc
  have hZ₀ : Z 0 < 1 := (Finset.sup'_lt_iff hS).mpr h₀
  intro t ht i hi
  by_contra! hCross
  let F := (Icc (0 : ℝ) T) ∩ Z ⁻¹' Ici 1
  have hF : IsCompact F := isCompact_Icc.of_isClosed_subset
    (hZ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  have hMember : t ∈ F := ⟨ht, hCross.trans (Finset.le_sup' (fun j ↦ X j t) hi)⟩
  obtain ⟨v, hv, hMin⟩ := hF.exists_isMinOn ⟨t, hMember⟩ continuous_id.continuousOn
  have hv₀ : v ∈ Icc 0 T := hv.1
  have hBefore : ∀ u ∈ Icc 0 v, Z u ≤ 1 := by
    intro u hu
    by_contra! hU
    have hUC : ContinuousOn Z (Icc 0 u) := hZ.mono (Icc_subset_Icc_right (hu.2.trans hv₀.2))
    obtain ⟨a, ha, hEq⟩ := intermediate_value_Icc hu.1 hUC ⟨hZ₀.le, hU.le⟩
    have ha_lt : a < u := lt_of_le_of_ne ha.2 (fun h ↦ hU.ne (h ▸ hEq).symm)
    have ha_mem : a ∈ F := ⟨⟨ha.1, ha.2.trans (hu.2.trans hv₀.2)⟩, hEq.ge⟩
    exact (not_le_of_gt (ha_lt.trans_le hu.2)) (hMin ha_mem)
  have hImproved := hStep v hv₀ fun u hu j hj ↦
    (Finset.le_sup' (fun j ↦ X j u) hj).trans (hBefore u hu)
  have hv₁ : 1 ≤ Z v := hv.2
  exact (not_lt_of_ge hv₁) ((Finset.sup'_lt_iff hS).mpr hImproved)

/-- Majorize the polynomial in the entry cost by a fixed exponential in
the excess arity. The bound includes the lowest high channel. -/
theorem highCumulant_entry_ratio {ν D A C : ℝ}
    (hν : 0 ≤ ν) (hD : 0 ≤ D) (hA : 0 < A) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ {K : ℝ}, B ≤ K → ∀ {k : ℕ}, 3 ≤ k →
      C * D ^ k * ((k : ℝ) + 1) ^ ν / (A * K ^ (k - 2)) ≤ 1 / 4 := by
  let B := max (1 + D * 2 ^ ν) (4 * C * D ^ 3 * 4 ^ ν / A)
  have hB : 0 < B := (by positivity : 0 < 1 + D * 2 ^ ν).trans_le (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro K hBK k hk
  have hK := hB.trans_le hBK
  let j := k - 3
  have hkEq : k = j + 3 := by dsimp [j]; omega
  have hkj : k - 2 = j + 1 := by omega
  have hUpper (j : ℕ) : (j : ℝ) + 4 ≤ 4 * (2 : ℝ) ^ j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have h₂ : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_succ, pow_succ]
      linarith
  have hkUpper : (k : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ j := by
    rw [hkEq]
    push_cast
    linarith [hUpper j]
  have hPow := Real.rpow_le_rpow (by positivity : 0 ≤ (k : ℝ) + 1) hkUpper hν
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ) ν,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] at hPow
  have hKBase : D * 2 ^ ν ≤ K := (le_add_of_nonneg_left (by norm_num)).trans
    ((le_max_left _ _ : 1 + D * 2 ^ ν ≤ B).trans hBK)
  have hKHead : 4 * C * D ^ 3 * 4 ^ ν ≤ A * K := by
    have hh := (le_max_right (1 + D * 2 ^ ν) (4 * C * D ^ 3 * 4 ^ ν / A)).trans hBK
    simpa only [mul_comm A K] using (div_le_iff₀ hA).mp hh
  apply (div_le_iff₀ (mul_pos hA (pow_pos hK _))).mpr
  calc
    _ ≤ C * D ^ k * (4 ^ ν * (2 ^ ν) ^ j) := mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = (C * D ^ 3 * 4 ^ ν) * (D * 2 ^ ν) ^ j := by
      nth_rw 1 [hkEq]
      rw [pow_add, mul_pow]
      ring
    _ ≤ (A * K / 4) * K ^ j := by
      apply mul_le_mul (by linarith [hKHead]) (pow_le_pow_left₀ (by positivity) hKBase _)
        (by positivity) (by positivity)
    _ = _ := by rw [hkj, pow_succ]; ring

private theorem continuous_arityKernel (P : ℝ) (k : ℕ) : Continuous (arityKernel P k) := by
  have hg : Continuous (fun v : ℝ ↦
      1 + Real.sqrt ((1 - Real.exp (-2 * v)) * Real.log (2 * (k : ℝ) + 1))) := by fun_prop
  exact (by fun_prop : Continuous (fun v : ℝ ↦ Real.exp (-(2 * (k : ℝ) - 4) * v))).mul
    (hg.rpow_const fun _ ↦ Or.inl (by positivity))

/-- Close the normalized high-channel Volterra estimate with one
threshold for all retained orders. The inputs are the entry estimate
after transport and the pointwise source estimate during the bootstrap. -/
theorem highCumulant_volterra_bootstrap {ν P D A E C : ℝ}
    (hν : 0 ≤ ν) (hP : 0 ≤ P) (hD : 0 ≤ D) (hA : 0 < A) (hE : 0 ≤ E) (hC : 0 ≤ C) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ {Q : ℕ} (_ : 2 ≤ Q) {h A₁ T : ℝ}, 0 < h → 0 ≤ A₁ → 0 ≤ T →
        K * (Q + 2 : ℝ) * h ≤ c → A₁ * h ≤ c →
      ∀ (X F : ℕ → ℝ → ℝ),
        (∀ k ∈ Finset.Icc 3 (Q + 1), ContinuousOn (X k) (Icc 0 T)) →
        (∀ k ∈ Finset.Icc 3 (Q + 1), Continuous (F k)) →
        (∀ k ∈ Finset.Icc 3 (Q + 1), ∀ t ∈ Icc 0 T, X k t ≤
          E * D ^ k * ((k : ℝ) + 1) ^ ν / (A * K ^ (k - 2)) +
          ∫ u in (0 : ℝ)..t, arityKernel P k u * F k (t - u)) →
        (∀ t ∈ Icc 0 T, (∀ j ∈ Finset.Icc 3 (Q + 1), X j t ≤ 1) →
          ∀ k ∈ Finset.Icc 3 (Q + 1),
            F k t ≤ C * (K * h * (k : ℝ) * ((k : ℝ) + 1) + A₁ * h * k + (A / K) * k)) →
        ∀ t ∈ Icc 0 T, ∀ k ∈ Finset.Icc 3 (Q + 1), X k t < 1 := by
  obtain ⟨B, hB, hEntry⟩ := highCumulant_entry_ratio hν hD hA hE
  let G := 3 * Real.exp (3 * P ^ 2)
  let J := C * G
  let K := max B (1 + 8 * J * A)
  let c := 1 / (8 * (J + 1))
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hJ : 0 ≤ J := mul_nonneg hC hG
  have hKB : B ≤ K := le_max_left _ _
  have hK : 0 < K := hB.trans_le hKB
  have hc : 0 < c := by dsimp [c]; positivity
  have hCJ : J * c ≤ 1 / 8 := by
    dsimp [c]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hTail : J * (A / K) ≤ 1 / 8 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hK (by norm_num : (0 : ℝ) < 8)]
    have h := le_max_right B (1 + 8 * J * A)
    change 1 + 8 * J * A ≤ K at h
    linarith
  refine ⟨K, c, hK, hc, ?_⟩
  intro Q hQ h A₁ T hh hA₁ hT hTop hLow X F hX hF hVolterra hSource
  let S := Finset.Icc 3 (Q + 1)
  have hS : S.Nonempty := ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  apply finiteCausalBootstrap S hS X hX
  · intro k hk
    have hk₃ := (Finset.mem_Icc.mp hk).1
    have h := hVolterra k hk 0 ⟨le_rfl, hT⟩
    rw [intervalIntegral.integral_same, add_zero] at h
    exact (h.trans (hEntry hKB hk₃)).trans_lt (by norm_num)
  · intro t ht hPast k hk
    have ⟨hk₃, hkTop⟩ := Finset.mem_Icc.mp hk
    let M := C * (K * h * (k : ℝ) * ((k : ℝ) + 1) + A₁ * h * k + (A / K) * k)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hStep : (∫ u in (0 : ℝ)..t, arityKernel P k u * F k (t - u)) ≤ M * (G / k) := by
      have hKernel := continuous_arityKernel P k
      have hF' : Continuous (fun u ↦ F k (t - u)) := (hF k hk).comp (continuous_const.sub continuous_id)
      calc
        _ ≤ (∫ u in (0 : ℝ)..t, M * arityKernel P k u) := by
          refine intervalIntegral.integral_mono_on ht.1 ((hKernel.mul hF').intervalIntegrable _ _)
            ((continuous_const.mul hKernel).intervalIntegrable _ _) fun u hu ↦ ?_
          rw [mul_comm M]
          have huTime : t - u ∈ Icc (0 : ℝ) t := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
          exact mul_le_mul_of_nonneg_left (hSource (t - u) ⟨huTime.1, huTime.2.trans ht.2⟩
            (hPast (t - u) huTime) k hk) (by unfold arityKernel; positivity)
        _ ≤ _ := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (arityKernel_integrated_gain hP hk₃ ht.1) hM
    have hSize : K * h * ((k : ℝ) + 1) ≤ c := by
      have hkQ : (k : ℝ) ≤ (Q : ℝ) + 1 := by exact_mod_cast hkTop
      have hFactor := mul_le_mul_of_nonneg_left
        (show (k : ℝ) + 1 ≤ (Q : ℝ) + 2 by linarith) (mul_nonneg hK.le hh.le)
      linarith only [hFactor, hTop, show K * h * ((Q : ℝ) + 2) = K * ((Q : ℝ) + 2) * h by ring]
    have hEq : M * (G / k) = J * (K * h * ((k : ℝ) + 1)) + J * (A₁ * h) + J * (A / K) := by
      dsimp [M, J]
      field_simp [hk₀.ne']
      ring
    have h₁ := (mul_le_mul_of_nonneg_left hSize hJ).trans hCJ
    have h₂ := (mul_le_mul_of_nonneg_left hLow hJ).trans hCJ
    have h₃ := hEntry hKB hk₃
    have h := hVolterra k hk t ht
    rw [hEq] at hStep
    linarith

end PAM4D
