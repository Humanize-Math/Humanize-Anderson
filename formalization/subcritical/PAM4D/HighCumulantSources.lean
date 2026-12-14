import PAM4D.HighCumulantBootstrap

/-!
# Normalized source of the high cumulants

The upward, singleton and interior binary terms have different arity
weights. The factorial identity makes the interior binary sum linear in
the arity after normalization.
-/

open Finset
open MeasureTheory Set
open scoped BigOperators Interval

noncomputable section

namespace PAM4D

/-- The high-channel weight, including the scale of the coupling. -/
def highCumulantWeight (ν A K h : ℝ) (k : ℕ) : ℝ :=
  A * K ^ (k - 2) * h ^ (k - 1) * wilsonWeight ν k

theorem highCumulantWeight_pos {ν A K h : ℝ} (hA : 0 < A) (hK : 0 < K) (hh : 0 < h) (k : ℕ) :
    0 < highCumulantWeight ν A K h k := by
  unfold highCumulantWeight wilsonWeight
  positivity

theorem highCumulantWeight_two_normalize (ν A₂ K h : ℝ) :
    highCumulantWeight ν (A₂ / wilsonWeight ν 2) K h 2 = A₂ * h := by
  have hW : 0 < wilsonWeight ν 2 := by unfold wilsonWeight; positivity
  simp only [highCumulantWeight, Nat.reduceSub, pow_zero, pow_one, mul_one]
  field_simp [hW.ne']

theorem highCumulantWeight_three_normalize (ν A₂ K h : ℝ) :
    highCumulantWeight ν (A₂ / wilsonWeight ν 2) K h 3 =
      (A₂ / wilsonWeight ν 2 * K * wilsonWeight ν 3) * h ^ 2 := by
  simp only [highCumulantWeight, Nat.reduceSub, pow_one]
  ring

private theorem wilsonWeight_succ_le {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    wilsonWeight ν (k + 1) ≤ ((k : ℝ) + 1) * wilsonWeight ν k := by
  unfold wilsonWeight
  rw [Nat.factorial_succ]
  push_cast
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow (by positivity) (by linarith) hν)

/-- One split in each of the (k) possible parent slots. -/
theorem highCumulant_upward_le {ν A K h : ℝ} (hν : 0 ≤ ν) (hA : 0 ≤ A) (hK : 0 ≤ K) (hh : 0 ≤ h)
    {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * highCumulantWeight ν A K h (k + 1) ≤
      highCumulantWeight ν A K h k * (K * h * (k : ℝ) * ((k : ℝ) + 1)) := by
  unfold highCumulantWeight
  rw [show k + 1 - 2 = (k - 2) + 1 by omega, show k + 1 - 1 = (k - 1) + 1 by omega,
    pow_succ, pow_succ]
  have hUp := mul_le_mul_of_nonneg_left (wilsonWeight_succ_le hν k)
    (show 0 ≤ (k : ℝ) * (A * (K ^ (k - 2) * K) * (h ^ (k - 1) * h)) by positivity)
  calc
    _ = ((k : ℝ) * (A * (K ^ (k - 2) * K) * (h ^ (k - 1) * h))) * wilsonWeight ν (k + 1) := by ring
    _ ≤ _ := hUp.trans_eq (by ring)

private theorem highCumulant_binary_identity {ν A K h : ℝ} (hK : 0 < K)
    {a b k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : a + b = k + 1) :
    (k : ℝ) * ((k - 1).choose (a - 1) : ℝ) *
        (highCumulantWeight ν A K h a * highCumulantWeight ν A K h b) =
      highCumulantWeight ν A K h k * (A / K) *
        ((a : ℝ) * (b : ℝ) * (((k : ℝ) + 1) / (((a : ℝ) + 1) * ((b : ℝ) + 1))) ^ ν) := by
  have hP : (a - 2) + (b - 2) + 1 = k - 2 := by omega
  have hH : (a - 1) + (b - 1) = k - 1 := by omega
  have hPower : K ^ (a - 2) * K ^ (b - 2) = K ^ (k - 2) / K := by
    rw [← pow_add, ← hP, pow_succ, mul_div_cancel_right₀ _ hK.ne']
  have hCoupling : h ^ (a - 1) * h ^ (b - 1) = h ^ (k - 1) := by rw [← pow_add, hH]
  have hWilson := split_wilsonWeight ν a b k (by omega) (by omega) hk
  unfold highCumulantWeight
  calc
    _ = (A ^ 2 * (K ^ (a - 2) * K ^ (b - 2)) * (h ^ (a - 1) * h ^ (b - 1))) *
      ((k : ℝ) * ((k - 1).choose (a - 1) : ℝ) * (wilsonWeight ν a * wilsonWeight ν b)) := by ring
    _ = _ := by rw [hPower, hCoupling, hWilson]; ring

/-- Uniform bound for the normalized interior binary source. The
constant depends only on the exponent of the factorial weight. -/
theorem highCumulant_binary_sum_le {ν : ℝ} (hν : 2 < ν) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {A K h : ℝ}, 0 < A → 0 < K → 0 < h →
      ∀ {k : ℕ}, 3 ≤ k → ∀ S : Finset (ℕ × ℕ),
        (∀ p ∈ S, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 = k + 1) →
        (∑ p ∈ S, (k : ℝ) * ((k - 1).choose (p.1 - 1) : ℝ) *
          (highCumulantWeight ν A K h p.1 * highCumulantWeight ν A K h p.2)) ≤
          highCumulantWeight ν A K h k * (B * (A / K) * k) := by
  let Z := ∑' a : ℕ, (a : ℝ) / ((a : ℝ) + 1) ^ ν
  let B := (2 : ℝ) ^ ν * (4 * Z)
  have hZ : 0 ≤ Z := tsum_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro A K h hA hK hh k hk S hs
  let W := highCumulantWeight ν A K h k
  have hW : 0 ≤ W := (highCumulantWeight_pos hA hK hh _).le
  have hEq (p : ℕ × ℕ) (hp : p ∈ S) :=
    highCumulant_binary_identity (ν := ν) (A := A) (h := h) hK
      (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2
  have hKscale : ((k : ℝ) + 1) ≤ 2 * k := by
    have h := (show (3 : ℝ) ≤ k by exact_mod_cast hk)
    linarith
  calc
    _ = W * (A / K) * (∑ p ∈ S, (p.1 : ℝ) * (p.2 : ℝ) *
        (((k : ℝ) + 1) / (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) ^ ν) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hEq
    _ ≤ W * (A / K) * (2 ^ ν * ((k : ℝ) + 1) * (2 * Z)) :=
      mul_le_mul_of_nonneg_left (wilson_split_sum hν S (fun p hp ↦ (hs p hp).2.2)) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hKscale (show 0 ≤ 2 * Z by positivity))
        (show 0 ≤ W * (A / K) * 2 ^ ν by positivity)
      refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
      · ring
      · dsimp [B]; ring

/-- From the upward, singleton and interior binary contraction estimates,
derive the normalized pointwise source used in the causal bootstrap.
The next cumulant vanishes above the degree cutoff. The order-two input
is bounded by the same weight formula as the high orders. -/
theorem highCumulant_pointwise_source_normalized {ν : ℝ} (hν : 2 < ν) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {A K h A₁ D : ℝ}, 0 < A → 0 < K → 0 < h → 0 ≤ A₁ → 0 ≤ D →
      ∀ {Q k : ℕ}, 3 ≤ k → k ≤ Q + 1 →
      ∀ (X : ℕ → ℝ) (F : ℝ) (S : Finset (ℕ × ℕ)),
        (∀ j, 0 ≤ X j) → X 1 ≤ A₁ * h → X (Q + 2) = 0 →
        (∀ j, 2 ≤ j → j ≤ Q + 1 → X j ≤ highCumulantWeight ν A K h j) →
        (∀ p ∈ S, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 = k + 1) →
        F ≤ D * ((k : ℝ) * X (k + 1) + 2 * k * (X 1 * X k) +
          ∑ p ∈ S, (k : ℝ) * ((k - 1).choose (p.1 - 1) : ℝ) * (X p.1 * X p.2)) →
        F / highCumulantWeight ν A K h k ≤
          (B * D) * (K * h * (k : ℝ) * ((k : ℝ) + 1) + A₁ * h * k + (A / K) * k) := by
  obtain ⟨C, hC, hCount⟩ := highCumulant_binary_sum_le hν
  let B := max 2 C
  have hB : 0 ≤ B := le_max_of_le_left (by norm_num)
  refine ⟨B, le_max_of_le_left (by norm_num), ?_⟩
  intro A K h A₁ D hA hK hh hA₁ hD Q k hk hkQ X F S hX hOne hTop hEntry hs hSource
  let W := highCumulantWeight ν A K h
  have hW (j : ℕ) : 0 < W j := highCumulantWeight_pos hA hK hh j
  have hk₀ : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hNext : X (k + 1) ≤ W (k + 1) := by
    by_cases h : k + 1 ≤ Q + 1
    · exact hEntry _ (by omega) h
    · rw [show k + 1 = Q + 2 by omega, hTop]
      exact (hW _).le
  have hUp := (mul_le_mul_of_nonneg_left hNext hk₀).trans
    (highCumulant_upward_le (ν := ν) (A := A) (K := K) (h := h) (by linarith) hA.le hK.le hh.le (by omega))
  have hSingleton : 2 * k * (X 1 * X k) ≤ W k * (2 * (A₁ * h * k)) := by
    have hProd := mul_le_mul hOne (hEntry k (by omega) hkQ) (hX _) (mul_nonneg hA₁ hh.le)
    exact (mul_le_mul_of_nonneg_left hProd (by positivity)).trans_eq (by ring)
  have hInterior : (∑ p ∈ S, (k : ℝ) * ((k - 1).choose (p.1 - 1) : ℝ) * (X p.1 * X p.2)) ≤
      W k * (C * (A / K) * k) := by
    refine (sum_le_sum (g := fun p : ℕ × ℕ ↦
      (k : ℝ) * ((k - 1).choose (p.1 - 1) : ℝ) * (W p.1 * W p.2)) ?_).trans (hCount hA hK hh hk S hs)
    intro p hp
    obtain ⟨hp₁, hp₂, hsum⟩ := hs p hp
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hEntry _ hp₁ (by omega)) (hEntry _ hp₂ (by omega)) (hX _) (hW _).le) (by positivity)
  apply (div_le_iff₀ (hW k)).mpr
  calc
    _ ≤ D * (W k * (K * h * (k : ℝ) * ((k : ℝ) + 1)) +
      W k * (2 * (A₁ * h * k)) + W k * (C * (A / K) * k)) :=
      hSource.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hUp hSingleton) hInterior) hD)
    _ = D * W k * (K * h * (k : ℝ) * ((k : ℝ) + 1) + 2 * (A₁ * h * k) + C * ((A / K) * k)) := by ring
    _ ≤ D * W k * (B * (K * h * (k : ℝ) * ((k : ℝ) + 1)) + B * (A₁ * h * k) + B * ((A / K) * k)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hD (hW _).le)
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact le_mul_of_one_le_left (by positivity) (le_max_of_le_left (by norm_num))
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = _ := by ring

/-- High-channel bound from entry, transport and contraction estimates in
the physical norms, with thresholds independent of the retained order. -/
theorem highCumulant_physical_weights_bootstrap {ν P E D A C : ℝ}
    (hν : 2 < ν) (hP : 0 ≤ P) (hE : 0 ≤ E) (hD : 0 ≤ D) (hA : 0 < A) (hC : 0 ≤ C) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ {Q : ℕ}, 2 ≤ Q → ∀ {h A₁ T : ℝ}, 0 < h → 0 ≤ A₁ → 0 ≤ T →
        K * (Q + 2 : ℝ) * h ≤ c → A₁ * h ≤ c →
      ∀ (X F : ℕ → ℝ → ℝ) (splits : ℕ → Finset (ℕ × ℕ)),
        (∀ k ∈ Finset.Icc 3 (Q + 1), ContinuousOn (X k) (Icc 0 T)) →
        (∀ k ∈ Finset.Icc 3 (Q + 1), Continuous (F k)) →
        (∀ t ∈ Icc 0 T, ∀ j, 0 ≤ X j t) →
        (∀ t ∈ Icc 0 T, X 1 t ≤ A₁ * h) →
        (∀ t ∈ Icc 0 T, X 2 t ≤ highCumulantWeight ν A K h 2) →
        (∀ t ∈ Icc 0 T, X (Q + 2) t = 0) →
        (∀ k ∈ Finset.Icc 3 (Q + 1), ∀ p ∈ splits k, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 = k + 1) →
        (∀ k ∈ Finset.Icc 3 (Q + 1), ∀ t ∈ Icc 0 T,
          X k t ≤ E * D ^ k * (k.factorial : ℝ) * h ^ (k - 1) +
            ∫ u in (0 : ℝ)..t, arityKernel P k u * F k (t - u)) →
        (∀ k ∈ Finset.Icc 3 (Q + 1), ∀ t ∈ Icc 0 T,
          F k t ≤ C * ((k : ℝ) * X (k + 1) t + 2 * k * (X 1 t * X k t) +
            ∑ p ∈ splits k, (k : ℝ) * ((k - 1).choose (p.1 - 1) : ℝ) * (X p.1 t * X p.2 t))) →
        ∀ t ∈ Icc 0 T, ∀ k ∈ Finset.Icc 3 (Q + 1), X k t < highCumulantWeight ν A K h k := by
  obtain ⟨B,hB,hSourceBound⟩ := highCumulant_pointwise_source_normalized hν
  obtain ⟨K,c,hK,hc,hBoot⟩ := highCumulant_volterra_bootstrap (ν := ν) (P := P) (D := D)
    (A := A) (E := E) (C := B * C) (by linarith) hP hD hA hE (by positivity)
  refine ⟨K,c,hK,hc,?_⟩
  intro Q hQ h A₁ T hh hA₁ hT hTop hSmall X F splits hX hF hNonneg hOne hTwo hTrunc hSplits hVol hSource
  let W := highCumulantWeight ν A K h
  let Y (k : ℕ) (t : ℝ) := X k t / W k
  let G (k : ℕ) (t : ℝ) := F k t / W k
  have hW (k : ℕ) : 0 < W k := highCumulantWeight_pos hA hK hh k
  have hIneq (k : ℕ) (hk : k ∈ Finset.Icc 3 (Q + 1)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Y k t ≤ E * D ^ k * ((k : ℝ) + 1) ^ ν / (A * K ^ (k - 2)) +
        ∫ u in (0 : ℝ)..t, arityKernel P k u * G k (t - u) := by
    have hEntry : (E * D ^ k * (k.factorial : ℝ) * h ^ (k - 1)) / W k =
        E * D ^ k * ((k : ℝ) + 1) ^ ν / (A * K ^ (k - 2)) := by
      unfold W highCumulantWeight wilsonWeight
      have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have hz : (0 : ℝ) < ((k : ℝ) + 1) ^ ν := by positivity
      field_simp [hA.ne', hK.ne', hh.ne', hfac.ne', hz.ne']
      ring
    refine (div_le_div_of_nonneg_right (hVol k hk t ht) (hW k).le).trans_eq ?_
    rw [add_div, hEntry, ← intervalIntegral.integral_div]
    simp only [G, mul_div_assoc]
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) (hy : ∀ j ∈ Finset.Icc 3 (Q + 1), Y j t ≤ 1)
      (k : ℕ) (hk : k ∈ Finset.Icc 3 (Q + 1)) :
      G k t ≤ B * C * (K * h * (k : ℝ) * ((k : ℝ) + 1) + A₁ * h * k + (A / K) * k) := by
    have hHalf (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ Q + 1) : X j t ≤ W j := by
      by_cases hEq : j = 2
      · simpa only [hEq] using hTwo t ht
      · simpa only [one_mul] using (div_le_iff₀ (hW j)).mp (hy j (Finset.mem_Icc.mpr ⟨by omega,hj'⟩))
    exact hSourceBound hA hK hh hA₁ hC (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      (fun j ↦ X j t) (F k t) (splits k) (hNonneg t ht) (hOne t ht) (hTrunc t ht) hHalf
      (hSplits k hk) (hSource k hk t ht)
  have hResult := hBoot hQ hh hA₁ hT hTop hSmall Y G
    (fun k hk ↦ (hX k hk).div_const _) (fun k hk ↦ (hF k hk).div_const _) hIneq hBound
  intro t ht k hk
  simpa only [one_mul] using (div_lt_iff₀ (hW k)).mp (hResult t ht k hk)

end PAM4D
