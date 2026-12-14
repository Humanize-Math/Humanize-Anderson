import FixedMass.RareMarkedFluctuationExclusions
import FixedMass.RareMarkedFluctuationRates

/-! Geometric radii turn the physical one-block marked rate into the
simultaneous exclusions used for the selected two-test limits. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
theorem exists_marked_geometric_fluctuation_exclusions
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    {X : Type*} [NormedAddCommGroup X] (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    {I J P Q q strength Ccount : ℝ} (hJ : I < J) (hP : 0 < P) (hQ : 0 < Q)
    (hq : 0 < q) (hq' : q < 1) (hStrength : 0 ≤ strength) (hCcount : 0 ≤ Ccount) (p : ℕ)
    (F A : ℕ → ℕ → ∀ n, Ω n → X) (D : ℕ → ℕ → ℕ → ∀ n, Ω n → X)
    (N : ℕ → ℕ → ℕ) (u : ℕ → ℕ → ℕ → ℝ)
    (C : ℕ → ℝ) (hC : ∀ k, 0 ≤ C k)
    (K : ℕ → ℕ → ℝ) (hK : ∀ k j, 0 ≤ K k j)
    (E : ℕ → ℕ → ℕ → ℝ)
    (hCount : ∀ j, ∀ᶠ n in atTop, (N j n:ℝ) ≤ Ccount*(1+Real.log (L n)))
    (hRad : ∀ j, ∀ᶠ n in atTop, ∀ i < N j n, P*q^(j+i) ≤ u j i n ∧ u j i n ≤ Q*q^(j+i))
    (hTel : ∀ k j, ∀ᶠ n in atTop, ∀ ω, F k j n ω = A k j n ω+
      ∑ i ∈ Finset.range (N j n), D k j (j+i) n ω)
    (hStart : ∀ k j, ∀ᶠ n in atTop, μ n {ω | E k j n < ‖A k j n ω‖} ≤
      ENNReal.ofReal (K k j*Real.exp (-((J+1)*L n))))
    (hStep : ∀ k j, ∀ᶠ n in atTop, ∀ i < N j n, μ n {ω |
        C k*(roughThreshold strength (L n) p+(u j i n)^2*(1+|Real.log (u j i n)|)^4+(u j i n)^3) <
          ‖D k j (j+i) n ω‖} ≤ ENNReal.ofReal (K k j*Real.exp (-((J+1)*L n))))
    (hE : ∀ k j, Tendsto (E k j) atTop (𝓝 0)) :
    ∃ Bad : ℕ → ∀ n, Set (Ω n),
      (∀ k, ∃ d > I, ∀ᶠ n in atTop, μ n (Bad k n) ≤ ENNReal.ofReal (Real.exp (-d*L n))) ∧
      ∀ (θ : ℕ → ℕ) (ω : ∀ n, Ω (θ n)), StrictMono θ →
        (∀ k, ∀ᶠ n in atTop, ω n ∉ Bad k (θ n)) →
        ∀ k, Tendsto (fun v : ℕ × ℕ => F k v.1 (θ v.2) (ω v.2)) rareIteratedLimit (𝓝 0) := by
  obtain ⟨b,hb,hS,hbnd⟩ := exists_summable_marked_window_envelope hP hQ hq hq'
  let z (k n : ℕ) := C k*max 0 (roughThreshold strength (L n) p)
  let B (k i : ℕ) := C k*b i
  let R (k j : ℕ) := (1+Ccount)*K k j
  have hz (k n : ℕ) : 0 ≤ z k n := mul_nonneg (hC k) (le_max_left _ _)
  have hζ (n : ℕ) (hn : 1 ≤ L n) : max 0 (roughThreshold strength (L n) p) =
      roughThreshold strength (L n) p := by
    apply max_eq_right
    unfold roughThreshold
    exact mul_nonneg (mul_nonneg hStrength (Real.rpow_nonneg (zero_le_one.trans hn) _))
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hn)) _)
  have hCard (k j : ℕ) : ∀ᶠ n in atTop, (1+(N j n:ℝ))*K k j ≤ R k j*(L n)^1 := by
    simpa only [R,pow_zero,mul_one] using eventually_marked_logarithmic_block_prefactor_le L (N j)
      (fun _ => K k j) hCcount (hK k j) 0 hL (hCount j) (.of_forall fun _ => by rw [pow_zero,mul_one])
  have hBlock (k j : ℕ) : ∀ᶠ n in atTop, ∀ i < N j n, μ n {ω |
      B k (j+i)+z k n < ‖D k j (j+i) n ω‖} ≤ ENNReal.ofReal (K k j*Real.exp (-((J+1)*L n))) := by
    filter_upwards [hRad j,hStep k j] with n hnRad hnTail i hi
    have h := hbnd (j+i) (hnRad i hi).1 (hnRad i hi).2
    have hThresh : C k*(roughThreshold strength (L n) p+(u j i n)^2*(1+|Real.log (u j i n)|)^4+(u j i n)^3) ≤
        B k (j+i)+z k n := by
      dsimp only [B,z]
      calc
        _ = C k*((u j i n)^2*(1+|Real.log (u j i n)|)^4+(u j i n)^3)+
            C k*roughThreshold strength (L n) p := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h (hC k))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (hC k))
    exact (measure_mono (fun _ hω => hThresh.trans_lt hω)).trans (hnTail i hi)
  have hSmall (k j : ℕ) : Tendsto (fun n => E k j n+(N j n:ℝ)*z k n) atTop (𝓝 0) := by
    have h := (tendsto_marked_roughThreshold_times_block_count L (N j) hStrength p hL (hCount j)).const_mul (C k)
    rw [mul_zero] at h
    have h' : Tendsto (fun n => (N j n:ℝ)*z k n) atTop (𝓝 0) := by
      refine h.congr' ?_
      filter_upwards [hL.eventually_ge_atTop (1:ℝ)] with n hn
      dsimp only [z]
      rw [hζ n hn]
      ring
    simpa only [add_zero] using (hE k j).add h'
  exact exists_marked_fluctuation_block_exclusions μ L hL hJ F A D N z hz B R E
    (fun k i => mul_nonneg (hC k) (hb i)) (fun k => hS.mul_left (C k)) (fun k j _ => K k j)
    1 hCard hTel hStart hBlock hSmall

end FixedMass
