import Critical.Comparison

/-!
# Backward paths from a prescribed terminal length, §§10–12

For a path from cutoff F down to index j, the *last* vertex k denotes
the prescribed endpoint at F. Vertices i < k denote the dyadic cutoffs
2^i. Thus the last increment may cover only part of its interval. The
bounds below do not depend on the number of intervals.
-/

noncomputable section
open Filter Topology
namespace Critical.Paths
open Dyadic

variable {C η c F y u : ℝ} {j k : ℕ}

private theorem sum_dist {X : Type*} [PseudoMetricSpace X] (z : ℕ → X) (A : ℕ → ℝ)
    (hjk : j ≤ k) (hstep : ∀ i, j ≤ i → i < k → dist (z i) (z (i+1)) ≤ A i - A (i+1)) :
    dist (z j) (z k) ≤ A j - A k := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih =>
    have h := ih (fun i hi hi' => hstep i hi (Nat.lt_succ_of_lt hi'))
    linarith only [h, dist_triangle (z j) (z k) (z (k+1)), hstep k hjk (Nat.lt_succ_self k)]

/-- Sum (oscy), or (goodG) with exponent one. -/
theorem sum_poly {X : Type*} [PseudoMetricSpace X] (z : ℕ → X)
    (hC : 0 < C) (hη : 0 < η) (hjk : j ≤ k)
    (hstep : ∀ i, j ≤ i → i < k → dist (z i) (z (i+1)) ≤ C * scale i ^ (-η)) :
    dist (z j) (z k) ≤ poly C η j := by
  refine le_trans (sum_dist z (poly C η) hjk ?_) (sub_le_self _ (poly_nonneg hC hη k))
  intro i hi hi'
  rw [poly_diff C hη]
  exact hstep i hi hi'

/-- The exponentially small law errors also sum on all finite paths. -/
theorem shadow {X : Type*} [PseudoMetricSpace X] (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ j in atTop, ∀ k ≥ j, ∀ z : ℕ → X,
    (∀ i, j ≤ i → i < k → dist (z i) (z (i+1)) ≤ C * Real.exp (-c * scale i)) →
      dist (z k) (z j) ≤ 2 * C * Real.exp (-c * scale j) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (expo_diff hC hc)
  filter_upwards [eventually_ge_atTop J] with j hj
  intro k hjk z hstep
  rw [dist_comm]
  exact (sum_dist z (expo C c) hjk (fun i hi hi' =>
    (hstep i hi hi').trans (hJ i (hj.trans hi)))).trans (sub_le_self _ (expo_nonneg hC c k))

/-- The terminal error in (asym), in reciprocal coordinates. -/
def terminalError (F y u : ℝ) : ℝ := y - (F + 21 / 32 * Real.log F + u)

theorem terminal_range {I : Type*} {l : Filter I} {L Y : I → ℝ}
    (hL : Tendsto L l atTop) (he : Tendsto (fun i => terminalError (L i) (Y i) u) l (𝓝 0)) :
    ∀ᶠ i in l, 1 ≤ L i ∧ L i ≤ Y i ∧ |terminalError (L i) (Y i) u| ≤ 1 := by
  have he' : ∀ᶠ i in l, |terminalError (L i) (Y i) u| < 1 :=
    he.abs.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hL.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop (2 * (|u| + 1))), he']
    with i hi hlog hi'
  refine ⟨hi,?_,hi'.le⟩
  change 2 * (|u| + 1) ≤ Real.log (L i) at hlog
  unfold terminalError at hi'
  linarith only [hlog, (abs_lt.mp hi').1, neg_le_abs u, abs_nonneg u]

/-- At the terminal point the clock and the reciprocal tuning error differ by
at most a constant times F^(-1/2). No rate is required of the tuning error. -/
theorem terminal_clock (hF : 1 ≤ F) (hy : F ≤ y) (he : |terminalError F y u| ≤ 1) :
    |couplingClock y - F - u| ≤ |terminalError F y u| + (3 + |u|) * F ^ (-(1/2) : ℝ) := by
  have hpos : 0 < F := zero_lt_one.trans_le hF
  have hy' := hpos.trans_le hy
  have hpow := Real.one_le_rpow hF (by norm_num : (0 : ℝ) ≤ 1/2)
  have hlo := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1/2))
  rw [Real.log_rpow hpos] at hlo
  have hl : y - F ≤ (3 + |u|) * F ^ (1/2 : ℝ) := by
    have hu := mul_le_mul_of_nonneg_left hpow (abs_nonneg u)
    unfold terminalError at he
    linarith only [hu, hpow, hlo, (abs_le.mp he).2, le_abs_self u]
  have hlog : Real.log y - Real.log F ≤ (3 + |u|) * F ^ (-(1/2) : ℝ) := by
    rw [← Real.log_div hy'.ne' hpos.ne', show (-(1/2) : ℝ) = 1/2 - 1 by norm_num,
      Real.rpow_sub_one hpos.ne', ← mul_div_assoc]
    refine (Real.log_le_sub_one_of_pos (div_pos hy' hpos)).trans ?_
    rw [div_sub_one hpos.ne']
    exact div_le_div_of_nonneg_right hl hpos.le
  unfold couplingClock
  have h₁ := le_abs_self (terminalError F y u)
  have h₂ := neg_le_abs (terminalError F y u)
  unfold terminalError at *
  have h₃ := Real.log_le_log hpos hy
  rw [abs_le]
  constructor <;> linarith only [hlog, h₁, h₂, h₃]

/-- Condition (critpoint) from the oscillation of Φ(y)-L on each interval.
The endpoint data need not be dyadic. -/
theorem clock_window (hC : 0 < C) (hη : 0 < η) (hsmall : η ≤ 1 / 2)
    (hF : 1 ≤ F) (hy : F ≤ y) (he : |terminalError F y u| ≤ 1)
    (hN : scale j ≤ F) (hjk : j ≤ k) {Y : ℝ} (hY : 2 ≤ Y)
    (z : ℕ → ℝ) (hz : z j = couplingClock Y - scale j) (hz' : z k = couplingClock y - F)
    (hosc : ∀ i, j ≤ i → i < k → |z i - z (i+1)| ≤ C * scale i ^ (-η)) :
    Scheme.ClockWindow u (C / (1 - 2 ^ (-η)) + (3 + |u|)) η (terminalError F y u) j Y := by
  have ht := sum_poly z hC hη hjk (fun i hi hi' => by
    rw [Real.dist_eq]
    exact hosc i hi hi')
  rw [Real.dist_eq, poly] at ht
  have hterm := terminal_clock hF hy he
  rw [← hz'] at hterm
  have hpow := (Real.rpow_le_rpow_of_exponent_le hF
    (neg_le_neg hsmall)).trans (Real.rpow_le_rpow_of_nonpos (scale_pos j) hN (neg_nonpos.mpr hη.le))
  refine ⟨hY, ?_⟩
  rw [← hz, add_mul, div_mul_eq_mul_div]
  linarith only [ht, hterm, abs_sub_le (z j) (z k) u,
    mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 3 + |u|)]

/-- The mass increment combines an interface comparison with the variation
across one strip. For the last strip `V k` can be the prescribed normalized
displacement itself, using (endmass) and (Mhold). -/
def MassSteps (C η c : ℝ) (j k : ℕ) (V : ℕ → ℝ) : Prop :=
  ∀ i, j ≤ i → i < k →
    |V i - V (i+1)| ≤ C * scale i ^ (-η) * |V (i+1)| + C * Real.exp (-c * scale i)

/-- Both directions of (pairbound)–(pairreverse), with explicit coefficients.
The terminal displacement is unrestricted. -/
theorem mass_pair (hC : 0 < C) (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ j in atTop, ∀ k ≥ j, ∀ V : ℕ → ℝ, MassSteps C η c j k V →
      |V j - V k| ≤ 2 * poly C η j * |V k| + 2 * expo C c j ∧
      |V k| ≤ (1 + 4 * poly C η j) * |V j| + 4 * expo C c j := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (expo_diff hC hc)
  filter_upwards [eventually_ge_atTop J, (poly_lim C hη).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with j hj hsmall
  intro k hjk V hs
  change poly C η j < 1 / 4 at hsmall
  let A := poly C η
  let B := expo C c
  let D := 2 * (|V k| + B j)
  have hA (i : ℕ) : 0 ≤ A i := poly_nonneg hC hη i
  have hB (i : ℕ) : 0 ≤ B i := expo_nonneg hC c i
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (hB _))
  have htop : A j ≤ 1 / 4 := hsmall.le
  have herr : |V j - V k| ≤ A j * D + B j := by
    refine Nat.decreasingInduction
      (motive := fun i _ => j ≤ i → |V i - V k| ≤ A i * D + B i)
      ?_ ?_ hjk le_rfl
    · intro i hik ih hji
      have hji' := Nat.le_succ_of_le hji
      have hu : A (i+1) ≤ 1 / 4 := (poly_anti hC hη hji').trans htop
      have hv : B (i+1) ≤ B j := expo_anti hC hc hji'
      have hvi : |V (i+1)| ≤ D := by
        have h1 := (abs_sub_abs_le_abs_sub _ _).trans (ih hji')
        have h2 := mul_le_mul_of_nonneg_right hu hD
        unfold D at *
        linarith only [h1, h2, hv, hB j, abs_nonneg (V k)]
      have hmul := mul_le_mul_of_nonneg_left hvi
        (mul_nonneg hC.le (Real.rpow_nonneg (scale_pos i).le (-η)))
      have ht := (hs i hji hik).trans (add_le_add hmul (hJ i (hj.trans hji)))
      rw [← poly_diff C hη] at ht
      change |V i - V (i+1)| ≤ (A i - A (i+1)) * D + (B i - B (i+1)) at ht
      linarith only [abs_sub_le (V i) (V (i+1)) (V k), ht, ih hji']
    · intro _
      rw [sub_self, abs_zero]
      exact add_nonneg (mul_nonneg (hA k) hD) (hB k)
  have hf : |V j - V k| ≤ 2 * A j * |V k| + 2 * B j := by
    unfold D at herr
    linarith only [herr, mul_le_mul_of_nonneg_right htop (hB j), hB j]
  refine ⟨hf, ?_⟩
  change |V k| ≤ (1 + 4 * A j) * |V j| + 4 * B j
  rcases le_total |V k| |V j| with h | h
  · linarith only [h, mul_nonneg (hA j) (abs_nonneg (V j)), hB j]
  · have h1 := abs_sub_abs_le_abs_sub (V k) (V j)
    rw [abs_sub_comm] at h1
    linarith only [hf, h1, mul_le_mul_of_nonneg_right htop (sub_nonneg.mpr h)]

/-- A fixed power dominates the additive error, without a restriction on η. -/
theorem expo_le_pow (C η : ℝ) (hc : 0 < c) :
    ∀ᶠ j in atTop, expo C c j ≤ scale j ^ (-η) := by
  have hl : Tendsto (fun j => scale j ^ η * expo C c j) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero η c hc).comp
      scale_tendsto).const_mul (2 * C)
    rw [mul_zero] at hh
    refine hh.congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_apply, expo]
    ring
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with j hj
  rw [Real.rpow_neg (scale_pos j).le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos (scale_pos j) _),
    mul_comm]
  exact le_of_lt hj

/-- Uniform displacement bound (critshift). The last comparison can go
directly to the normalized input by taking `V k = m`. -/
theorem critshift (hC : 0 < C) (hη : 0 < η) (hc : 0 < c) (R : ℝ) :
    ∀ᶠ j in atTop, ∀ k ≥ j, ∀ V : ℕ → ℝ, MassSteps C η c j k V → |V k| ≤ R →
      |V j - V k| ≤ (2 * C / (1 - 2 ^ (-η)) * R + 2) * scale j ^ (-η) := by
  filter_upwards [mass_pair hC hη hc, expo_le_pow C η hc] with j hj he
  intro k hjk V hs hR
  have hm := mul_le_mul_of_nonneg_left hR
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (poly_nonneg hC hη j))
  refine (hj k hjk V hs).1.trans ?_
  calc
    _ ≤ 2 * poly C η j * R + 2 * scale j ^ (-η) := add_le_add hm
      (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = _ := by unfold poly; ring

end Critical.Paths
