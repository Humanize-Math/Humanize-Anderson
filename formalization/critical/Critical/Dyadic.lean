import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dyadic comparison after taking limits at each fixed cutoff

The index is the dyadic exponent.  For the matrix component it suffices to
take the norm of the matrix difference, using the reverse triangle inequality
on the increment.  The law distance can include both shadowing errors by
decreasing the common exponential rate.
-/

noncomputable section
namespace Critical
open Filter Topology

/-- Dyadic cutoff, as a real number. -/
def scale (j : ℕ) : ℝ := 2 ^ j

/-- Weighted difference of the coupling and kinetic coordinates. -/
def weighted (Y G : ℕ → ℝ) (j : ℕ) := |Y j| + scale j * |G j|

/-- Limiting estimates of §3. Only strict threshold comparisons are needed.
The error exponents need not be ordered, in particular `ρ` may be below 1/4. -/
structure DyadicComparison (Y G V : ℕ → ℝ) (d : ℝ) : Prop where
  coupling : Tendsto Y atTop (𝓝 0)
  kinetic : Tendsto G atTop (𝓝 0)
  estimates : ∃ C η ρ κ c : ℝ, 0 < C ∧ 0 < η ∧ 0 < ρ ∧ 0 < κ ∧ 0 < c ∧
    ∀ᶠ j in atTop,
      weighted Y G j ≤ C ∧
      |Y (j+1) - Y j| + scale j * |G (j+1) - G j| ≤
        C * (scale j) ^ (-η) * (weighted Y G j + weighted Y G (j+1)) +
          C * Real.exp (-4 * κ * scale j) ∧
      (weighted Y G (j+1) < Real.exp (-2 * κ * scale j) →
        |V j - V (j+1)| ≤ C * (scale j) ^ (-ρ) * |V (j+1)| +
          C * Real.exp (-c * scale j)) ∧
      (weighted Y G j < Real.exp (-κ * scale j) →
        d ≤ C * Real.exp (-c * scale j) + C * (scale j) ^ (1 / 4 : ℝ) * |V j|)

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_tendsto : Tendsto scale atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)

theorem scale_succ (j : ℕ) : scale (j+1) = scale j * 2 := pow_succ _ _

theorem scale_mono : Monotone scale :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

theorem scale_exp_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun j => Real.exp (-a * scale j)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_zero, one_mul] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha).comp scale_tendsto

namespace Dyadic

/-- The exact tail of the summable polynomial errors on the dyadic grid. -/
def poly (C a : ℝ) (j : ℕ) : ℝ := C * scale j ^ (-a) / (1 - 2 ^ (-a))

/-- An upper bound for the tail of the exponential errors. -/
def expo (C b : ℝ) (j : ℕ) : ℝ := 2 * C * Real.exp (-b * scale j)

variable {C a b : ℝ}

theorem poly_nonneg (hC : 0 < C) (ha : 0 < a) (j : ℕ) : 0 ≤ poly C a j := by
  have hp := scale_pos j
  exact div_nonneg (by positivity)
    (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ha)).le)

theorem poly_lim (C : ℝ) (ha : 0 < a) : Tendsto (poly C a) atTop (𝓝 0) := by
  simpa only [Function.comp_def, poly, mul_zero, zero_div] using
    (((tendsto_rpow_neg_atTop ha).comp scale_tendsto).const_mul C).div_const (1 - 2 ^ (-a))

theorem poly_diff (C : ℝ) (ha : 0 < a) (j : ℕ) :
    poly C a j - poly C a (j+1) = C * scale j ^ (-a) := by
  have h : 0 < (1 : ℝ) - 2 ^ (-a) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr ha))
  unfold poly
  rw [scale_succ, Real.mul_rpow (scale_pos j).le (by norm_num), ← sub_div, div_eq_iff h.ne']
  ring

theorem poly_anti (hC : 0 < C) (ha : 0 < a) : Antitone (poly C a) := by
  apply antitone_nat_of_succ_le
  intro j
  apply sub_nonneg.mp
  rw [poly_diff C ha]
  have := scale_pos j
  positivity

theorem expo_nonneg (hC : 0 < C) (b : ℝ) (j : ℕ) : 0 ≤ expo C b j := by
  unfold expo
  positivity

theorem expo_anti (hC : 0 < C) (hb : 0 < b) : Antitone (expo C b) := by
  intro i j h
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 * C)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (scale_mono h) (by linarith))

theorem expo_diff (hC : 0 < C) (hb : 0 < b) :
    ∀ᶠ j in atTop, C * Real.exp (-b * scale j) ≤ expo C b j - expo C b (j+1) := by
  filter_upwards [(scale_exp_tendsto hb).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with j hj
  unfold expo
  rw [scale_succ, show -b * (scale j * 2) = -b * scale j + -b * scale j by ring, Real.exp_add]
  change Real.exp (-b * scale j) < 1 / 2 at hj
  nlinarith only [mul_le_mul_of_nonneg_left hj.le
    (show 0 ≤ C * Real.exp (-b * scale j) by positivity)]

/-- Sum a backwards estimate from infinity, freezing the kinetic weight at
the initial index `i`. For the mass equation the frozen quantity is just `|V|`.
We take the supremum only over the tail on which the estimates hold. -/
private theorem absorb {W : ℕ → ℝ} (R : ℕ → ℕ → ℝ)
    (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hW : ∀ j, 0 ≤ W j) (hdiag : ∀ i, R i i = W i)
    (hlim : ∀ i, Tendsto (R i) atTop (𝓝 0))
    (hbd : ∃ K : ℝ, ∀ᶠ j in atTop, W j ≤ K)
    (hstep : ∀ᶠ j in atTop, ∀ i ≤ j, R i j - R i (j+1) ≤
      C * scale j ^ (-a) * (W j + W (j+1)) + C * Real.exp (-b * scale j)) :
    ∀ᶠ J in atTop, ∀ i ≥ J, W i ≤ 4 * C * Real.exp (-b * scale J) := by
  obtain ⟨K, hK⟩ := hbd
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hK.and (hstep.and (expo_diff hC hb)))
  filter_upwards [eventually_ge_atTop n,
    (poly_lim C ha).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with J hJ hsmall
  change poly C a J < 1 / 4 at hsmall
  let S := W '' (Set.Ici J)
  have hS : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact (hn i (le_trans hJ hi)).1
  have hle (i : ℕ) (hi : J ≤ i) : W i ≤ sSup S := le_csSup hS ⟨i, hi, rfl⟩
  have hs : 0 ≤ sSup S := (hW J).trans (hle J le_rfl)
  have hsup : sSup S ≤ sSup S / 2 + expo C b J := by
    apply csSup_le (show S.Nonempty from ⟨_, J, Set.mem_Ici.mpr le_rfl, rfl⟩)
    rintro _ ⟨i, hi, rfl⟩
    change J ≤ i at hi
    let T := fun k => poly C a k * (2 * sSup S) + expo C b k
    have htel (k : ℕ) (hk : i ≤ k) : R i i - R i k ≤ T i - T k := by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hJk := hi.trans hk
        have h := (hn k (hJ.trans hJk)).2
        have hxy : W k + W (k+1) ≤ 2 * sSup S := by
          linarith only [hle k hJk, hle (k+1) (Nat.le_succ_of_le hJk)]
        have hc : 0 ≤ C * scale k ^ (-a) :=
          mul_nonneg hC.le (Real.rpow_nonneg (scale_pos k).le _)
        have hdiff := (h.1 i hk).trans (add_le_add
          (mul_le_mul_of_nonneg_left hxy hc) h.2)
        rw [← poly_diff C ha] at hdiff
        unfold T at *
        linarith only [ih, hdiff]
    have hTi : T i ≤ sSup S / 2 + expo C b J := by
      have hu := mul_le_mul_of_nonneg_right
        (((poly_anti hC ha) hi).trans hsmall.le) (by positivity : 0 ≤ 2 * sSup S)
      unfold T
      linarith only [hu, expo_anti hC hb hi]
    rw [← hdiag i]
    have hl := (tendsto_const_nhds (x := R i i)).sub (hlim i)
    rw [sub_zero] at hl
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop i] with k hk
    have hTk : 0 ≤ T k := add_nonneg
      (mul_nonneg (poly_nonneg hC ha k) (by positivity)) (expo_nonneg hC b k)
    exact (htel k hk).trans ((sub_le_self _ hTk).trans hTi)
  intro i hi
  unfold expo at hsup
  linarith only [hsup, hle i hi]

variable {Y G V : ℕ → ℝ} {κ : ℝ}

/-- Equation (fastlim). The estimate is uniform over all later indices. -/
theorem fast {C η : ℝ} (hC : 0 < C) (hη : 0 < η) (hκ : 0 < κ)
    (hY : Tendsto Y atTop (𝓝 0)) (hG : Tendsto G atTop (𝓝 0))
    (hbd : ∃ K : ℝ, ∀ᶠ j in atTop, weighted Y G j ≤ K)
    (hstep : ∀ᶠ j in atTop, |Y (j+1) - Y j| + scale j * |G (j+1) - G j| ≤
      C * scale j ^ (-η) * (weighted Y G j + weighted Y G (j+1)) +
        C * Real.exp (-4 * κ * scale j)) :
    ∀ᶠ J in atTop, ∀ i ≥ J, weighted Y G i ≤ 4 * C * Real.exp (-4 * κ * scale J) := by
  simp_rw [neg_mul 4 κ] at hstep ⊢
  refine absorb (W := weighted Y G) (fun i j => |Y j| + scale i * |G j|) hC hη
    (show 0 < 4 * κ by positivity) (fun j =>
      add_nonneg (abs_nonneg _) (mul_nonneg (scale_pos j).le (abs_nonneg _)))
      (fun _ => rfl) (fun i => by
        simpa only [abs_zero, mul_zero, add_zero] using hY.abs.add (hG.abs.const_mul (scale i))) hbd ?_
  · filter_upwards [hstep] with j hj
    intro i hi
    apply le_trans _ hj
    have h1 := abs_sub_abs_le_abs_sub (Y j) (Y (j+1))
    have h2 := abs_sub_abs_le_abs_sub (G j) (G (j+1))
    rw [abs_sub_comm (Y j)] at h1
    rw [abs_sub_comm (G j)] at h2
    have h3 := (mul_le_mul_of_nonneg_left h2 (scale_pos i).le).trans
      (mul_le_mul_of_nonneg_right (scale_mono hi) (abs_nonneg _))
    linarith only [h1, h3]

theorem strict_threshold {C : ℝ} (hκ : 0 < κ)
    (hfast : ∀ᶠ J in atTop, ∀ i ≥ J, weighted Y G i ≤ 4 * C * Real.exp (-4 * κ * scale J)) :
    ∀ᶠ j in atTop, weighted Y G j < Real.exp (-κ * scale j) ∧
      weighted Y G (j+1) < Real.exp (-2 * κ * scale j) := by
  have hl : Tendsto (fun j => 4 * C * Real.exp (-(3 * κ) * scale j)) atTop (𝓝 0) := by
    simpa using (scale_exp_tendsto (show 0 < 3 * κ by positivity)).const_mul (4 * C)
  have ht : ∀ᶠ j in atTop, weighted Y G j < Real.exp (-κ * scale j) := by
    filter_upwards [hfast, hl.eventually (gt_mem_nhds zero_lt_one)] with j hj h
    refine (hj _ le_rfl).trans_lt ?_
    rw [show -4 * κ * scale j = -(3 * κ) * scale j + -κ * scale j by ring,
      Real.exp_add, ← mul_assoc]
    exact mul_lt_of_lt_one_left (Real.exp_pos _) h
  filter_upwards [ht, (tendsto_add_atTop_nat 1).eventually ht] with j hj hj'
  refine ⟨hj, ?_⟩
  rw [show -2 * κ * scale j = -κ * scale (j+1) by rw [scale_succ]; ring]
  exact hj'

/-- The factor on the error multiplies the *next* displacement. A bound for
`|V j| + D A j + B j`, where `A,B` bound the two tails, propagates forward
once `A` is small. This avoids inferring boundedness from the a priori
estimates for individual paths at moving cutoffs. -/
theorem mass_limit (hC : 0 < C) (ha : 0 < a) (hb : 0 < b)
    (hstep : ∀ᶠ j in atTop, |V j - V (j+1)| ≤
      C * scale j ^ (-a) * |V (j+1)| + C * Real.exp (-b * scale j)) :
    ∃ v, Tendsto V atTop (𝓝 v) ∧
      (v = 0 → ∀ᶠ J in atTop, ∀ i ≥ J, |V i| ≤ 4 * C * Real.exp (-b * scale J)) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((hstep.and (expo_diff hC hb)).and
      ((poly_lim C ha).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  let A := poly C a
  let B := expo C b
  let D := 2 * (|V n| + B n)
  have hp (j : ℕ) : 0 ≤ A j := poly_nonneg hC ha j
  have hq (j : ℕ) : 0 ≤ B j := expo_nonneg hC b j
  have hd : 0 ≤ D := mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (hq _))
  have hs (j : ℕ) (hj : n ≤ j) :
      |V j - V (j+1)| ≤ (A j - A (j+1)) * |V (j+1)| + (B j - B (j+1)) := by
    have h := (hn j hj).1
    unfold A
    rw [poly_diff C ha]
    exact h.1.trans (add_le_add le_rfl h.2)
  have hh (j : ℕ) (hj : n ≤ j) : |V j| + D * A j + B j ≤ D := by
    induction j, hj using Nat.le_induction with
    | base =>
      have hA : A n < 1 / 2 := (hn n le_rfl).2
      have h := mul_le_mul_of_nonneg_left hA.le hd
      unfold D at h ⊢
      linarith only [h]
    | succ j hj ih =>
      have h := abs_sub_abs_le_abs_sub (V (j+1)) (V j)
      rw [abs_sub_comm] at h
      have h1 := h.trans (hs j hj)
      have hsml : A j < 1 / 2 := (hn j hj).2
      have h2 : |V (j+1)| ≤ D := by
        by_contra! hbad
        have h3 := mul_pos (sub_pos.mpr hbad)
          (show 0 < 1 - A j + A (j+1) by linarith only [hp (j+1), hsml])
        have h4 := mul_nonneg hd (hp (j+1))
        linarith only [h3, h4, hq (j+1), h1, ih]
      have h3 := mul_le_mul_of_nonneg_left h2
        (sub_nonneg.mpr (poly_anti hC ha (Nat.le_succ j)))
      change (A j - A (j+1)) * |V (j+1)| ≤ (A j - A (j+1)) * D at h3
      linarith only [ih, h1, h3]
  have hbd (j : ℕ) (hj : n ≤ j) : |V j| ≤ D := by
    linarith only [hh j hj, mul_nonneg hd (hp j), hq j]
  let T := fun j => D * A j + B j
  have ht (i j : ℕ) (hi : n ≤ i) (hij : i ≤ j) : |V i - V j| ≤ T i - T j := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hj := hi.trans hij
      have h := (hs j hj).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hbd (j+1) (Nat.le_succ_of_le hj))
          (show 0 ≤ A j - A (j+1) from sub_nonneg.mpr (poly_anti hC ha (Nat.le_succ j)))) le_rfl)
      unfold T at *
      linarith only [ih, h, abs_sub_le (V i) (V j) (V (j+1))]
  have hT : Tendsto T atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using
      ((poly_lim C ha).const_mul D).add ((scale_exp_tendsto hb).const_mul (2 * C))
  have hc : CauchySeq V := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨i, hi, hi'⟩ := ((eventually_ge_atTop n).and (hT.eventually (gt_mem_nhds hε))).exists
    refine ⟨i, fun j hj => ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact (ht i j hi hj).trans_lt ((sub_le_self _
      (show 0 ≤ T j from add_nonneg (mul_nonneg hd (hp j)) (hq j))).trans_lt hi')
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, hv, ?_⟩
  rintro rfl
  refine absorb (fun _ j => |V j|) hC ha hb (fun _ => abs_nonneg _) (fun _ => rfl)
    (fun _ => by simpa using hv.abs) ⟨D, eventually_atTop.mpr ⟨n, hbd⟩⟩ ?_
  filter_upwards [hstep] with j hj
  intro i hi
  refine ((abs_sub_abs_le_abs_sub _ _).trans hj).trans ?_
  have hmul := mul_nonneg hC.le (Real.rpow_nonneg (scale_pos j).le (-a))
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hmul) le_rfl

/-- Multiplication by any fixed polynomial is harmless after absorption. -/
theorem law_zero {d : ℝ} (hC : 0 < C) (hb : 0 < b) (p : ℝ)
    (hV : ∀ᶠ j in atTop, |V j| ≤ 4 * C * Real.exp (-b * scale j))
    (hlaw : ∀ᶠ j in atTop, d ≤
      C * Real.exp (-b * scale j) + C * scale j ^ p * |V j|) : d ≤ 0 := by
  have ht := ((scale_exp_tendsto hb).const_mul C).add
    (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb).comp scale_tendsto).const_mul
      (C * (4 * C)))
  rw [mul_zero, mul_zero, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [hV, hlaw] with j hj hj'
  simp only [Function.comp_apply]
  refine hj'.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ C * scale j ^ p * (4 * C * Real.exp (-b * scale j)) :=
      mul_le_mul_of_nonneg_left hj (mul_nonneg hC.le (Real.rpow_nonneg (scale_pos j).le _))
    _ = _ := by ring

end Dyadic

/-- §3, comparison of limiting data. The limiting mass displacement exists.
If it vanishes, the law distance is zero (for any nonnegative distance). -/
theorem DyadicComparison.compare {Y G V : ℕ → ℝ} {d : ℝ}
    (h : DyadicComparison Y G V d) :
    ∃ v : ℝ, Tendsto V atTop (𝓝 v) ∧ (v = 0 → d ≤ 0) := by
  obtain ⟨C, η, ρ, κ, c, hC, hη, hρ, hκ, hc, hsteps⟩ := h.estimates
  have hfast := Dyadic.fast hC hη hκ h.coupling h.kinetic
    ⟨C, hsteps.mono fun _ hj => hj.1⟩ (hsteps.mono fun _ hj => hj.2.1)
  have ht := Dyadic.strict_threshold hκ hfast
  obtain ⟨v, hv, he⟩ := Dyadic.mass_limit (V := V) hC hρ hc
    ((hsteps.and ht).mono fun _ hj => hj.1.2.2.1 hj.2.2)
  refine ⟨v, hv, fun hz => Dyadic.law_zero (V := V) hC hc (1 / 4) ?_ ?_⟩
  · exact (he hz).mono fun j hj => hj j le_rfl
  · exact (hsteps.and ht).mono fun _ hj => hj.1.2.2.2 hj.2.1

end Critical
