import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Exact resolvent expansion at the final scale

The identities here implement the expansion labelled `termexact` in §9.3
of PAM4D Fixed Mass v9. They take the inverse factors as arguments so the
algebra applies to bounded-operator representatives on the good event.
-/

namespace FixedMass

section Ring

variable {𝔄 : Type*} [Ring 𝔄]

private theorem solve_sandwich {x y a b left right : 𝔄}
    (hl : left * a = 1) (hr : b * right = 1)
    (h : a * x * b = y) : x = left * y * right := by
  rw [← h]
  calc
    x = (left * a) * x * (b * right) := by rw [hl, hr, one_mul, mul_one]
    _ = _ := by noncomm_ring

/-- Take (W=(1-BRB)^{-1}). The right factor of the modified inverse is
(1+BWBR=(1-B^2R)^{-1}). -/
theorem woodbury_right_factor {R B W : 𝔄}
    (hleft : W * (1 - B * R * B) = 1)
    (hright : (1 - B * R * B) * W = 1) :
    (1 + B * W * B * R) * (1 - B * B * R) = 1 ∧
      (1 - B * B * R) * (1 + B * W * B * R) = 1 := by
  constructor
  · calc
      _ = 1 - B * B * R + B * (W * (1 - B * R * B)) * B * R := by
        noncomm_ring
      _ = 1 := by rw [hleft, mul_one, sub_add_cancel]
  · calc
      _ = 1 - B * B * R + B * ((1 - B * R * B) * W) * B * R := by
        noncomm_ring
      _ = 1 := by rw [hright, mul_one, sub_add_cancel]

/-- The first- and second-order terms of the exact modified inverse. The
free inverse `G` is expressed using the two free factors, and `R - K` is
the definition of the effective potential `V` in the manuscript. -/
theorem terminal_resolvent_expansion
    {R K G V B W leftK rightK : 𝔄}
    (hleftK : leftK * (1 - K * B * B) = 1)
    (hrightK : (1 - B * B * K) * rightK = 1)
    (hfreeLeft : (1 - K * B * B) * G = K)
    (hfreeRight : G * (1 - B * B * K) = K)
    (hWleft : W * (1 - B * R * B) = 1)
    (hWright : (1 - B * R * B) * W = 1)
    (hV : R - K = K * V * K) :
    (R + R * B * W * B * R) - G =
      G * V * G + G * V * K * B * W * B * K * V * G := by
  let rightR := 1 + B * W * B * R
  obtain ⟨hleftR, hrightR⟩ := woodbury_right_factor hWleft hWright
  change rightR * (1 - B * B * R) = 1 at hleftR
  change (1 - B * B * R) * rightR = 1 at hrightR
  have hfreeLeft' : leftK * K = G := by
    rw [← hfreeLeft, ← mul_assoc, hleftK, one_mul]
  have hfreeRight' : K * rightK = G := by
    rw [← hfreeRight, mul_assoc, hrightK, mul_one]
  have hpush : rightR * (B * B) = B * W * B := by
    have h : (1 - B * B * R) * (B * W * B) = B * B := by
      calc
        _ = B * ((1 - B * R * B) * W) * B := by noncomm_ring
        _ = _ := by rw [hWright, mul_one]
    rw [← h, ← mul_assoc, hleftR, one_mul]
  have hdiff : R * rightR - G = leftK * (R - K) * rightR := by
    apply solve_sandwich hleftK hrightR
    calc
      _ = (1 - K * B * B) * (R * (rightR * (1 - B * B * R))) -
          ((1 - K * B * B) * G) * (1 - B * B * R) := by noncomm_ring
      _ = (1 - K * B * B) * R - K * (1 - B * B * R) := by
        rw [hleftR, mul_one, hfreeLeft]
      _ = R - K := by noncomm_ring
  have hinvDiff : rightR - rightK = rightR * (B * B * (R - K)) * rightK := by
    calc
      _ = rightR * ((1 - B * B * K) * rightK) -
          (rightR * (1 - B * B * R)) * rightK := by
        rw [hrightK, hleftR, one_mul, mul_one]
      _ = _ := by noncomm_ring
  have hinv : rightR = rightK + (B * W * B) * (R - K) * rightK := by
    calc
      rightR = rightK + (rightR - rightK) := by noncomm_ring
      _ = rightK + rightR * (B * B * (R - K)) * rightK := by rw [hinvDiff]
      _ = rightK + (rightR * (B * B)) * (R - K) * rightK := by noncomm_ring
      _ = _ := by rw [hpush]
  calc
    _ = R * rightR - G := by dsimp [rightR]; noncomm_ring
    _ = leftK * (R - K) * rightR := hdiff
    _ = leftK * (K * V * K) * (rightK + (B * W * B) * (K * V * K) * rightK) := by
      rw [hinv, hV]
    _ = (leftK * K) * V * (K * rightK) +
        (leftK * K) * V * K * B * W * B * K * V * (K * rightK) := by noncomm_ring
    _ = _ := by rw [hfreeLeft', hfreeRight']

end Ring

/-- After compression the two outside factors have size (O(r^{-1}z_0)),
and the middle inverse has size (O(r^{-2})). -/
theorem compressed_remainder_norm_le {𝔄 : Type*} [NormedRing 𝔄]
    {left middle right : 𝔄} {r z g C₁ C₂ C₃ : ℝ} (hg : 0 < g)
    (hl : ‖left‖ ≤ C₁ * r⁻¹ * z)
    (hm : ‖middle‖ ≤ C₂ * r⁻¹ ^ 2)
    (hr : ‖right‖ ≤ C₃ * r⁻¹ * z) :
    ‖left * middle * right‖ / g ≤
      (C₁ * C₂ * C₃) * (r⁻¹ ^ 4 * z ^ 2 / g) := by
  have hlm := (norm_mul_le left middle).trans
    (mul_le_mul hl hm (norm_nonneg middle) ((norm_nonneg left).trans hl))
  have h := (norm_mul_le (left * middle) right).trans
    (mul_le_mul hlm hr (norm_nonneg right) ((norm_nonneg (left * middle)).trans hlm))
  calc
    _ ≤ (C₁ * r⁻¹ * z * (C₂ * r⁻¹ ^ 2) * (C₃ * r⁻¹ * z)) / g :=
      div_le_div_of_nonneg_right h hg.le
    _ = _ := by ring

open Filter Asymptotics
open scoped Topology

/-- Substituting (r_f=L^{-1/16}), (g=lambda L^{-1/2}), and
(z_0=g(1+log L)^k) into the normalized quadratic bound. -/
theorem terminal_remainder_scale_eq {L lam : ℝ} (hL : 0 < L) (hlam : lam ≠ 0) (k : ℕ) :
    let r := L ^ (-1 / 16 : ℝ)
    let g := lam * L ^ (-1 / 2 : ℝ)
    let z := g * (1 + Real.log L) ^ k
    r⁻¹ ^ 4 * z ^ 2 / g = lam * (L ^ (-1 / 4 : ℝ) * (1 + Real.log L) ^ (2 * k)) := by
  have hg : lam * L ^ (-1 / 2 : ℝ) ≠ 0 :=
    mul_ne_zero hlam (Real.rpow_pos_of_pos hL _).ne'
  have inverseRadius : (L ^ (-1 / 16 : ℝ))⁻¹ ^ (4 : ℕ) = L ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_neg hL.le, ← Real.rpow_mul_natCast hL.le]
    congr 1
    norm_num
  dsimp only
  rw [inverseRadius]
  calc
    _ = lam * ((L ^ (1 / 4 : ℝ) * L ^ (-1 / 2 : ℝ)) * ((1 + Real.log L) ^ k) ^ 2) := by
      field_simp [hg]
      ring
    _ = _ := by
      rw [← Real.rpow_add hL, ← pow_mul, mul_comm k 2]
      norm_num

/-- Any fixed logarithmic power is absorbed by the final-scale decay
of (L^{-1/4}). -/
theorem tendsto_terminal_log_rate (n : ℕ) :
    Tendsto (fun L : ℝ => L ^ (-1 / 4 : ℝ) * (1 + Real.log L) ^ n) atTop (𝓝 0) := by
  have hlog :
      (fun L : ℝ => Real.log L ^ n) =o[atTop] (fun L => L ^ (1 / 4 : ℝ)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (n : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
  have hplus : (fun L : ℝ => (1 + Real.log L) ^ n) =O[atTop] (fun L => Real.log L ^ n) := by
    apply IsBigO.of_bound ((2 : ℝ) ^ n)
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with L hL
    have hlog_nonneg : 0 ≤ Real.log L := zero_le_one.trans hL
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  refine (hplus.trans_isLittleO hlog).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hL, div_eq_mul_inv, mul_comm]

/-- The remainder scale in (termexact) tends to zero as (L) grows. -/
theorem tendsto_terminal_remainder_scale {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    Tendsto (fun L : ℝ =>
      let r := L ^ (-1 / 16 : ℝ)
      let g := lam * L ^ (-1 / 2 : ℝ)
      let z := g * (1 + Real.log L) ^ k
      r⁻¹ ^ 4 * z ^ 2 / g) atTop (𝓝 0) := by
  have hscaled :
      Tendsto (fun L : ℝ => lam * (L ^ (-1 / 4 : ℝ) * (1 + Real.log L) ^ (2 * k)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_terminal_log_rate (2 * k))
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (terminal_remainder_scale_eq hL hlam k).symm

end FixedMass
