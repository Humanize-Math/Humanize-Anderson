import PAM4D.NoiseChaining
import Mathlib.Algebra.Order.Floor.Semiring

/-! Geometric concentration on the actual four-dimensional spatial cells. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

def noiseCell4 (x : Coordinates 4) (d : ℝ) : Set (Coordinates 4) :=
  Set.pi Set.univ (fun i => Ico (x i) (x i + d))

private abbrev NoiseCellGrid (n : ℕ) := Fin 4 → Fin (4 ^ n)

private def noiseCellNet4 (x : Coordinates 4) (d : ℝ) (n : ℕ)
    (k : NoiseCellGrid n) : Coordinates 4 := fun i => x i + (d / (4 : ℝ) ^ n) * (k i : ℕ)

private theorem noiseCellNet4_cover {x : Coordinates 4} {d : ℝ} (hd : 0 < d) (n : ℕ)
    (z : Coordinates 4) (hz : z ∈ noiseCell4 x d) :
    ∃ k : NoiseCellGrid n, dist z (noiseCellNet4 x d n k) < (2 * d) * ((1 : ℝ) / 4) ^ n := by
  let r := d / (4 : ℝ) ^ n
  have hr : 0 < r := by dsimp [r]; positivity
  have hu (j : Fin 4) : z j - x j ∈ Ico (0 : ℝ) d := by
    have h := (mem_pi.mp hz) j (mem_univ j)
    exact ⟨sub_nonneg.mpr h.1, sub_lt_iff_lt_add'.mpr h.2⟩
  have hr4 : r * (4 : ℝ) ^ n = d := by dsimp [r]; field_simp
  have hratio (j : Fin 4) : (z j - x j) / r < (4 : ℝ) ^ n :=
    (div_lt_iff₀ hr).mpr (by rw [mul_comm, hr4]; exact (hu j).2)
  let k (j : Fin 4) : Fin (4 ^ n) := ⟨⌊(z j - x j) / r⌋₊,
    Nat.floor_lt (div_nonneg (hu j).1 hr.le) |>.mpr (by exact_mod_cast hratio j)⟩
  have hCoord (j : Fin 4) : |z j - noiseCellNet4 x d n k j| ≤ r := by
    have hLo := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (hu j).1 hr.le))
    have hHi := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((z j - x j) / r))
    change |z j - (x j + r * (⌊(z j - x j) / r⌋₊ : ℝ))| ≤ r
    rw [abs_le]
    constructor <;> nlinarith
  have hNorm : dist z (noiseCellNet4 x d n k) ≤ r := by
    rw [dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hr.le).mpr hCoord
  have he : (2 * d) * ((1 : ℝ) / 4) ^ n = 2 * r := by
    dsimp [r]
    rw [one_div, inv_pow, ← div_eq_mul_inv, mul_div_assoc]
  exact ⟨k, hNorm.trans_lt (he ▸ (by linarith : r < 2 * r))⟩

/-- Every sample of a genuine continuous white-noise version has Gaussian
supremum tails on each physical cell, at the single-test and increment scale. -/
theorem WhiteNoiseLaw.noiseCell4_abs_gaussian_tail
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {ρ : Measure E} {P : Measure Ω}
    (W : WhiteNoiseLaw ρ P) (test : Coordinates 4 → Lp ℝ 2 ρ) (ξ : Coordinates 4 → Ω → ℝ)
    (hξ : ∀ x, ξ x =ᵐ[P] W.evaluate (test x)) (hCont : ∀ ω, Continuous (fun x => ξ x ω))
    {d S u : ℝ} (hd : 0 < d) (hS : 0 < S) (hu : 1 ≤ u)
    (hBase : ∀ z, ‖test z‖ ≤ S)
    (hLip : ∀ z w, dist z w < 3 * d → ‖test z - test w‖ ≤ (S / (3 * d)) * dist z w)
    (x : Coordinates 4) :
    P {ω | ∃ z ∈ noiseCell4 x d, 66 * S * u < |ξ z ω|} ≤ ENNReal.ofReal (1026 * Real.exp (-(u ^ 2))) := by
  refine W.continuous_cell_abs_gaussian_tail (noiseCell4 x d) test ξ hξ hCont hS
    (show 0 < 2 * d by positivity) hu (noiseCellNet4 x d) (noiseCellNet4_cover hd) ?_ (fun _ => hBase _) ?_
  · intro n
    change Fintype.card (Fin 4 → Fin (4 ^ n)) ≤ _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_mul, mul_comm n 4, Nat.pow_mul]
  · intro n i j hij
    have hP : ((1 / 4 : ℝ) ^ n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hr : (2 * d) * ((1 / 4 : ℝ) ^ n) + (2 * d) * ((1 / 4 : ℝ) ^ (n + 1)) ≤
        3 * d * ((1 / 4 : ℝ) ^ n) := by
      rw [pow_succ]
      nlinarith [mul_nonneg hd.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n)]
    have hdist : dist (noiseCellNet4 x d n i) (noiseCellNet4 x d (n + 1) j) < 3 * d * (1 / 4 : ℝ) ^ n :=
      hij.trans_le hr
    refine (hLip _ _ (hdist.trans_le (mul_le_of_le_one_right (by positivity) hP))).trans ?_
    exact (mul_le_mul_of_nonneg_left hdist.le (by positivity)).trans_eq (by field_simp)

/-- The lattice-indexed physical cubes cover all of Euclidean space. -/
theorem exists_mem_noiseCell4 {d : ℝ} (hd : 0 < d) (x : Coordinates 4) :
    ∃ k : Grid 4, x ∈ noiseCell4 (gridPoint d k) d := by
  let k (i : Fin 4) := ⌊x i / d⌋
  refine ⟨k, mem_pi.mpr fun i _ => ?_⟩
  change d * (⌊x i / d⌋ : ℝ) ≤ x i ∧ x i < d * (⌊x i / d⌋ : ℝ) + d
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hd).mp (Int.floor_le _)
  · have h := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x i / d))
    linarith

/-- Every point of the positive fundamental cell lies in a member of
the finite physical cover. -/
theorem exists_mem_noiseCell4_period {d L : ℝ} (hd : 0 < d) (hL : 0 < L)
    (x : Coordinates 4) (hx : x ∈ periodCell L) :
    ∃ k : Fin 4 → Fin ⌈L / d⌉₊, x ∈ noiseCell4 (fun i => d * (k i : ℕ)) d := by
  rw [periodCell_eq_pi hL] at hx
  have hc (i : Fin 4) : x i ∈ Ico (0 : ℝ) L := mem_pi.mp hx i (mem_univ i)
  have hlt (i : Fin 4) : x i / d < ⌈L / d⌉₊ :=
    ((div_lt_div_iff_of_pos_right hd).mpr (hc i).2).trans_le (Nat.le_ceil _)
  let k (i : Fin 4) : Fin ⌈L / d⌉₊ := ⟨⌊x i / d⌋₊, (Nat.floor_lt (div_nonneg (hc i).1 hd.le)).mpr (hlt i)⟩
  refine ⟨k, mem_pi.mpr fun i _ => ?_⟩
  change d * (⌊x i / d⌋₊ : ℝ) ≤ x i ∧ x i < d * (⌊x i / d⌋₊ : ℝ) + d
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hc i).1 hd.le))
  · have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x i / d))
    linarith

end PAM4D
