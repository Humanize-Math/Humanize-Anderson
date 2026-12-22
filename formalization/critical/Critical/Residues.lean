import Critical.Decay

/-! The half-power estimate in §1.2 from the spectral resolution after
smoothing. The input is a vector-valued series, with no fractional-moment
or probability bound on the inverse. -/
noncomputable section
open PAM4D FixedMass MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal FixedMass
namespace Critical
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem series_bound {x : ℕ → Fourier} {a : ℕ → ℝ} {y : Fourier}
    (hx : HasSum x y) (ha : Summable a) (hn : ∀ j, 0 ≤ a j)
    (hb : ∀ j, ‖x j‖ ≤ a j ^ 2) : ‖y‖ ≤ (∑' j, a j)^2 := by
  apply le_of_tendsto_of_tendsto hx.norm (ha.hasSum.pow 2)
  filter_upwards with s
  refine (norm_sum_le _ _).trans ?_
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    nlinarith [hb j, mul_nonneg (hn j) (Finset.sum_nonneg (s := s) (fun k _ => hn k))]

def shiftedKernel (i : Cutoff) (c : ℝ) (r : FieldSample) (z : ℝ) :=
  kernel16 (fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (c-1)
    (r + ContinuousMap.const UnitTorus (z : ℂ)))

/-- Rank-one spectral resolution in H⁻⁹⁴. The B bound follows from
eigenvalue counting and the C bound from smoothing the eigenfunctions. -/
structure ResolventSeries (i : Cutoff) (r : FieldSample) where
  t : ℕ → ℝ
  residue : ℕ → Fourier
  B : ℝ
  C : ℝ
  positive : 0 < B
  constant : 0 < C
  count : ∀ j : ℕ, (j:ℝ)+1 ≤ B * (1+|t j|)^2
  smooth : ∀ j, ‖residue j‖ ≤ (C / (1+|t j|)^4)^2
  expansion : ∀ c : ℝ, ∀ᵐ z ∂gaussianReal 0 1,
    HasSum (fun j => (t j + c - coupling i.strength i.ε * z)⁻¹ • residue j)
      (to94 (shiftedKernel i c r z))

namespace ResolventSeries
variable {i : Cutoff} {r : FieldSample} (h : ResolventSeries i r)

def a (j : ℕ) := h.C / (1+|h.t j|)^4

theorem a_nonneg (j : ℕ) : 0 ≤ h.a j :=
  div_nonneg h.constant.le (by positivity)

theorem a_sum : Summable h.a := by
  have hs : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine (hs.mul_left (h.C*h.B^2)).of_nonneg_of_le h.a_nonneg fun j => ?_
  have hj := pow_le_pow_left₀ (by positivity) (h.count j) 2
  rw [mul_pow, ← pow_mul] at hj
  unfold a
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hj h.constant.le

theorem poles_diverge : Tendsto (fun j => |h.t j|) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (h.B * (1+|M|)^2))] with j hj
  by_contra! hsmall
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |h.t j|)
    (add_le_add_left (hsmall.le.trans (le_abs_self M)) 1) 2
  have hle := (h.count j).trans (mul_le_mul_of_nonneg_left ht h.positive.le)
  linarith

theorem shifted_sum (c v : ℝ) :
    Summable (fun j => h.a j * |h.t j + c - v| ^ (-(1/2):ℝ)) := by
  refine Summable.of_norm_bounded_eventually _ h.a_sum ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.poles_diverge.eventually (eventually_ge_atTop (1+|c-v|))] with j hj
  have ht : 1 ≤ |h.t j + c - v| := by
    have hu := abs_sub_abs_le_abs_sub (h.t j) (-(c-v))
    rw [abs_neg, sub_neg_eq_add, ← add_sub_assoc] at hu
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (h.a_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
  exact mul_le_of_le_one_right (h.a_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num))

def spectral (h : ResolventSeries i r) : SpectralExpansion i r where
  t := h.t
  a := h.a
  B := h.B
  C := h.C
  positive := h.positive
  constant := h.constant
  count := h.count
  nonneg := h.a_nonneg
  smooth := fun _ => le_rfl
  rankOne c := by
    filter_upwards [h.expansion c] with z hz
    let x := shiftedKernel i c r z
    let v := coupling i.strength i.ε * z
    let b := fun j => h.a j * |h.t j + c - v| ^ (-(1/2):ℝ)
    have hn (j) : 0 ≤ b j := mul_nonneg (h.a_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hu : ‖to94 x‖ ≤ (∑' j, b j)^2 := by
      refine series_bound hz (h.shifted_sum c v) hn fun j => ?_
      change ‖(h.t j+c-v)⁻¹ • h.residue j‖ ≤ b j ^ 2
      unfold b
      rw [norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, Real.rpow_neg (abs_nonneg _),
        inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (abs_nonneg _), mul_comm (h.a j ^ 2)]
      exact mul_le_mul_of_nonneg_left (h.smooth j) (by positivity)
    change ‖to94 x‖ / (1 + ‖to94 x‖) ≤ ∑' j, b j
    rw [div_le_iff₀ (by positivity)]
    have hp : 0 ≤ ∑' j, b j := tsum_nonneg hn
    rcases le_total (∑' j, b j) 1 with hl | hl
    · nlinarith [mul_nonneg hp (norm_nonneg (to94 x))]
    · nlinarith [norm_nonneg (to94 x)]

end ResolventSeries
end Critical
