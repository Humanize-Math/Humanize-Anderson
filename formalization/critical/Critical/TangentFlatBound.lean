import Critical.PivotReadings

/-! Section 8. At fixed cutoff the terminal scalar is prescribed,
but there is no vanishing boundary condition on either fast coordinate.
Use one height for all the blocks. -/
noncomputable section
namespace Critical.Tangent
open Finset
set_option maxHeartbeats 370000

namespace Series
variable (s : Series)

def largest (j : ℕ) :=
  (range (j+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero _)) s.D

theorem le_largest {j i : ℕ} (hi : i ≤ j) : s.D i ≤ s.largest j :=
  Finset.le_sup' s.D (mem_range.mpr (Nat.lt_succ.mpr hi))

theorem largest_le {j : ℕ} {a : ℝ} (h : ∀ i ≤ j, s.D i ≤ a) : s.largest j ≤ a :=
  Finset.sup'_le _ s.D fun i hi => h i (Nat.le_of_lt_succ (mem_range.mp hi))

def total (j : ℕ) (U μ : ℝ) := U + |μ| + s.largest j

structure Flat (j : ℕ) (C U μ e : ℝ) : Prop where
  size : 1 ≤ C
  input : 0 ≤ U
  pos : 0 ≤ e
  small : 100*C*e ≤ s.total j U μ
  first : 0 ≤ s.D 0 ∧ s.D 0 ≤ C*(U+|μ|)
  origin : |s.m 0+μ| ≤ e+(U+|μ|)/20
  remainder : s.F 0 ≤ e+(U+|μ|)/20
  target : |s.m j| ≤ e
  scalar : ∀ i < j, |s.m i| ≤ |s.m (i+1)|/2 + e
  mean : ∀ i < j, s.F (i+1) ≤ s.F i/2 + e
  kinetic : ∀ i ≤ j, |s.z i| ≤ U+e
  point : ∀ i < j, s.D (i+1) ≤ s.total j U μ/4 + e +
    C*(|s.m (i+1)| + |s.z (i+1)| + s.F i)

namespace Flat
variable {s} {j : ℕ} {C U μ e : ℝ} (h : s.Flat j C U μ e)
include h

theorem scalar_bound (i : ℕ) (hi : i ≤ j) : |s.m i| ≤ 2*e := by
  induction hi using Nat.decreasingInduction with
  | self => linarith only [h.target,h.pos]
  | of_succ i hi ih => linarith only [h.scalar i hi,ih]

theorem mass_bound : |μ| ≤ 4*e+U/10 := by
  have ha := abs_sub_le (s.m 0+μ) 0 (s.m 0)
  rw [add_sub_cancel_left,sub_zero,zero_sub,abs_neg] at ha
  linarith only [ha,h.origin,h.pos,h.input,h.scalar_bound _ (Nat.zero_le _)]

theorem remainder_bound (i : ℕ) (hi : i ≤ j) : s.F i ≤ 3*e+U/10 := by
  induction i with
  | zero => linarith only [h.remainder,h.mass_bound,h.pos,h.input]
  | succ i ih => linarith only [h.mean i hi,ih (Nat.le_of_succ_le hi),h.input,h.pos]

theorem bounded :
    |μ| + s.largest j ≤ 6/5*C*U + 3*s.total j U μ/8 := by
  have hc := zero_lt_one.trans_le h.size
  have he := le_mul_of_one_le_left h.pos h.size
  have hd : s.largest j ≤ 11/10*C*U + s.total j U μ/4 + 7*C*e := by
    refine s.largest_le ?_
    intro i hi
    cases i with
    | zero =>
      linarith only [h.first.2,mul_le_mul_of_nonneg_left h.mass_bound hc.le,
        h.small,mul_nonneg hc.le h.pos]
    | succ i =>
      have hh := add_le_add (add_le_add (h.scalar_bound _ hi) (h.kinetic _ hi))
        (h.remainder_bound i (Nat.le_of_succ_le hi))
      linarith only [h.point i hi,mul_le_mul_of_nonneg_left hh hc.le,he]
  linarith only [h.mass_bound,hd,h.small,he,h.pos,le_mul_of_one_le_left h.input h.size]

theorem absorb : |μ| + s.largest j ≤ (2*C+1)*U := by
  have hh := h.bounded
  unfold total at hh
  linarith only [hh,h.input,mul_nonneg (zero_le_one.trans h.size) h.input]

end Flat
end Series
end Critical.Tangent
