import Critical.LocalMaskIndep

/-! The microscopic radius and the auxiliary mollification radii are
absorbed in a single deterministic separation constant. It is independent
of both the index and the length of the mesh. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N n L B : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N (micro L B i))

private def magnification (L B : ℝ) := Real.exp 1 * Real.sqrt (8*(L+B+1))

private theorem micro_compare (hl : 0 ≤ L) (hb : 0 < B) (j : ℕ) (hj : j < r.k) :
    i.ε ≤ magnification L B * Real.sqrt (r.t (j+1)) := by
  let D := 8*(L+B+1)
  have hp : 0 < D := by unfold D; positivity
  have he : i.ε = Real.exp (-i.length) := by
    rw [Real.exp_neg,show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr i.positive),
      one_div,inv_inv]
  have hs : Real.sqrt D * Real.sqrt (micro L B i) = Real.exp (-((⌊i.length⌋₊:ℝ)+1)) := by
    rw [← Real.sqrt_mul hp.le,micro,
      show 8*(L+B+1) = D by rfl,mul_div_cancel₀ _ hp.ne',
      show -2*((⌊i.length⌋₊:ℝ)+1) =
        -((⌊i.length⌋₊:ℝ)+1) + -((⌊i.length⌋₊:ℝ)+1) by ring,
      Real.exp_add,← sq,Real.sqrt_sq (Real.exp_pos _).le]
  rw [he,magnification,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (r.first _ hj)) (Real.sqrt_nonneg D)) (Real.exp_pos 1).le)
  rw [hs,← Real.exp_add,Real.exp_le_exp]
  linarith only [Nat.floor_le i.length_pos.le]

def separation (L B : ℝ) := 2*(m.dependency + 1 + max (magnification L B * φ.radius) 1)

theorem separation_pos (L B : ℝ) : 0 < m.separation φ L B := by
  unfold separation
  linarith only [m.dependency_pos,le_max_right (magnification L B * φ.radius) 1]

theorem separation_bound (hl : 0 ≤ L) (hb : 0 < B) (hn' : 1 ≤ n) (j : ℕ) (hj : j < r.k) :
    2*(m.cellRadius r n j + m.padding φ i r j) ≤
      m.separation φ L B * n * Real.sqrt (r.t (j+1)) := by
  let w := Real.sqrt (r.t (j+1))
  let C := max (magnification L B * φ.radius) 1
  have hC : 1 ≤ C := le_max_right _ _
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hu : m.padding φ i r j ≤ C*w := by
    apply max_le
    · refine (mul_le_mul_of_nonneg_right (micro_compare i r hl hb j hj)
        φ.radius_nonneg).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (m.d.small.trans hC) hw
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  change 2*((m.dependency*n + 1)*w + C*w) ≤ 2*(m.dependency + 1 + C)*n*w
  rw [← add_mul,← mul_assoc 2 _ w]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [hn',mul_le_mul_of_nonneg_left hn' (zero_le_one.trans hC)]) hw

theorem separated (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n)
    (hl : 0 ≤ L) (hb : 0 < B) (hn' : 1 ≤ n) {j k : ℕ} (hj : j < r.k) (hk : k < r.k)
    (p : Fin (r.tiles j).n) (q : Fin (r.tiles k).n)
    (hd : m.separation φ L B * n * Real.sqrt (r.t (max j k+1)) <
      dist ((r.tiles j).center p) ((r.tiles k).center q)) :
    IndepSet (m.active W φ i r B c d a hn j p) (m.active W φ i r B c d a hn k q)
      (supply P) :=
  m.active_independent W φ i r B c d a hn hn' hj hk p q
    ((m.separation_bound φ i r hl hb hn' _ (max_lt hj hk)).trans_lt hd)

end Method
end Critical.Shield
