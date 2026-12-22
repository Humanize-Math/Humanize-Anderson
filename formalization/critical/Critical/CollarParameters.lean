import Critical.CollarTransfer
import Critical.ScoreNoiseStable

/-! A common set of constants for the causal Gaussian process.
They control the size of the direction, the support of every signal,
and the variance through the last observation. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Shield Seed ScoreNoise
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 570000

variable {β N n L B : ℝ} {q : Plan β} (m : Method q.setup)
  (φ : UnitTorusMollifier) (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (j : ℕ)

def normalized : Prop := ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ k y, ‖(m.probes w).p k y‖ ≤ 1

structure Constants (m : Method q.setup) (J : ℝ) where
  C : ℝ
  scale : 2 ≤ C
  bound : 17*J + (m.width.B + m.C) ≤ C
  signal : (64*J)^4 ≤ C
  layers : 2*q.setup.loss.K ≤ C
  D : ℝ
  lip : 0 < D
  cutoff : Shield.Switch D

theorem constants (J : ℝ) : Nonempty (Constants m J) := by
  obtain ⟨D,hD,hs⟩ := switch_exists
  refine ⟨⟨max (max 2 (17*J + (m.width.B + m.C)))
    (max ((64*J)^4) (2*q.setup.loss.K)),?_,?_,?_,?_,D,hD,hs⟩⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

namespace Constants
variable {m} {J : ℝ} (p : Constants m J)

def pars (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) : Parameters where
  N := n
  w := Real.sqrt t
  g := 1
  C := p.C
  L := p.D
  H := m.H
  d := 10*q.setup.δ
  δ := 20*q.setup.δ
  large := hn
  radius := Real.sqrt_pos.mpr ht
  amplitude := zero_le_one
  constant := lt_of_lt_of_le (by norm_num) p.scale
  switch := p.cutoff
  lip := p.lip.le
  threshold := m.pos
  tolerance := mul_pos (by norm_num) q.setup.pos
  gap := mul_pos (by norm_num) q.setup.pos

theorem operator_rate (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (p.pars hn ht).operatorRate = p.C/t := by
  change p.C*1/(Real.sqrt t)^2 = _
  rw [mul_one,Real.sq_sqrt ht.le]

theorem covers (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) {u : ℝ} (hu : u ≤ t) :
    17*(J*n*Real.sqrt t) +
      max (m.width.B*Real.sqrt u) (m.C*n*Real.sqrt u) ≤ (p.pars hn ht).reach := by
  have hw := Real.sqrt_le_sqrt hu
  have hb : 0 ≤ m.width.B := le_trans (by norm_num) m.width.wide
  have hc := m.size
  have hh : max (m.width.B*Real.sqrt u) (m.C*n*Real.sqrt u) ≤
      (m.width.B+m.C)*n*Real.sqrt t := by
    refine max_le (mul_le_mul ?_ hw (Real.sqrt_nonneg _) (by positivity))
      (mul_le_mul ?_ hw (Real.sqrt_nonneg _) (by positivity))
    · exact (le_add_of_nonneg_right hc.le).trans (le_mul_of_one_le_right (by positivity) hn)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb) (zero_le_one.trans hn)
  refine (add_le_add (le_refl _) hh).trans ?_
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    p.bound (zero_le_one.trans hn)) (Real.sqrt_nonneg t)
  change _ ≤ p.C*n*Real.sqrt t
  exact le_trans (le_of_eq (by ring)) he

theorem total (hn : 1 ≤ n) (hl : N ≤ 2*n) (hj : j < r.k) :
    ((j+1:ℕ):ℝ) ≤ p.C*n := by
  have hk : 0 ≤ q.setup.loss.K := by
    have := q.kernel
    change 0 ≤ max _ (max 1 _)
    exact (le_trans zero_le_one (le_max_left _ _)).trans (le_max_right _ _)
  refine ((Nat.cast_le.mpr hj).trans r.count).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hl hk,
    mul_le_mul_of_nonneg_right p.layers (zero_le_one.trans hn)]

end Constants
end Critical.Collar
