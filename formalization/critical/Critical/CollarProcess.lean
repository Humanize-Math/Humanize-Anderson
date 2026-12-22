import Critical.CollarParameters
import Critical.CollarSampling

/-! The exact predictable process used for the change of measure.
Its profile is obtained from the mollifier of the original field. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology Shield Seed ScoreNoise
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 570000

variable {β N n L B : ℝ} {q : Plan β} (m : Method q.setup)
  (φ : UnitTorusMollifier) (i : Cutoff) (r : Mesh q.setup N (micro L B i))
  (j : ℕ)

namespace Constants
variable (p : Constants m (enlarge (m.separation φ L B)))

theorem line_pos (hn : 0 < n) :
    0 < m.lineRadius φ i r n j :=
  mul_pos (mul_pos (zero_lt_one.trans_le (enlarge_ge (m.separation_pos φ L B))) hn)
    (Real.sqrt_pos.mpr (r.pos _))

def actual (hl : 0 ≤ L) (hb : 0 < B) (hg : Grid q m φ N i n L B) (hj : j < r.k)
    (hP : normalized m) (z : UnitTorus) (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol)
    (f : FieldSample) : Replay (p.pars hg.rate.large (r.pos (j+1))) m r j where
  i := i
  B := B
  c := c
  d := d
  a := a
  rest := f
  profile := φ.coordinateProfile i.positive
    (direction z (m.lineRadius φ i r n j) (Real.sqrt (r.t (j+1)/2)))
  center := z
  radius := 17*m.lineRadius φ i r n j
  localized := by
    obtain ⟨e⟩ := response φ z i.positive (domain m φ i r hl hb hg.rate.large j hj)
      (Real.sqrt (r.t (j+1)/2))
    exact Method.profile_support i e (line_pos m φ i r j (zero_lt_one.trans_le hg.rate.large))
  size := by
    intro x
    obtain ⟨e⟩ := response φ z i.positive (domain m φ i r hl hb hg.rate.large j hj)
      (Real.sqrt (r.t (j+1)/2))
    refine (Method.profile_size i e hg.rate.last x).trans ?_
    have ht := r.pos (j+1)
    rw [Real.sq_sqrt (half_pos ht).le,p.operator_rate,show (r.t (j+1)/2)⁻¹ = 2/r.t (j+1)
      by rw [inv_div]]
    exact div_le_div_of_nonneg_right p.scale ht.le
  probes := fun k hk => hP _ (Real.sqrt_pos.mpr (r.pos _))
    (Real.sqrt_le_one.mpr (r.unit _ (Nat.le_trans (Nat.succ_le_succ hk) hj)))
  reach := fun k hk => p.covers hg.rate.large (r.pos (j+1))
    (r.increasing (Nat.succ_le_succ hk) hj)
  threshold := rfl
  cutoff := rfl

def variance (n : ℝ) (z : UnitTorus) :=
  ((‖direction z (m.lineRadius φ i r n j) (Real.sqrt (r.t (j+1)/2))‖^2)⁻¹).toNNReal

theorem precision (hn : 1 ≤ n) (z : UnitTorus) :
    let v := variance m φ i r j n z
    v ≠ 0 ∧ (v:ℝ)⁻¹ ≤ p.C*n^7 := by
  let w := Real.sqrt (r.t (j+1)/2)
  let J := enlarge (m.separation φ L B)
  have he : 0 < J := zero_lt_one.trans_le (enlarge_ge (m.separation_pos φ L B))
  have hw : 0 < w := Real.sqrt_pos.mpr (half_pos (r.pos _))
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨h₁,h₂⟩ := direction_size z hw (line_pos m φ i r j hn')
  dsimp only [variance]
  refine ⟨(Real.toNNReal_pos.mpr (inv_pos.mpr h₁)).ne',?_⟩
  rw [Real.coe_toNNReal _ (inv_pos.mpr h₁).le,inv_inv]
  have hr : m.lineRadius φ i r n j / w ≤ 2*J*n := by
    rw [div_le_iff₀ hw]
    exact (mul_le_mul_of_nonneg_left (width_bounds (r.pos (j+1))).2
      (by positivity : 0 ≤ J*n)).trans_eq (by ring)
  refine h₂.trans ((pow_le_pow_left₀ (by
    have := line_pos m φ i r j hn'
    positivity) (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 32)) 4).trans ?_)
  rw [show 32*(2*J*n) = 64*J*n by ring,mul_pow]
  exact mul_le_mul p.signal (pow_le_pow_right₀ hn (by decide)) (by positivity)
    (le_trans (by norm_num) p.scale)

end Constants
end Critical.Collar
