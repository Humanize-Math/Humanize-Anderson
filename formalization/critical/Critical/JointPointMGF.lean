import Critical.AlarmTile
import FixedMass.PhysicalPointChernoff

/-! Quadratic log-Laplace control on the full moderate-deviation range.
The exponential rate depends only on the variance bound and the fixed
number of colours. In particular it is independent of the provisional
roughness constant. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Blocks

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {F : Z → ℝ} {M L z θ : ℝ} {k : ℕ}

private theorem three_squares {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt c + d) :
    b ≤ 3*(a+c+d^2) := by
  have he := (abs_le.mp h).1
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg b)
    (show Real.sqrt b ≤ Real.sqrt a + Real.sqrt c + d by linarith only [he]) 2
  rw [Real.sq_sqrt hb] at hsq
  nlinarith only [hsq,Real.sq_sqrt ha,Real.sq_sqrt hc,
    sq_nonneg (Real.sqrt a-Real.sqrt c),sq_nonneg (Real.sqrt a-d),sq_nonneg (Real.sqrt c-d)]

def laplace (k : ℕ) (M : ℝ) :=
  Real.exp (2+((Fintype.card (Fin (k+1)):ℝ)*4)+4) / 2 *
    (2*(3*(M+2))+(Fintype.card (Fin (k+1)):ℝ)*4+4)

theorem laplace_nonneg (k : ℕ) (hm : 0 ≤ M) : 0 ≤ laplace k M := by
  unfold laplace
  positivity

theorem small_tilt (b : Blocks μ k F) (hl : 1 ≤ L) (hm : 0 ≤ M)
    (hv : ProbabilityTheory.variance F μ ≤ M/L) (hb : b.B ≤ 1/L)
    (hd : b.d ≤ 1/L) (hs : max (ProbabilityTheory.variance b.strip μ) b.cost ≤ 1/L)
    (hz : 0 < z) (hu : z ≤ 1) (ht : |θ| ≤ 1) :
    Real.log (mgf F μ (θ*L*z)) ≤ (laplace k M*θ^2)*(L*z^2) := by
  have hp := zero_lt_one.trans_le hl
  have hd' : b.d^2 ≤ 1/L := by
    refine (pow_le_pow_left₀ b.pos.2 hd 2).trans ?_
    rw [sq]
    exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ hl hp.le)
  have hc : ProbabilityTheory.variance b.core μ ≤ 3*(M+2)/L := by
    refine (three_squares (variance_nonneg _ _) (variance_nonneg _ _)
      (variance_nonneg _ _) b.compare).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv
      (le_of_max_le_left hs)) hd') (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
    ring
  let k₀ : ℝ := Fintype.card (Fin (k+1))
  have hk : 0 ≤ k₀ := Nat.cast_nonneg _
  have hx : |θ*L*z| ≤ L := by
    rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hz]
    exact (mul_le_of_le_one_right (by positivity) hu).trans (mul_le_of_le_one_left hp.le ht)
  have he : b.bound 4 (θ*L*z) ≤ 2+k₀*4+4 := by
    have hh : |θ*L*z| * b.B ≤ 1 := (mul_le_mul hx hb b.pos.1 hp.le).trans_eq
      (by field_simp)
    have hh' : |θ*L*z| * b.d ≤ 1 := (mul_le_mul hx hd b.pos.2 hp.le).trans_eq
      (by field_simp)
    unfold bound
    rw [show (1-2/(4:ℝ))⁻¹ = 2 by norm_num]
    change |2*(θ*L*z)| *b.B + |k₀*(4*(θ*L*z))| *b.B + |4*(θ*L*z)| *b.d ≤ _
    rw [abs_mul,abs_mul k₀,abs_of_nonneg hk,abs_mul 4,abs_of_pos (by norm_num : (0:ℝ)<4),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hh,hh',mul_le_mul_of_nonneg_left hh hk]
  have hcost : 2*ProbabilityTheory.variance b.core μ + k₀*4*b.cost + 4*b.d^2 ≤
      (2*(3*(M+2))+k₀*4+4)/L := by
    refine (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (le_of_max_le_right hs) (by positivity : 0 ≤ k₀*4)))
      (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 4))).trans_eq ?_
    ring
  have hfin := b.finite (by norm_num : (2:ℝ) < 4) (θ*L*z)
  rw [show (1-2/(4:ℝ))⁻¹ = 2 by norm_num] at hfin
  refine hfin.trans ((mul_le_mul_of_nonneg_left hcost (by positivity)).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (by positivity : 0 ≤ (θ*L*z)^2/2)) (by positivity)).trans_eq ?_
  unfold laplace
  change _ = Real.exp (2+k₀*4+4)/2*(2*(3*(M+2))+k₀*4+4)*θ^2*(L*z^2)
  field_simp
  ring

theorem moderate (hm : 0 ≤ M) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
      [IsProbabilityMeasure μ] {F : Z → ℝ} (b : Blocks μ k F) {L z : ℝ},
      1 ≤ L → ProbabilityTheory.variance F μ ≤ M/L → b.B ≤ 1/L →
      b.d ≤ 1/L → max (ProbabilityTheory.variance b.strip μ) b.cost ≤ 1/L →
      0 < z → z ≤ 1 → μ.real {ω | z/8 ≤ |F ω|} ≤ 2*Real.exp (-(c*L*z^2)) := by
  let θ := 1/(16*(1+laplace k M))
  have hh := laplace_nonneg k hm
  have ht : 0 < θ := by unfold θ; positivity
  have hu : |θ| ≤ 1 := by
    rw [abs_of_pos ht]
    exact (div_le_one (by positivity)).mpr (by linarith only [hh])
  refine ⟨θ/16,by positivity,?_⟩
  intro Z _ μ _ F b L z hl hv hb hd hs hz h₁
  have h {u : ℝ} (hu : |u| ≤ 1) := b.small_tilt hl hm hv hb hd hs hz h₁ hu
  have h₀ := measureReal_abs_ge_point_of_two_cgf F hh (zero_lt_one.trans_le hl) hz
    b.integrable (h hu) (h (show |-θ| ≤ 1 by rw [abs_neg]; exact hu))
  exact h₀.trans_eq (by change 2*Real.exp (-(θ/16)*(L*z^2)) = _; congr 2; ring)

end Blocks
end Critical.Shield.Alarm
