import Critical.LoopSigned
import Critical.LoopChange
import Critical.LoopCovariance

/-! Scale-uniform absolute bounds for the differentiated spectral
weight by sums of the three covariance densities. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

theorem transformChange_eq {a b : UnitTorusMollifier} {K : ℝ}
    (he : ∀ x, velocity m x = K * (a.φ x - b.φ x)) (ξ : X) :
    transformChange m ξ = (K : ℂ) * (transform a ξ - transform b ξ) := by
  have hh (x : X) : velocity m x • spatialCharacter ξ x =
      (K : ℂ) * (twisted a ξ x - twisted b ξ x) := by
    rw [twisted,twisted,Complex.real_smul,he,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  unfold transformChange
  simp_rw [hh,integral_const_mul,integral_sub (twisted_int a ξ) (twisted_int b ξ)]
  rfl

def strengthChange (m : UnitTorusMollifier) (ε : ℝ) (k : Grid 4) :=
  2*(2*covariance m ε k+1)*change m ε k

private theorem product (x y z : ℝ) :
    |2*x*(y-z)| ≤ 2*x^2+y^2+z^2 := by
  rw [abs_le]
  constructor <;> nlinarith only [sq_nonneg (x-y),sq_nonneg (x+y),
    sq_nonneg (x-z),sq_nonneg (x+z)]

theorem change_bound {a b : UnitTorusMollifier} {K : ℝ}
    (hk : 0 < K) (he : ∀ x, velocity m x = K * (a.φ x - b.φ x))
    (ε : ℝ) (k : Grid 4) :
    |change m ε k| ≤ K * (2*covariance m ε k + covariance a ε k + covariance b ε k) := by
  unfold change flow covariance
  simp only [transformChange_eq m he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.sub_re,real_spectrum]
  rw [mul_left_comm _ K,abs_mul,abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left (product _ _ _) hk.le

theorem strength_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      Summable (fun k => |strengthChange m L⁻¹ k|) ∧
        ∑' k, |strengthChange m L⁻¹ k| ≤ L^4 * C := by
  obtain ⟨a,b,K,hk,he⟩ := signed m
  obtain ⟨C,hC,h⟩ := covariance_bound m
  obtain ⟨A,hA,h₁⟩ := covariance_bound a
  obtain ⟨B,hB,h₂⟩ := covariance_bound b
  refine ⟨6*K*(2*C+A+B)+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*m.radius),
    eventually_ge_atTop (4*a.radius),eventually_ge_atTop (4*b.radius)] with L hl hm ha hb
  obtain ⟨im,bm⟩ := h hl hm
  obtain ⟨ia,ba⟩ := h₁ hl ha
  obtain ⟨ib,bb⟩ := h₂ hl hb
  let F (k : Grid 4) := 6*K*(2*covariance m L⁻¹ k+covariance a L⁻¹ k+covariance b L⁻¹ k)
  have ih : HasSum F (6*K*(2*(∑' k, covariance m L⁻¹ k) +
      (∑' k, covariance a L⁻¹ k) + (∑' k, covariance b L⁻¹ k))) :=
    (((im.hasSum.mul_left 2).add ia.hasSum).add ib.hasSum).mul_left _
  have hx (k : Grid 4) : |strengthChange m L⁻¹ k| ≤ F k := by
    have hc : 0 ≤ covariance m L⁻¹ k := (spectrum_range _ _).1
    have hh : covariance m L⁻¹ k ≤ 1 := (spectrum_range _ _).2
    rw [strengthChange,abs_mul,abs_of_nonneg (show 0 ≤ 2*(2*covariance m L⁻¹ k+1) by positivity)]
    unfold F
    rw [mul_assoc (6:ℝ)]
    exact mul_le_mul (by linarith only [hh]) (change_bound m hk he _ _) (abs_nonneg _) (by norm_num)
  have hi := Summable.of_nonneg_of_le (fun k => abs_nonneg _) hx ih.summable
  refine ⟨hi,(hasSum_le hx hi.hasSum ih).trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left bm (by norm_num : (0:ℝ) ≤ 2)) ba) bb)
      (by positivity : 0 ≤ 6*K)
  linarith only [hh,show 0 ≤ L^4 by positivity]

end Critical.TwoLoop.Return
