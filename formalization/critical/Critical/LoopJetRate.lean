import Critical.LoopJetSum
import Critical.LoopJetMatrix

/-! Initial logarithmic tangent of the second contraction. The reciprocal
determinant may be measured at a different admissible matrix. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

open Modes

namespace Signs
variable {m} (p : Signs m) {T L : ℝ}

def allowance := 4*p.K*(imageCost+1)+
  (2*m.radius^2+p.K*(p.a.radius^2+p.b.radius^2))

theorem allowance_nonneg : 0 ≤ p.allowance := by
  have hh := image_nonneg
  have hp := p.pos
  unfold allowance
  positivity

theorem close (hL : 0 < L) (ha : p.a.radius ≤ L/2) (hb : p.b.radius ≤ L/2)
    (ht : 1 ≤ T) (hu : T ≤ L) (hy : 2*T ≤ L^2) :
    |triangle (p.torus L) T/(4*Real.pi^2)-d₀| ≤ p.allowance*(1/T+L⁻¹) := by
  have hh := image_nonneg
  have hp := p.pos
  have hx := zero_lt_one.trans_le ht
  rw [show d₀ = 2/(4*Real.pi^2) by unfold d₀;ring,
    ← sub_div,abs_div,abs_of_pos (show 0 < 4*Real.pi^2 by positivity)]
  refine (div_le_self (abs_nonneg _) (by nlinarith only [Real.two_le_pi])).trans
    ((p.torus_close hL ha hb ht hy).trans ?_)
  rw [allowance,add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ 4*p.K*((imageCost+1)/L^2))).trans ?_
    rw [show 4*p.K*((imageCost+1)/L^2)*L = 4*p.K*(imageCost+1)*L⁻¹ by
      field_simp;ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end Signs

private theorem close_scale {N ℓ : ℝ} (hn : 4096 ≤ N) (ht : 1 ≤ ℓ)
    (hu : ℓ^6 ≤ Real.sqrt N) :
    ℓ^2 ≤ N ∧ (2/Real.sqrt N)*ℓ^4 ≤ 2*(1/ℓ^2) ∧ (2/Real.sqrt N) ≤ 2*(1/ℓ^2) := by
  have hh : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hs : ℓ^2 ≤ Real.sqrt N := (pow_le_pow_right₀ ht (by decide : 2 ≤ 6)).trans hu
  have hp : 0 < Real.sqrt N := by linarith
  have h₀ : 0 < N := by linarith
  have h₁ := zero_lt_one.trans_le ht
  refine ⟨hs.trans (by nlinarith only [Real.sq_sqrt h₀.le,hh]),?_,?_⟩
  · rw [div_mul_eq_mul_div]
    simp only [mul_one_div]
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith only [hu]
  rw [← mul_one_div (2:ℝ) (Real.sqrt N)]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hs) (by norm_num)

theorem jet_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ {L ℓ D : ℝ} {Q G : KineticMatrix},
      N ≤ L → 1 ≤ ℓ → ℓ^6 ≤ Real.sqrt N →
      matrixCube Q (2/Real.sqrt N) → matrixCube G (2/Real.sqrt N) →
      0 < D → D ≤ 1 → D * Real.sqrt G.det = d₀ →
      HasSum (jet m L⁻¹ ((L⁻¹*ℓ)^2) Q) (jetSum m L⁻¹ ((L⁻¹*ℓ)^2) Q) ∧
      |jetSum m L⁻¹ ((L⁻¹*ℓ)^2) Q-D| ≤ C * (1/ℓ^2+L⁻¹) := by
  obtain ⟨p⟩ := signs (blend m)
  obtain ⟨K,hK,hs⟩ := strength_bound m
  have hp := p.allowance_nonneg
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 hs
  refine ⟨48*K+p.allowance+18,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop N₀,
    eventually_ge_atTop (2*p.a.radius),eventually_ge_atTop (2*p.b.radius)]
    with N hn hn₀ ha hb
  intro L ℓ D Q G hL ht hu hQ hG hD h₁ h₂
  have hl : 0 < L := by linarith only [hn,hL]
  have hw := zero_lt_one.trans_le ht
  have he : 0 ≤ 2/Real.sqrt N := by positivity
  have hv : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hr : 2/Real.sqrt N ≤ 1/32 :=
    (div_le_iff₀ (by linarith only [hv])).mpr (by linarith only [hv])
  obtain ⟨hd,hb'⟩ := h₀ L (hn₀.trans hL)
  obtain ⟨hx,h₃,h₄⟩ := close_scale hn ht hu
  have h₅ : 2*ℓ^2 ≤ L^2 := by nlinarith only [hx,hL,hn]
  have hi := jet_triangle m p hl hw hd
  obtain ⟨hz,hq⟩ := jet_matrix_close m hl hw he (by linarith only [hr]) hQ hd hb' hi
  have hc := p.close hl (by linarith only [ha,hL]) (by linarith only [hb,hL])
    (one_le_pow₀ ht) (hx.trans hL) h₅
  have hg := det_coefficient he hr hG hD h₁ h₂
  refine ⟨hz,(abs_sub_le _ _ _).trans (add_le_add hq ((abs_sub_le _ d₀ _).trans
    (add_le_add hc hg)) |>.trans ?_)⟩
  linarith only [mul_le_mul_of_nonneg_right h₃ hK.le,h₄,
    mul_nonneg hK.le (inv_nonneg.mpr hl.le),inv_nonneg.mpr hl.le]

end Critical.TwoLoop.Return
