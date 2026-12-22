import Critical.LoopKineticTrace
import Critical.LoopKineticPerturb

/-! A uniform O(‖H‖) remainder after subtracting the logarithmic
coefficient in the kinetic matrix direction H. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

variable (m : UnitTorusMollifier)
variable {N D : ℝ}

theorem close_power (hn : 4096 ≤ N) (ht : 1 ≤ ℓ) (hu : ℓ^6 ≤ Real.sqrt N) :
    (2/Real.sqrt N)*ℓ^4 ≤ 2 ∧ (2/Real.sqrt N)*Real.log ℓ ≤ 2 ∧ ℓ^2 ≤ N := by
  have hh : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hs : ℓ^2 ≤ Real.sqrt N := (pow_le_pow_right₀ ht (by decide : 2 ≤ 6)).trans hu
  have hp : 0 < Real.sqrt N := by linarith
  have h₀ : 0 < N := by linarith
  have h₁ := zero_lt_one.trans_le ht
  have h (x : ℝ) (hx : x ≤ Real.sqrt N) : (2/Real.sqrt N)*x ≤ 2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [hx]
  refine ⟨h _ ((pow_le_pow_right₀ ht (by decide : 4 ≤ 6)).trans hu),h _ ?_,
    hs.trans (by nlinarith only [Real.sq_sqrt h₀.le,hh])⟩
  nlinarith only [Real.log_le_sub_one_of_pos h₁,ht,hs]

theorem variance_estimate :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℝ in atTop, ∀ {L ℓ D R : ℝ} {Q G H : KineticMatrix},
      N ≤ L → 1 ≤ ℓ → ℓ^6 ≤ Real.sqrt N →
      matrixCube Q (2/Real.sqrt N) → matrixCube G (2/Real.sqrt N) →
      0 < D → D ≤ 1 → D * Real.sqrt G.det = d₀ → 0 ≤ R → (∀ i j, |H i j| ≤ R) →
      |variance m L⁻¹ ((L⁻¹*ℓ)^2) Q H + D/2 * H.trace * Real.log ℓ| ≤ B*R := by
  obtain ⟨A,hA,h⟩ := angle_uniform m
  obtain ⟨C,hC,h'⟩ := log_cost m
  obtain ⟨V,hV,hv⟩ := covariance_bound m
  obtain ⟨L₀,h₀⟩ := eventually_atTop.1 (h.and h')
  have hc := zero_lt_one.trans_le hC
  refine ⟨3584*V+A+2*(C+18),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (8*m.radius),
    eventually_ge_atTop L₀] with N hn hx hl₀
  intro L ℓ D R Q G H hL ht hu hQ hG hD h₁ h₂ hr hH
  have hl : 0 < L := by linarith only [hn,hL]
  have hw := zero_lt_one.trans_le ht
  have he : 0 ≤ 2/Real.sqrt N := by positivity
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have hy : 2/Real.sqrt N ≤ 1/32 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  obtain ⟨h₃,h₄,h₅⟩ := close_power hn ht hu
  have hz : 2*ℓ^2 ≤ L^2 := by nlinarith only [h₅,hL,hn]
  obtain ⟨ha,hb⟩ := h₀ _ (hl₀.trans hL)
  obtain ⟨hi,hj⟩ := hv (by linarith only [hn,hL] : 2 ≤ L)
    (by linarith only [hx,hL,m.radius_nonneg])
  have hf := ha ht hz hr hH
  have ht' : 0 < (L⁻¹*ℓ)^2 := by positivity
  have hg := perturb_sum m ht' he (by linarith only [hy]) hQ hr hH hi
    (unit_series m hl (hx.trans hL) hw hz).summable
  have hq : |variance m L⁻¹ ((L⁻¹*ℓ)^2) Q H - variance m L⁻¹ ((L⁻¹*ℓ)^2) 1 H| ≤
      3584*V*R := by
    refine hg.trans ((mul_le_mul_of_nonneg_left hj
      (by positivity : 0 ≤ 1792*R*(2/Real.sqrt N)*((L⁻¹*ℓ)^2)^2)).trans ?_)
    rw [show 1792*R*(2/Real.sqrt N)*((L⁻¹*ℓ)^2)^2*(L^4*V) =
      (2/Real.sqrt N*ℓ^4)*(1792*R*V) by field_simp;ring]
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 1792*R*V)).trans_eq (by ring)
  have hc' : |isotropic m L ℓ - D * Real.log ℓ| ≤ C+18 := by
    refine (abs_sub_le _ (d₀*Real.log ℓ) _).trans (add_le_add (hb ht hz) ?_)
    rw [← sub_mul,abs_mul,abs_of_nonneg (Real.log_nonneg ht)]
    refine (mul_le_mul_of_nonneg_right (det_coefficient he hy hG hD h₁ h₂)
      (Real.log_nonneg ht)).trans ?_
    linarith only [h₄]
  have hh : |H.trace/2 * (isotropic m L ℓ-D*Real.log ℓ)| ≤ 2*R*(C+18) := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (by linarith only [trace_bound hH]) hc' (abs_nonneg _) (by positivity)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hq,abs_le.mp hf,abs_le.mp hh]

end Critical.TwoLoop.Return.Kinetic
