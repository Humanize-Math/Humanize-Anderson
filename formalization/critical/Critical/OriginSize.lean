import Critical.PivotActual

/-! Polynomial room in the microscopic strip. The parameter
t is the hundredth root of the macroscopic length. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

def root (N : ℝ) := N^(1/100:ℝ)

theorem grows : Tendsto root atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)

theorem square (hn : 0 < N) : (root N ^ 2)⁻¹ = N^(-1/50:ℝ) := by
  rw [root,← Real.rpow_mul_natCast hn.le,neg_div,Real.rpow_neg hn.le]
  norm_num

theorem hundred (hn : 0 < N) : root N ^ 100 = N := by
  rw [root,← Real.rpow_mul_natCast hn.le]
  norm_num

theorem fifty (hn : 0 < N) : root N ^ 50 = Real.sqrt N := by
  rw [root,← Real.rpow_mul_natCast hn.le,Real.sqrt_eq_rpow]
  norm_num

structure Small (t g ℓ : ℝ) : Prop where
  big : 16 ≤ t
  lower : 1 ≤ ℓ
  upper : ℓ ≤ t^2
  positive : 0 < g
  rate : g * t^30 ≤ 1

variable (h : Small t g ℓ)
include h

theorem Small.unit : 1 ≤ t := by linarith only [h.big]

theorem Small.reduce {i j : ℕ} (hij : i+j ≤ 30) :
    g * t^i ≤ (t^j)⁻¹ := by
  have ht := zero_lt_one.trans_le h.unit
  rw [← one_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.unit hij) h.positive.le).trans h.rate

theorem Small.shrink {i j : ℕ} (hij : i+j ≤ 30) :
    g^2 * t^i ≤ (t^j)⁻¹ := by
  have hg : g ≤ 1 := by
    simpa only [pow_zero,mul_one,inv_one] using h.reduce (by decide : 0+0 ≤ 30)
  have ht := zero_lt_one.trans_le h.unit
  exact (mul_le_mul_of_nonneg_right (show g^2 ≤ g by rw [sq]; exact mul_le_of_le_one_right h.positive.le hg)
    (pow_nonneg ht.le i)).trans (h.reduce hij)

omit h in
theorem small (p : Radii.Fit N A θ) (hl : A ≤ L) (hu : L ≤ A+1)
    (ht : 16 ≤ root N) (he : Real.exp 1 ≤ root N) (hg : 0 < g) (hq : g^2*N ≤ 64) :
    Small (root N) g (Radii.stretch N A θ L) := by
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hl',hu'⟩ := p.stretch_range hl hu
  change root N / 2 ≤ _ at hl'
  have ht' : 1 ≤ root N := by linarith only [ht]
  have hr := zero_lt_one.trans_le ht'
  refine ⟨ht,by linarith only [hl',ht],hu'.trans ?_,hg,?_⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_right he hr.le
  rw [← sq_le_sq₀ (by positivity) zero_le_one,mul_pow,← pow_mul,one_pow]
  have h₁ := pow_le_pow_right₀ ht' (by decide : 2 ≤ 40)
  have h₂ : 64 ≤ root N ^ 40 := by nlinarith only [ht,h₁]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < root N ^ 40)
  rw [mul_assoc,← pow_add,show 30*2+40 = 100 by decide,hundred hn,one_mul]
  exact hq.trans h₂

end Critical.Tangent.Origin
