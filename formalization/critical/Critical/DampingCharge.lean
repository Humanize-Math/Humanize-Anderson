import Critical.TraceActivation

/-! Charges at positive damping for any prefix ending at or before
exp(−vN). The earlier stopping point allows a larger activation exponent
than that used in the estimate of the reference trace. -/
noncomputable section
namespace Critical.Modes.Loss
open Filter Topology MeasureTheory Readout
set_option maxHeartbeats 850000

variable (l : Loss)

def dampCost (σ v N : ℝ) := σ⁻¹^2 * l.relative v N

def amount (σ v N cap : ℝ) :=
  l.K*N*l.dampCost σ v N*cap + l.K*N*Real.exp (-N)

def Local (σ v N w₂ : ℝ) {n : ℕ} (F : Cells.Mask n → ℝ)
    (Δ : Fin n → Cells.Mask n → ℝ) (t : ℝ) : Prop :=
  ∃ (q : ActiveRadius v N) (a e : ℝ) (s : SiteEstimate F Δ t a e),
    q.w^2 = w₂ ∧ s.p ≤ q.p ∧ s.c ≤ σ⁻¹^2 * l.factor N * w₂⁻¹ ∧
    ∑ i, s.err i ≤ Real.exp (-N)

variable {l} {N v σ : ℝ}

theorem charge {n : ℕ} {F : Cells.Mask n → ℝ}
    {Δ : Fin n → Cells.Mask n → ℝ} {w₂ t : ℝ} (h : l.Local σ v N w₂ F Δ t)
    (hv : 0 < v) (hn : 4 ≤ N) :
    Nonempty (SiteEstimate F Δ t (l.dampCost σ v N) (Real.exp (-N))) := by
  obtain ⟨q,a,e,s,rfl,hp,hc,he⟩ := h
  have hN : 0 < N := by linarith only [hn]
  have h₀ : 0 ≤ l.factor N := mul_nonneg l.pos.le (Real.rpow_nonneg hN.le _)
  have h₁ : s.c*s.p ≤ l.dampCost σ v N := by
    refine (mul_le_mul hc hp s.positive (by positivity)).trans ?_
    rw [mul_assoc,dampCost,relative,← mul_assoc (σ⁻¹^2) (l.factor N) (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (q.weighted hv hn) (by positivity)
  exact ⟨{ s with relative := h₁, additive := he }⟩

theorem charge_nonneg (l : Loss) (hn : 4 ≤ N) (σ v : ℝ) : 0 ≤ l.dampCost σ v N := by
  have := l.pos
  have hN : 0 < N := by linarith only [hn]
  unfold dampCost relative factor
  positivity

theorem charge_sum {cap : ℝ} {m : ℕ} (hn : 4 ≤ N) (hc : 0 ≤ cap) (hm : (m:ℝ) ≤ l.K*N) :
    (∑ _i ∈ Finset.range m, l.dampCost σ v N) * cap +
      ∑ _i ∈ Finset.range m, Real.exp (-N) ≤ l.amount σ v N cap := by
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,amount]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (l.charge_nonneg hn σ v)) hc)
    (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)

/-- At fixed exponents, the whole cost has any rate strictly below the
activation gain less twice the damping exponent and the trace loss. -/
theorem eventual_amount (l : Loss) {C β t v b : ℝ}
    (h : 2*t+4*β+b < v/10) (hb : b < 1) :
    ∀ᶠ N in atTop, l.amount (Real.exp (-t*N)) v N (C*Real.exp (4*β*N)) ≤
      Real.exp (-b*N) := by
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (l.p+1) (v/10-(2*t+4*β+b))
    (sub_pos.mpr h)).const_mul (l.K^2*C)
  have h₂ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1-b) (sub_pos.mpr hb)).const_mul l.K
  have hh := h₁.add h₂
  rw [mul_zero,mul_zero,zero_add] at hh
  filter_upwards [eventually_gt_atTop (0:ℝ),hh.eventually (ge_mem_nhds zero_lt_one)] with N hn hi
  simp only [Real.rpow_one,Real.rpow_add_one hn.ne'] at hi
  have he := mul_le_mul_of_nonneg_right hi (Real.exp_pos (-b*N)).le
  rw [one_mul] at he
  refine le_trans (le_of_eq ?_) he
  rw [add_mul]
  unfold amount dampCost relative factor
  rw [← Real.exp_neg,← Real.exp_nat_mul]
  push_cast
  rw [show -(v/10-(2*t+4*β+b))*N =
    2*(-(-t*N)) + (-(v/10)*N) + 4*β*N + -(-b*N) by ring,
    show -(1-b)*N = -N + -(-b*N) by ring]
  simp only [Real.exp_add,Real.exp_neg]
  field_simp
  ring

end Critical.Modes.Loss
