import Critical.NodeActivation
import Critical.CellBudget
import Critical.TraceAllowance

/-! Section 6. The input before summing over levels consists of a raw
activation probability, a polynomial local loss and the additive
single-site errors. The last radius fixes the energy threshold. -/
noncomputable section
namespace Critical.Modes
open Filter Topology MeasureTheory Readout
set_option maxHeartbeats 850000

structure Loss where
  K : ℝ
  p : ℝ
  pos : 0 < K

namespace Loss
variable (l : Loss)

def factor (N : ℝ) := l.K * N^l.p

def relative (β N : ℝ) := l.factor N * Real.exp (-(β/10)*N)

def Ready (β N : ℝ) : Prop :=
  0 < β ∧ 4 ≤ N ∧ l.K*N*l.relative β N ≤ 1/2 ∧ l.K*N*Real.exp (-N) ≤ 1

theorem ready {β : ℝ} (hb : 0 < β) : ∀ᶠ N in atTop, l.Ready β N := by
  have ha := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (l.p+1) (β/10)
    (by positivity)).const_mul (l.K^2)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).const_mul l.K
  rw [mul_zero] at ha he
  filter_upwards [eventually_ge_atTop (4:ℝ),ha.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 1/2)),he.eventually (ge_mem_nhds zero_lt_one)] with N hn hi hj
  refine ⟨hb,hn,?_,?_⟩
  · have hn' : 0 < N := by linarith only [hn]
    simp only [Real.rpow_add_one hn'.ne'] at hi
    unfold relative factor
    convert hi using 1
    ring
  · simpa only [Real.rpow_one,neg_one_mul,mul_assoc] using hj

variable {l} {N β : ℝ}

theorem Ready.nonneg (h : l.Ready β N) : 0 ≤ l.relative β N := by
  have := l.pos
  have hp : 0 < N := by linarith only [h.2.1]
  unfold relative factor
  positivity

theorem Ready.total (h : l.Ready β N) {k : ℕ} (hk : (k:ℝ) ≤ l.K*N) :
    (∑ _i ∈ Finset.range k, l.relative β N) ≤ 1/2 ∧
    (∑ _i ∈ Finset.range k, Real.exp (-N)) ≤ 1 := by
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact ⟨(mul_le_mul_of_nonneg_right hk h.nonneg).trans h.2.2.1,
    (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans h.2.2.2⟩

def Comparison (l : Loss) (β N w₂ : ℝ) {n : ℕ} (F : Cells.Mask n → ℝ)
    (Δ : Fin n → Cells.Mask n → ℝ) (t : ℝ) : Prop :=
  ∃ (q : ActiveRadius β N) (a e : ℝ) (s : SiteEstimate F Δ t a e),
    q.w^2 = w₂ ∧ s.p ≤ q.p ∧ s.c ≤ l.factor N * w₂⁻¹ ∧
    ∑ i, s.err i ≤ Real.exp (-N)

theorem Ready.sites (h : l.Ready β N) {n : ℕ} {F : Cells.Mask n → ℝ}
    {Δ : Fin n → Cells.Mask n → ℝ} {w₂ t : ℝ} (hs : l.Comparison β N w₂ F Δ t) :
    Nonempty (SiteEstimate F Δ t (l.relative β N) (Real.exp (-N))) := by
  obtain ⟨q,a,e,s,rfl,hp,hc,he⟩ := hs
  have hN : 0 < N := by linarith only [h.2.1]
  have h₀ : 0 ≤ l.factor N := mul_nonneg l.pos.le (Real.rpow_nonneg hN.le _)
  have h₁ : s.c*s.p ≤ l.relative β N := by
    refine (mul_le_mul hc hp s.positive (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (q.weighted h.1 h.2.1) h₀
  exact ⟨{ s with relative := h₁, additive := he }⟩

end Loss
end Critical.Modes
