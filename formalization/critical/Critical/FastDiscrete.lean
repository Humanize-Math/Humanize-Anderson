import Critical.FastRiccati

/-! Reconstruction of a continuous comparison trajectory from
discrete data. The error on the open arcs is zero. -/
noncomputable section
namespace Critical.LinearFlow.Compare
open Set MeasureTheory
set_option maxHeartbeats 420000

structure Data where
  n : ℕ
  time : ℕ → ℝ
  b : ℕ → ℝ
  v : ℕ → ℝ
  q : ℝ
  d : ℝ
  e : ℝ

namespace Data
variable (p : Data) {N K ε : ℝ}

def cost (j : ℕ) :=
  |p.b (j+1) - advance p.d (p.b j) (p.time j) (p.time (j+1))| +
  |p.v (j+1) - push p.d p.e (p.b j) (p.v j) (p.time j) (p.time (j+1))|

structure Test (K N ε : ℝ) : Prop where
  positive : 0 < p.q
  drift : 0 < p.d
  large : 1 ≤ K
  rate : p.d ≤ K
  inverse : 1/p.d ≤ K
  derivative : |p.e| ≤ K
  order : ∀ j < p.n, p.time j ≤ p.time (j+1)
  pos : ∀ j ≤ p.n, 0 < p.b j
  lower : ∀ j ≤ p.n, 1/p.b j ≤ K/p.q
  upper : ∀ j < p.n, 2*p.b j ≤ K*p.q
  short : ∀ j < p.n, p.d*p.b j*(p.time (j+1)-p.time j) ≤ 1/2
  duration : p.q*(p.time p.n - p.time 0) ≤ K
  initial : |p.v 0| ≤ K*p.q
  error : (∑ j ∈ Finset.range p.n, p.cost j) ≤ K*p.q*ε
  scale : 1/p.q ≤ K*N

namespace Test
variable {p} (h : p.Test K N ε) {j : ℕ} {t : ℝ}

include h in
theorem away (hj : j < p.n) (ht : t ∈ Icc (p.time j) (p.time (j+1))) :
    0 < denom p.d (p.b j) (p.time j) t :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (denom_range h.drift (h.pos _ hj.le) (h.short _ hj) ht).1

def path : Path where
  n := p.n
  time := p.time
  b j := advance p.d (p.b j) (p.time j)
  v j := push p.d p.e (p.b j) (p.v j) (p.time j)
  R _ _ := 0
  S _ _ := 0
  q := p.q
  d := p.d
  e := p.e
  B := K*p.q
  positive := h.positive
  drift := h.drift
  large := mul_pos (zero_lt_one.trans_le h.large) h.positive
  order := h.order
  last := (advance_start _ _ _).symm ▸ h.pos p.n le_rfl
  variance j hj _ ht := by
    obtain ⟨hl,hu⟩ := flow_range h.drift (h.pos _ hj.le) (h.short _ hj) ht
    exact ⟨(h.pos _ hj.le).trans_le hl,hu.trans (h.upper _ hj)⟩
  regular _ _ := ⟨continuousOn_const,continuousOn_const⟩
  ordinary _ hj _ ht := by rw [add_zero]; exact advance_derivative (h.away hj ht)
  tangent _ hj _ ht := by rw [add_zero]; exact push_derivative (h.away hj ht) _ _

theorem point (j : ℕ) : h.path.X j = p.b j := advance_start _ _ _
theorem mark (j : ℕ) : h.path.V j = p.v j := push_start _ _ _ _ _

theorem loss (j : ℕ) : h.path.cost j = p.cost j := by
  have he : h.path.smooth j = 0 := by simp [Path.smooth,path]
  rw [Path.cost,he,zero_add,Path.jump,h.point,h.mark]
  rfl

theorem bounds : h.path.Bounds K N ε := by
  refine ⟨h.large,h.rate,h.inverse,h.derivative,le_rfl,?_,?_,h.duration,?_,?_,h.scale⟩
  · intro j hj t ht
    have hh := (flow_range h.drift (h.pos _ hj.le) (h.short _ hj) ht).1
    exact (one_div_le_one_div_of_le (h.pos _ hj.le) hh).trans (h.lower _ hj.le)
  · rw [h.point]; exact h.lower _ le_rfl
  · rw [h.mark]; exact h.initial
  rw [Path.error]
  simp_rw [h.loss]
  exact h.error

end Test
end Data
end Critical.LinearFlow.Compare

