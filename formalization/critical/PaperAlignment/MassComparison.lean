import PaperAlignment.MassSwitch

/-! Lemma mass. The slope is the slope of the normalized terminal mean,
so the dimensional constant is q / r_f². -/
noncomputable section
namespace Critical.Secant.Mass
open Filter Set Topology MeasureTheory Cap
open scoped NNReal Interval
set_option maxHeartbeats 370000
variable {l r R κ C t x y ε : ℝ} {F : ℝ → ℝ → ℝ}
  {p : Sweep R (Function.uncurry F) (rectangle l r)}
  (h : TerminalEstimate p κ C)
  (hl : ∀ s ∈ Icc (0:ℝ) 1, R < F s l)
  (hr : ∀ s ∈ Icc (0:ℝ) 1, F s r < -R) (ht : t ∈ Icc 0 1)

include h hl hr ht

theorem TerminalEstimate.scaled {q rf c : ℝ} (hq : 0 < q) (hs : 0 < rf) (hc : 0 < c)
    (hk : c * rf^2 / q ≤ κ)
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hu : |F t x| < R) (hv : |F t y| < R) :
    |x-y| ≤ (2*R/c)*q*(rf^2)⁻¹ := by
  have hh := (mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans
    (h.terminal_displacement hl hr ht hx hy hu hv)
  have he := hh.trans ((abs_sub _ _).trans (add_le_add hu.le hv.le))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ hq] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [he]

theorem TerminalEstimate.two_schemes {D : Set (ℝ × ℝ)} {G : ℝ × ℝ → ℝ}
    (p₁ : Sweep R G D) {u : ℝ} (hu : (u,x) ∈ D)
    {q rf c : ℝ} (hq : 0 < q) (hs : 0 < rf) (hc : 0 < c) (hk : c * rf^2 / q ≤ κ)
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hε : 0 ≤ ε)
    (ha : |G (u,x)| + ε < R) (hb : |F t y| < R)
    (hp : p₁.PairedUntil p (u,x) (t,x) ε) :
    p.stop (t,x) = p.last ∧ |F t x - G (u,x)| ≤ ε ∧
    |x-y| ≤ (2*R/c)*q*(rf^2)⁻¹ := by
  obtain ⟨hl',hx',he⟩ := p₁.transfer p hu ⟨ht,Ioo_subset_Icc_self hx⟩ hε ha hp
  exact ⟨hl',he,h.scaled hl hr ht hq hs hc hk hx hy hx' hb⟩

omit ht in
theorem TerminalEstimate.prescribe (ho : l ≤ r) {θ a : ℝ} (hR : 0 < R)
    (hθ : θ < 1) (ha : |a| ≤ θ * R) :
    ∃ m : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L m) ∧
      ∀ s ∈ Icc (0:ℝ) 1, m s ∈ Ioo l r ∧ p.stop (s,m s) = p.last ∧
        p.a ((s,m s),p.last) = a*p.q (s,m s) ∧ F s (m s) = a ∧
        ∀ y ∈ Icc l r, F s y = a → y = m s := by
  have hu := ha.trans_lt (mul_lt_of_lt_one_left hR hθ)
  obtain ⟨m,hm,he⟩ := h.level_graph hu ho
    (fun s hs => (abs_lt.mp hu).2.trans (hl s hs))
    (fun s hs => (hr s hs).trans (abs_lt.mp hu).1)
  refine ⟨m,hm,fun s hs => ?_⟩
  obtain ⟨hi,hz,hy⟩ := he s hs
  have hh : (s,m s) ∈ rectangle l r := ⟨hs,Ioo_subset_Icc_self hi⟩
  obtain ⟨ht',he'⟩ := p.clipped hh hR (show |F s (m s)| ≤ R by rw [hz]; exact hu.le)
  refine ⟨hi,ht',?_,hz,hy⟩
  rw [← ht']
  exact (div_eq_iff (p.positive _ hh).ne').mp (he'.symm.trans hz)

end Critical.Secant.Mass
