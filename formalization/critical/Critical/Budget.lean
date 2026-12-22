import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scale hierarchy and activation loss in §§4, 15, T. The rate c₅ and
comparison threshold κ are chosen before the small stopping exponent β. -/
noncomputable section
namespace Critical.Budget

def a : ℝ := 1/100
def tau (v : ℝ) := v/10000

structure Scales (c κ t : ℝ) where
  b : ℝ
  α : ℝ
  ξ : ℝ
  β : ℝ
  intermediate : 0 < b ∧ 100*b < min κ (min (c/2) a)
  projection : 0 < α ∧ α < c/100
  margin : 0 < ξ ∧ ξ < 1 ∧ 4*ξ < t*α
  stopping : 0 < β ∧ β < tau b/10000 ∧ 10*β < ξ ∧ 4*β < tau a/10

theorem choose {c κ t : ℝ} (hc : 0 < c) (hk : 0 < κ) (ht : 0 < t) :
    Nonempty (Scales c κ t) := by
  have ha : 0 < a := by unfold a; norm_num
  let m := min κ (min (c/2) a)
  have hm : 0 < m := lt_min hk (lt_min (by positivity) ha)
  let b := m/200
  let α := c/200
  have hb : 0 < b := by unfold b; positivity
  have hα : 0 < α := by unfold α; positivity
  let ξ := min (1/2) (t*α/8)
  have hξ : 0 < ξ := lt_min (by norm_num) (by positivity)
  have hb' : 0 < tau b := div_pos hb (by norm_num)
  have ha' : 0 < tau a := div_pos ha (by norm_num)
  let β := min (tau b/20000) (min (ξ/20) (tau a/80))
  have hβ : 0 < β := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have h₁ : β ≤ tau b/20000 := min_le_left _ _
  have h₂ : β ≤ ξ/20 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : β ≤ tau a/80 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨⟨b,α,ξ,β,⟨hb,by change 100 * (m / 200) < m; linarith⟩,
    ⟨hα,by unfold α; linarith⟩,
    ⟨hξ,by linarith [show ξ ≤ 1/2 from min_le_left _ _],
      by linarith [show ξ ≤ t*α/8 from min_le_right _ _]⟩,
    ⟨hβ,by linarith,by linarith,by linarith⟩⟩⟩

/-- The two inequalities needed simultaneously by the spectral
Markov bound at each cutoff and by transport of the frequency band.
Only the rate c of the law, independent of the final small β, enters. -/
theorem Scales.tail {c κ t : ℝ} (p : Scales c κ t) :
    ∃ a : ℝ, 0 < a ∧ 5*p.β+a ≤ p.ξ ∧
      4*p.ξ < 2*t*p.α ∧ 32*p.α+a ≤ c/2 := by
  have hc : 0 < c := by linarith only [p.projection.1,p.projection.2]
  have hx := p.margin.1
  refine ⟨min (p.ξ/2) (c/8),lt_min (by positivity) (by positivity),?_,?_,?_⟩
  · linarith only [p.stopping.2.2.1, min_le_left (p.ξ/2) (c/8)]
  · linarith only [hx,p.margin.2.2]
  · linarith only [hc,p.projection.2,min_le_right (p.ξ/2) (c/8)]

/-- N is the dyadic index, D = log(1/w). The O(1) radius defect is
allowed to consume vN/20 in this explicit finite version. -/
theorem activation {N n L v β x t D p : ℝ}
    (hN : 4 ≤ N) (hn : n ≤ 2*N+1) (hL : 0 ≤ L) (hL' : L ≤ n+1)
    (hb : 0 < β) (hv : β ≤ v) (hx : |x| ≤ 2*β/1000)
    (hD : v*N ≤ D) (hw : D - v*N/20 ≤ L*(1-t))
    (hp : 0 ≤ p) (hact : p ≤ Real.exp (-(8/3)*(49/50)*L*(1+x-t))) :
    Real.exp (2*D) * p ^ (19/20 : ℝ) ≤ Real.exp (-(v/10)*n) := by
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp hact (by norm_num : (0 : ℝ) ≤ 19/20)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  have hpos := hb.trans_le hv
  have hN' : 0 < N := by linarith
  have hdiff : -(v*N)/200 ≤ L*x := by
    have hu := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hL
    have hu' := mul_le_mul_of_nonneg_right
      (show L ≤ (5/2)*N by linarith) hpos.le
    linarith only [hu, hu', mul_le_mul_of_nonneg_left hv hL]
  have hu := mul_le_mul_of_nonneg_left (show n ≤ 3*N by linarith) hpos.le
  linarith only [hD,hw,hdiff,hu,mul_pos hpos hN']

theorem activation_radius {N n L v β x t w p : ℝ}
    (hN : 4 ≤ N) (hn : n ≤ 2*N+1) (hL : 0 ≤ L) (hL' : L ≤ n+1)
    (hb : 0 < β) (hv : β ≤ v) (hx : |x| ≤ 2*β/1000)
    (hw : 0 < w) (hs : w ≤ Real.exp (-v*N))
    (hr : Real.log (1/w) - v*N/20 ≤ L*(1-t))
    (hp : 0 ≤ p) (hact : p ≤ Real.exp (-(8/3)*(49/50)*L*(1+x-t))) :
    (w^2)⁻¹ * p ^ (19/20 : ℝ) ≤ Real.exp (-(v/10)*n) := by
  have hd : v*N ≤ Real.log (1/w) := by
    rw [one_div, Real.log_inv]
    linarith [(Real.log_le_iff_le_exp hw).mpr hs]
  have he : Real.exp (2 * Real.log (1/w)) = (w^2)⁻¹ := by
    rw [two_mul, Real.exp_add, Real.exp_log (by positivity), one_div, ← inv_pow, sq]
  rw [← he]
  exact activation hN hn hL hL' hb hv hx hd hr hp hact

/-- Uniform in the stopping exponent at the comparison radius s. -/
theorem variation_margin : 8*a < (1-a)/4 := by unfold a; norm_num

end Critical.Budget
