import Critical.PivotRegime

/-! A concrete geometry for the shooting argument. The constant in
the block bounds is fixed before the lower threshold on N. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 320000

variable {N A B θ C L t x y g : ℝ} {j k : ℕ}


namespace Regime
variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)

def geometry : Geometry C N (N^θ) where
  J := count N A θ
  s := radius N A θ
  A := N^(1/2000:ℝ)
  a := N^(1/5000:ℝ)
  R := (N^θ)^(1/8:ℝ)
  g := g
  ε := 1/20
  radius _ := p.pos
  ratio _ := h.bounds p
  loss := Real.rpow_nonneg (zero_le_one.trans h.ready.ratio) _
  loss_le := le_rfl
  factor := Real.one_le_rpow h.ready.large (by norm_num)
  fixed := Real.rpow_le_rpow_of_exponent_le h.ready.large (by norm_num)
  inflate i hi := h.inflate (div_pos (p.pos hi) (p.pos hi.le)).le (h.bounds p hi).2.2
  enlarge := by
    rw [← Real.rpow_mul (zero_le_one.trans h.ready.large)]
    exact Real.rpow_le_rpow_of_exponent_le h.ready.large (by linarith only [h.short])
  small := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans h.ready.large)]
    norm_num
  coupling := hg
  weak := h.weak hg hq
  init := ⟨by norm_num,le_rfl⟩

theorem last_radius (hy : y ≤ 0) :
    Real.exp y ≤ Real.exp (A/8)*(h.geometry p hg hq).s (h.geometry p hg hq).J := by
  change _ ≤ _ * radius N A θ (count N A θ)
  rw [radius,if_neg (lt_irrefl _),← Real.exp_add,Real.exp_le_exp]
  linarith only [hy,p.low,p.positive]

end Regime
end Critical.Tangent.Radii
