import PaperAlignment.WavePriceEntry
import PaperAlignment.WaveNodeGrowth

/-! A uniform price for every interpolation of two bounded vectors. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000


namespace Growth

open Single
variable {j k : ℕ} {x : ℝ}

theorem heat_node {r R z : ℝ} {n : ℕ} {b : ℝ}
    (hr : 0 < r) (hd : 0 < R) (h : 2*r^2 ≤ R^2) (hz : 0 < z)
    (hx : 2 ≤ x) (h₁ : 2+((n:ℝ)+1) ≤ x)
    (h₂ : (Nat.factorial 8 : ℝ) * 2^8 ≤ x)
    (hr' : r⁻¹ ≤ x) (hd' : (R^2)⁻¹ ≤ x) (hR : R^2 ≤ 1) (hz' : z⁻¹ ≤ x)
    (hZ : z ≤ 1) :
    nodePrice (heatData n b r R z hr hd h hz (ReadoutHeat.X r)
      (ReadoutHeat.realX r) (ReadoutHeat.C r) (ReadoutHeat.Cpos r) (ReadoutHeat.smooth hr)) ≤
      x^29 := by
  apply node hx
  · change (z/R^2)⁻¹ ≤ x
    rw [inv_div,div_eq_mul_inv]
    exact (mul_le_of_le_one_left (by positivity) hR).trans hz'
  · rw [Data.M]
    change ‖Dzero r R hd h‖ + ((n:ℝ)+1)*(z/R^2) ≤ x^2
    refine (add_le_add (Dzero_norm hd h) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hZ (sq_nonneg _)) (by positivity))).trans ?_
    rw [div_eq_mul_inv,div_eq_mul_inv,one_mul,← add_mul,sq x]
    exact mul_le_mul h₁ hd' (by positivity) (by linarith)
  · change (Nat.factorial 8 : ℝ)*2^8/r^16 ≤ x^17
    rw [div_eq_mul_inv,← inv_pow]
    exact (mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) hr' 16)
      (by positivity) (by linarith)).trans_eq (by ring)

def size (j k : ℕ) := Real.exp (b j * scale k)

theorem basic (j k : ℕ) :
    (radius j k)⁻¹ ≤ size j k ∧ ((upper j k)^2)⁻¹ ≤ size j k ∧
    (upper j k)^2 ≤ 1 ∧ (lowerNode j k)⁻¹ ≤ size j k ∧ lowerNode j k ≤ 1 ∧
    (radius j k)^2 ≤ (upper j k)^2 := by
  have ht : 0 < b j*scale k := mul_pos (by unfold b; positivity) (scale_pos k)
  simp only [radius,upper,lowerNode,size,← Real.exp_nat_mul,← Real.exp_neg,
    Real.exp_le_exp,Real.exp_le_one_iff,iota,Single.beta]
  push_cast
  constructor
  · exact le_of_eq (by ring)
  repeat' apply And.intro
  all_goals linarith only [ht]

theorem grows (j : ℕ) : Tendsto (size j) atTop atTop :=
  Real.tendsto_exp_atTop.comp
    (scale_tendsto.const_mul_atTop (by unfold b; positivity : 0 < b j))

theorem probes (j : ℕ) :
    ∀ᶠ k in atTop, ∀ u v : UnitTorusL2, ‖u‖ ≤ 2 → ‖v‖ ≤ 2 →
      probePrice j k u v ≤ (size j k)^32 := by
  filter_upwards [(grows j).eventually (eventually_ge_atTop 2),
      (grows j).eventually (eventually_ge_atTop (2+((25001:ℝ)+1))),
      (grows j).eventually (eventually_ge_atTop ((Nat.factorial 8:ℝ)*2^8)),
      (grows j).eventually (eventually_ge_atTop (mass 25001))] with k hx h₁ h₂ hm
  obtain ⟨hr,hd,hR,hz,hZ,_⟩ := basic j k
  intro u v hu hv
  unfold probePrice
  dsimp only
  split
  next h =>
    exact pair hx (heat_node (n := 25001) (b := Single.beta j * scale k)
      (Real.exp_pos _) (sq_pos_of_pos (Real.exp_pos _)) h (Real.exp_pos _)
      hx (by push_cast; exact h₁) h₂ hr hd hR hz hZ) hm hu hv
  · exact by positivity

end Growth
end Critical.Waves
