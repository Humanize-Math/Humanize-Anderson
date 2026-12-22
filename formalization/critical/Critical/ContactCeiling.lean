import Critical.ContactPatch
import Critical.NodePower
import Critical.CollarGrid

/-! Polynomial cost of the scalar test uniformly in the tile
and in the stopping layer. Only the original coupling occurs here. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

open Collar Seed

variable {β D δ K N R n g L B : ℝ} {i : Cutoff} {f : UnitTorusL2}

theorem score_nonneg (hD : 0 ≤ D) (hd : 0 < δ) (hg : 0 < g) :
    0 ≤ scoreCost f D δ n g := by
  have := Node.multiplier_nonneg hd hD
  unfold scoreCost probeCost
  positivity

theorem scalar_allowance (f : UnitTorusL2) (hD : 0 ≤ D) (hd : 0 < δ)
    (hr : 0 < R) (hk : 88 ≤ K) :
    ∀ᶠ N in atTop, ∀ {g n : ℝ}, 0 < g → g⁻¹ ≤ n → n ≤ 2*N →
      11 * scoreCost f D δ n g * Node.overlap R N * ((g^5)⁻¹)^2 ≤ K*N^K := by
  let F := 88*probeCost f*Node.multiplier D δ*2^83*(2*R+1)^4
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop F] with N hN h g n hg hn hu
  have ha := Node.multiplier_nonneg hd hD
  have hp : 0 ≤ probeCost f := sq_nonneg _
  have hn' := (inv_pos.mpr hg).le.trans hn
  have hs : (g^5)⁻¹ ≤ (2*N)^5 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (hn.trans hu) 5
  have ho' := (Node.overlap_pos hr (zero_lt_one.trans_le hN)).le
  have ho : Node.overlap R N ≤ ((2*R+1)*N)^4 := by
    unfold Node.overlap
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hN]) 4
  calc
    _ ≤ 11 * (probeCost f * (Node.multiplier D δ * (2*N)^58 * (2*(2*N)^5)^3)) *
          ((2*R+1)*N)^4 * ((2*N)^5)^2 := by
      unfold scoreCost
      gcongr
    _ = F*N^87 := by unfold F; ring
    _ ≤ N*N^87 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = N^88 := by ring
    _ ≤ N^K := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num; exact hk)
    _ ≤ K*N^K := le_mul_of_one_le_left (by positivity) (by linarith only [hk])

theorem small_floor (hl : 0 ≤ L) (hb : 0 < B) :
    ∀ᶠ n in atTop, ∀ {i : Cutoff}, (⌊i.length⌋₊:ℝ) = n →
      ∀ {t g : ℝ}, 0 < g → g⁻¹ ≤ n → micro L B i/2 ≤ t →
        t⁻¹ * (g^5)⁻¹ ≤ Real.exp (5*n) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5:ℝ) 1
    zero_lt_one).eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hh,eventually_ge_atTop (16*(L+B+1)+2)] with n hn h i he t g hg hu ht
  have ha : Real.exp (-4*n) ≤ micro L B i/2 := by
    have hx : 16*(L+B+1) ≤ Real.exp (2*n-2) := by
      linarith only [h,Real.add_one_le_exp (2*n-2),hl,hb]
    rw [micro,he,le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ (by positivity)]
    have he' := mul_le_mul_of_nonneg_left hx (Real.exp_pos (-4*n)).le
    rw [← Real.exp_add,show -4*n+(2*n-2) = -2*(n+1) by ring] at he'
    convert he' using 1
    ring
  have hu' : (g^5)⁻¹ ≤ Real.exp n := by
    rw [← inv_pow]
    refine (pow_le_pow_left₀ (by positivity) hu 5).trans ?_
    change n^(5:ℝ)*Real.exp (-1*n) < 1 at hn
    rw [neg_one_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at hn
    rw [← Real.rpow_natCast,show ((5:ℕ):ℝ) = 5 by norm_num]
    exact hn.le
  refine (mul_le_mul (inv_anti₀ (Real.exp_pos _) (ha.trans ht)) hu'
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_neg,← Real.exp_add]
  ring_nf

end Critical.Trajectory.FirstContact
