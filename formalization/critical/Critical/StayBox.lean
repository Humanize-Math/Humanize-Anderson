import Critical.LowProject
import Critical.StayBudget
import Critical.TensorMatrix

/-!
# The low Fourier modes at first contact

Cut off the free massive energy at 1/g. The omitted frequencies pay
for the test tail. On the retained frequencies the scaled elliptic
energy is bounded by the gap budget, uniformly over the matrix cube.
-/
noncomputable section
namespace Critical.Stay
open PAM4D Filter Topology Modes Trajectory.FirstContact

def lowBox (g : ℝ) : Finset (Grid 4) := LowProject.modes ((1-g)/g)

theorem mem_lowBox {g : ℝ} (hg : 0 < g) {k : Grid 4} :
    k ∈ lowBox g ↔ 1 + frequency k ≤ g⁻¹ := by
  rw [lowBox,LowProject.mem_modes,sub_div,div_self hg.ne',one_div,
    le_sub_iff_add_le,add_comm]

theorem lowBox_high {g : ℝ} (hg : 0 < g) :
    ∀ k ∉ lowBox g, g⁻¹ ≤ 1 + frequency k := by
  intro k hk
  exact (lt_of_not_ge (mt (mem_lowBox hg).mpr hk)).le

theorem lowBox_symbol {S g : ℝ} (hg : 0 < g) (hu : g ≤ 1/2)
    (hs : 0 < S) (hS : S ≤ g^4) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) {k : Grid 4} (hk : k ∈ lowBox g) :
    |S*matrixSymbol G k| ≤ g^2 := by
  have hp : 0 < matrixSymbol G k := (matrixHeat G hG).pos k
  have hv : matrixSymbol G k ≤ 1 + 2 * frequency k := (matrixHeat G hG).upper k
  have he : matrixSymbol G k ≤ 2*g⁻¹ := by
    linarith only [hv,(mem_lowBox hg).mp hk]
  rw [abs_of_pos (mul_pos hs hp)]
  refine (mul_le_mul hS he hp.le (by positivity)).trans ?_
  rw [show g^4*(2*g⁻¹) = g^2*(2*g) by field_simp; ring]
  exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hu])

theorem lowBox_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {N S : ℝ}, (g^2)⁻¹ ≤ N → 0 < S → S ≤ Real.exp (-2*δ*N) →
      ∀ {G : KineticMatrix}, matrixCube G (1/8) →
        ∀ k ∈ lowBox g, |S*matrixSymbol G k| ≤ g^2 := by
  filter_upwards [stays_budget zero_lt_one hd,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with g hb hg hu
  intro N S hn hs he G hG k hk
  exact lowBox_symbol hg hu.le hs (he.trans (hb N hn).2.1) hG hk

theorem lowBox_card :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ((lowBox g).card:ℝ) ≤ 81*(g⁻¹)^2 := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1/17 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with g hg hu
  change 0 < g at hg
  have hl : 16 ≤ (1-g)/g := (le_div_iff₀ hg).mpr (by linarith only [hu])
  have he : (1-g)/g ≤ g⁻¹ := by
    rw [sub_div,div_self hg.ne',one_div]
    exact sub_le_self _ zero_le_one
  exact (LowProject.modes_card hl).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith only [hl]) he 2) (by norm_num))

end Critical.Stay
