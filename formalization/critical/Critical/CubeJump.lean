import Critical.CubeSmall

/-! A trace norm estimate for the actual damped jump of a single
cell. Its polynomial factor is independent of the number of cells
and of all other Bernoulli coordinates. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Z : Type} [MeasurableSpace Z] {p : ℕ}

def jump (l : CutLayer Z p) (x : Cells.Mask p) (i : Fin p) (ω : Z) :=
  (l.sample (Function.update x i true)).damped ω -
  (l.sample (Function.update x i false)).damped ω

private theorem reserve (K : ℝ) :
    ∀ᶠ n : ℝ in atTop, (n^24+1)*Real.exp (-(K+25)*n) ≤ Real.exp (-K*n) := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with n hn
  have hp := zero_le_one.trans hn
  have he : n^24 ≤ Real.exp (24*n) := by
    refine (pow_le_pow_left₀ hp ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp n)) 24).trans_eq ?_
    rw [← Real.exp_nat_mul]; norm_num
  have ht := (one_le_pow₀ hn (n := 24))
  have hh : 2 ≤ Real.exp n := by linarith only [hn,Real.add_one_le_exp n]
  refine (mul_le_mul_of_nonneg_right ((show n^24+1 ≤ 2*n^24 by linarith only [ht]).trans
    (mul_le_mul hh he (by positivity) (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem jump_rank (M K : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ n : ℝ in atTop, ∀ {p : ℕ} (l : CutLayer Z p) (b : CellsData Z p), l.M = M →
      l.K = b.K → l.σ = l.t/n^2 →
      Real.exp (-3*n) ≤ Real.sqrt l.t → l.t ≤ 1 →
      (∀ x y, dist x y ≤ Real.sqrt l.t/20 → l.χ (x,y) = 1) →
      ∀ (i : Fin p) (z : UnitTorus), (∀ y, b.label y = i → dist y z ≤ Real.sqrt l.t) →
        ∀ x ω, Nonempty (RankCost (nuc (jump l x i ω)) (n^24) ‖jump l x i ω‖ (Real.exp (-K*n))) := by
  filter_upwards [insertion_rank 1 M (K+25) zero_le_one hM,reserve K,eventually_ge_atTop (1:ℝ)]
    with n hi he hn
  intro p l b hA hB hσ hl hu hc i z hz x ω
  have hw := Real.sqrt_nonneg l.t
  have ht := Real.sq_sqrt l.time.le
  obtain ⟨e⟩ := hi (Real.sqrt l.t) hl (Real.sqrt_le_one.mpr hu) l.pos
    (by rw [ht]; exact hσ) l.measurable l.range hc
    (restricts b i ω hz) hw
    (le_mul_of_one_le_left hw (by rw [one_mul]; exact one_le_pow₀ hn))
  rw [ht,← hA] at e
  have hf : Nonempty (Trace ((l.sample (Function.update x i false)).V ω -
      (l.sample (Function.update x i true)).V ω) (n^24) (Real.exp (-(K+25)*n))) := by
    rw [← neg_sub,insertion b i ω l hB x]
    exact e.neg
  exact damped (l.sample (Function.update x i true)) (l.sample (Function.update x i false))
    rfl ω hf.some le_rfl he

end Critical.Cube
