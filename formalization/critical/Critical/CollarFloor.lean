import Critical.SeedPaint

/-! The half time lies above the exponential floor needed for the
unit damping estimate, uniformly over all layers of the mesh. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
variable {L B β N n τ : ℝ} {i : Cutoff} {s : Setup β}

theorem micro_floor (hl : 0 ≤ L) (hb : 0 < B) (hn : 16*(L+B+1)+2 ≤ n)
    (he : (⌊i.length⌋₊:ℝ) = n) :
    Real.exp (-5*n) ≤ micro L B i/2 := by
  have hh : 16*(L+B+1) ≤ Real.exp (3*n-2) := by
    linarith only [hn,Real.add_one_le_exp (3*n-2),hl,hb]
  rw [micro,he,le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_div_iff₀ (by positivity)]
  have he' := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-5*n)).le
  rw [← Real.exp_add,show -5*n+(3*n-2) = -2*(n+1) by ring] at he'
  convert he' using 1
  ring

theorem floor_bounds (n w : ℝ) (hn : 0 ≤ n) (hw : 0 ≤ w)
    (hl : Real.exp (-5*n) ≤ w^2) :
    Real.exp (-3*n) ≤ w ∧ (w^2)⁻¹ ≤ Real.exp (5*n) := by
  constructor
  · apply le_of_sq_le_sq _ hw
    rw [sq,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [hn])).trans hl
  · rw [show -5*n = -(5*n) by ring,Real.exp_neg] at hl
    exact (inv_le_comm₀ (Real.exp_pos _) ((inv_pos.mpr (Real.exp_pos _)).trans_le hl)).mp hl

theorem width_bounds {t : ℝ} (ht : 0 < t) :
    Real.sqrt (t/2) ≤ Real.sqrt t ∧ Real.sqrt t ≤ 2*Real.sqrt (t/2) := by
  refine ⟨Real.sqrt_le_sqrt (by linarith only [ht]),?_⟩
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith only [ht]⟩

theorem tail_room (s : Setup β) (J : ℝ) (hJ : 0 < J) :
    ∀ᶠ N in atTop, ∀ {τ n : ℝ} (r : Mesh s N τ), 0 ≤ n → n ≤ 2*N →
      ∀ j ≤ r.k, J*n*Real.sqrt (r.t j) ≤ 1 := by
  have hb := s.beta
  filter_upwards [eventually_ge_atTop (8*J/β^2),eventually_ge_atTop (0:ℝ)] with N h hN
  intro τ n r hn hn' j hj
  have ht := (div_le_iff₀ (sq_pos_of_pos hb)).mp h
  have hh : J*n ≤ Real.exp (β*N) := by
    have hy := mul_le_mul_of_nonneg_right ht hN
    have he := Real.add_one_le_exp (β*N/2)
    have hl := pow_le_pow_left₀ (show 0 ≤ β*N/2 by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans he) 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at hl
    nlinarith only [hy,mul_le_mul_of_nonneg_left hn' hJ.le,hl]
  have hw : Real.sqrt (r.t j) ≤ Real.exp (-β*N) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,show -β*N + -β*N = -2*β*N by ring]
    exact r.last j hj
  refine (mul_le_mul hh hw (Real.sqrt_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show β*N + -β*N = 0 by ring,Real.exp_zero]

end Critical.Collar
