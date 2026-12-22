import Critical.AverageEntry

/-! Polarization of a bounded complex form without a symmetry assumption.
All four diagonal tests have norm at most one. -/
noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

def diag (A : UnitTorusOperator) (f : UnitTorusL2) := ‖⟪f,A f⟫_ℂ‖

def half (x y : UnitTorusL2) := (2:ℂ)⁻¹ • (x+y)

theorem half_norm {x y : UnitTorusL2} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖half x y‖ ≤ 1 := by
  rw [half,norm_smul,norm_inv,Complex.norm_ofNat]
  linarith only [norm_add_le x y,hx,hy]

theorem polar (A : UnitTorusOperator) (x y : UnitTorusL2) :
    ‖⟪x,A y⟫_ℂ‖ ≤ diag A (half x y) + diag A (half x (-y)) +
      (diag A (half x (Complex.I • y)) + diag A (half x (-(Complex.I • y)))) := by
  let f (z : UnitTorusL2) := ⟪half x z,A (half x z)⟫_ℂ
  have he : ⟪x,A y⟫_ℂ = (f y - f (-y)) -
      Complex.I * (f (Complex.I • y) - f (-(Complex.I • y))) := by
    simp only [f,half,map_smul,map_add,map_neg,inner_smul_left,inner_smul_right,
      inner_add_left,inner_add_right,inner_neg_left,inner_neg_right,map_inv₀,
      map_ofNat,Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
  rw [norm_mul,Complex.norm_I,one_mul]
  exact norm_sub_le _ _

def Average (A : ℝ → UnitTorusOperator) (B : ℝ) :=
  ∀ x : UnitTorusL2, ‖x‖ ≤ 1 →
    (∫ t in Set.Icc (-1:ℝ) 1, diag (A t) x) ≤ B

variable {A : ℝ → UnitTorusOperator} {B : ℝ}

theorem int_entry (hc : Continuous A) (x y : UnitTorusL2) :
    IntegrableOn (fun t => ‖⟪x,A t y⟫_ℂ‖) (Set.Icc (-1:ℝ) 1) :=
  (continuous_const.inner (hc.clm_apply continuous_const)).norm.continuousOn.integrableOn_Icc

theorem Average.pair (h : Average A B) (hc : Continuous A)
    {x y : UnitTorusL2} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (∫ t in Set.Icc (-1:ℝ) 1, ‖⟪x,A t y⟫_ℂ‖) ≤ 4*B := by
  let q := Complex.I • y
  have hq : ‖q‖ ≤ 1 := by simpa [q,norm_smul] using hy
  let m (v : UnitTorusL2) (t : ℝ) := diag (A t) (half x v)
  have hi (v) : IntegrableOn (m v) (Set.Icc (-1:ℝ) 1) := int_entry hc _ _
  refine (integral_mono (int_entry hc x y)
    (((hi y).add (hi (-y))).add ((hi q).add (hi (-q)))) (fun t => polar (A t) x y)).trans ?_
  rw [integral_add' ((hi y).add (hi (-y))) ((hi q).add (hi (-q))),
    integral_add' (hi y) (hi (-y)),integral_add' (hi q) (hi (-q))]
  rw [show 4*B = B+B+(B+B) by ring]
  exact add_le_add (add_le_add (h _ (half_norm hx hy)) (h _ (half_norm hx (show ‖-y‖ ≤ 1 by rwa [norm_neg]))))
    (add_le_add (h _ (half_norm hx hq)) (h _ (half_norm hx (show ‖-q‖ ≤ 1 by rwa [norm_neg]))))

end Critical.LocalAverage
