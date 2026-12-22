import Critical.JointGap
import Critical.NodeReadout

/-! Absolute normalization in (UN). The second compact coordinate
can store a single physical reading, including its value at the base
mass. Taking differences takes place after this recording. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

namespace Record.Box

/-- Every scalar in the stated range is representable with the same
physical point. This also covers a zero normalization scale. -/
theorem represents (z : Box) {M a : ℝ} (ha : |a| ≤ M) :
    ∃ b : Box, b.reading M = a ∧
      ∀ (j : ℕ) (L : ℝ) (hl : 0 ≤ L), b.point j L hl = z.point j L hl := by
  have hm := (abs_nonneg a).trans ha
  rcases hm.eq_or_lt with h|h
  · subst M
    exact ⟨z,by rw [reading,mul_zero,(abs_eq_zero.mp (le_antisymm ha (abs_nonneg a)))],
      fun _ _ _ => rfl⟩
  have hh : |a/M| ≤ 1 := by rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]; exact ha
  exact ⟨(z.1,⟨a/M,abs_le.mp hh⟩,z.2.2),div_mul_cancel₀ _ h.ne',fun _ _ _ => rfl⟩

end Record.Box

namespace Readout.Schedule
variable {c : ℝ} (s : Schedule c) (j : ℕ)
  {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
  {δ : ℝ} (R : Z → Operator)

def absolute (δ : ℝ) :=
  (s.β*scale j)^(1/4:ℝ) * ((4+4/(5*δ)) * Real.exp (2*s.β*scale j))

/-- A single normalization works for all fixed clipping choices, even
when their gap constants and exponential comparison rates vary. -/
def boxScale :=
  (s.β*scale j)^(1/4:ℝ) * (scale j * Real.exp (2*s.β*scale j)) + scale j

theorem boxScale_eventually (δ H : ℝ) {a : ℝ} (ha : 0 < a) (hh : 0 ≤ H) :
    ∀ᶠ k in atTop, ∀ x y : ℝ, |x| ≤ s.absolute k δ →
      |y-x| ≤ H*Real.exp (-a*scale k) → |y| ≤ s.boxScale k := by
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (4+4/(5*δ))),
    scale_tendsto.eventually (eventually_ge_atTop H)] with k hk hH
  intro x y hx hy
  have hl := scale_pos k
  have hb := s.positive.trans s.damping
  have he : Real.exp (-a*scale k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ha]) hl.le)
  rw [show y = x+(y-x) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hx.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le) (by positivity)))
    (hy.trans ((mul_le_of_le_one_right hh he).trans hH)))

theorem kernel_range :
    (s.d j)^2/2 ≤ (s.data j).K ∧ (s.data j).K ≤ (s.d j)^2 := by
  rw [s.K_formula]
  apply Parameters.kernel_bounds (sq_pos_of_pos (s.hd j))
  have ht := mul_pos (s.positive.trans s.damping) (scale_pos j)
  rw [d,← Real.exp_nat_mul,Real.exp_le_one_iff]
  push_cast
  linarith only [ht]

private theorem scalar_bound {u k x : ℝ} (hu : 0 < u) (hd : 0 < δ)
    (hk : u/2 ≤ k) (hu' : k ≤ u) (hx : |x| ≤ u/((10*δ)/2)) :
    |k⁻¹^2*(x-k)| ≤ (4+4/(5*δ))*u⁻¹ := by
  have hp := (half_pos hu).trans_le hk
  have hi : k⁻¹ ≤ 2/u := by
    rw [← one_div,div_le_div_iff₀ hp hu]
    linarith only [hk]
  have he := (abs_sub x k).trans (add_le_add hx ((abs_of_pos hp).trans_le hu'))
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hi 2) he
    (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem absolute_bound (hd : 0 < δ)
    (hb : ∀ z, ‖R z‖ ≤ (s.d j)^2/((10*δ)/2)) :
    |-((s.β*scale j)^(1/4:ℝ))*s.physicalMean j μ R| ≤ s.absolute j δ := by
  have hu := sq_pos_of_pos (s.hd j)
  have hx : |∫ z, (⟪zeroMode,R z zeroMode⟫_ℂ).re ∂μ| ≤ (s.d j)^2/((10*δ)/2) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (s.d j)^2/((10*δ)/2))
      (ae_of_all _ fun z => ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact (entry_le zeroMode_unit (R z)).trans (hb z)
  have h := scalar_bound hu hd (s.kernel_range j).1 (s.kernel_range j).2 hx
  have hr : ((s.d j)^2)⁻¹ = Real.exp (2*s.β*scale j) := by
    rw [d,← Real.exp_nat_mul,← Real.exp_neg]
    push_cast
    ring_nf
  rw [s.K_formula,hr] at h
  have ht := (mul_pos (s.positive.trans s.damping) (scale_pos j)).le
  have hh := Real.rpow_nonneg ht (1/4:ℝ)
  rw [abs_mul,abs_neg,abs_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left h hh

/-- A useful compatibility check on a proposed marked response. -/
theorem response_bound (hd : 0 < δ)
    (hb : ∀ z, ‖R z‖ ≤ (s.d j)^2/((10*δ)/2)) :
    (s.data j).K⁻¹^2 * (∫ z, ‖R z zeroMode‖^2 ∂μ) ≤ (2/(5*δ))^2 := by
  have hu := sq_pos_of_pos (s.hd j)
  have hk := (s.kernel_range j).1
  have hp := (half_pos hu).trans_le hk
  have hi : (∫ z, ‖R z zeroMode‖^2 ∂μ) ≤ ((s.d j)^2/((10*δ)/2))^2 := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ((s.d j)^2/((10*δ)/2))^2)
      (ae_of_all _ fun z => ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((R z).le_opNorm zeroMode).trans (by rw [zeroMode_unit,mul_one]; exact hb z)) _
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_inv_mul,div_le_iff₀ hp,div_le_iff₀ (by positivity : 0 < (10*δ)/2)]
  exact (show (s.d j)^2 ≤ 2*(s.data j).K by linarith only [hk]).trans_eq
    (by field_simp; ring)

end Readout.Schedule

namespace Shield.Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)
  (r : Mesh q.setup (scale j) (micro (L+1) B p.i))

theorem recordedValue_bound (hn : 0 < (⌊p.i.length⌋₊:ℝ)) (hl : 0 ≤ L) (hb : 0 < B)
    (h : Available W φ d q m p B) (hv : RecordValid d q p) :
    |recordedValue W φ d q m p r hn| ≤ d.s.absolute j q.δ := by
  obtain ⟨R,_,hi,_,he⟩ :=
    m.rawValue W φ d.s j p.i r p.c p.kinetic hn (matrixCube_of_upper p.symm p.cube)
      (add_nonneg hl zero_le_one) hb (point_mass p.size.length p.mass) h.range.grid.fits rfl
      (principal_of_valid d q p hv) h.range.grid.good hv.1
  exact (congrArg (fun x : ℝ => |x|) he).trans_le
    (d.s.absolute_bound j (supply P) R q.pos (fun z => (hi z).2))

end Shield.Method
end Critical
