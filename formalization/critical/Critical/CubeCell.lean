import Critical.CubePolynomial
import Critical.CubeTrace

/-! Flipping a single Bernoulli coordinate changes the potential by
the actual local insertion. Both resolvent factors are evaluated on
the same realization, without restricting any other coordinate. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ}
  (b : CellsData Z n) (i : Fin n) (ω : Z)

def single := b.K (fun j => decide (j = i)) ω

theorem single_ae (u : UnitTorusL2) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), single b i ω u x =
      if b.label x = i then (b.m ω x:ℂ)*u x else 0 := by
  filter_upwards [b.apply_ae (fun j => decide (j = i)) ω u] with x hx
  simpa only [single,decide_eq_true_eq] using hx

theorem restricts {z : UnitTorus} {R : ℝ} (h : ∀ x, b.label x = i → dist x z ≤ R) :
    Restricts (single b i ω) z R := by
  refine ⟨(b.mask _ ω).norm_le,fun u => ?_⟩
  filter_upwards [single_ae b i ω u] with x hx
  rw [hx]
  split
  next hi =>
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (b.range ω x).1]
    exact ⟨mul_le_of_le_one_left (norm_nonneg _) (b.range ω x).2,
      fun he => False.elim (not_le_of_gt he (h x hi))⟩
  next => exact ⟨by rw [norm_zero]; exact norm_nonneg _,fun _ => rfl⟩

theorem flip (x : Cells.Mask n) :
    b.K (Function.update x i true) ω - b.K (Function.update x i false) ω = single b i ω := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  rw [ContinuousLinearMap.sub_apply]
  filter_upwards [Lp.coeFn_sub (b.K (Function.update x i true) ω u)
    (b.K (Function.update x i false) ω u),b.apply_ae (Function.update x i true) ω u,
    b.apply_ae (Function.update x i false) ω u,single_ae b i ω u] with y he h₁ h₂ hs
  rw [he,Pi.sub_apply,h₁,h₂,hs]
  by_cases h : b.label y = i
  · have ht : Function.update x i true (b.label y) = true := by rw [h]; exact Function.update_self ..
    have hf : Function.update x i false (b.label y) = false := by rw [h]; exact Function.update_self ..
    rw [if_pos ht,if_neg (by rw [hf]; decide : Function.update x i false (b.label y) ≠ true),if_pos h,sub_zero]
  · simp [Function.update_of_ne h,h]

theorem insertion (l : CutLayer Z n) (h : l.K = b.K) (x : Cells.Mask n) :
    (l.sample (Function.update x i true)).V ω - (l.sample (Function.update x i false)).V ω =
      (l.M/l.t) • (l.Φ.adjoint * (single b i ω * l.Φ)) := by
  change (l.start.V ω + l.U _ ω) - (l.start.V ω + l.U _ ω) = _
  rw [add_sub_add_left_eq_sub,CutLayer.U,CutLayer.U,h,Screen.correction,Screen.correction,
    ← smul_sub,← sub_mul,← mul_sub,flip,Complex.coe_smul,mul_assoc]

end Critical.Cube
