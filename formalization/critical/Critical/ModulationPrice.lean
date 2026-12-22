import Critical.ModulationWaves

/-! Scale cancellation in the three terms of the trial identity. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modPriceTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

variable {V J t p : ℝ}

def fee (V B J : ℝ) :=
  4*(1+V) + 16*J*V^2 + 6400*(1+4*J*(1+V)+B)^2

theorem fee_nonneg (hv : 0 ≤ V) (hj : 0 ≤ J) : 0 ≤ fee V B J := by unfold fee; positivity

theorem full_bound (ht : 0 < t) (ha : 0 ≤ A) (hu : A ≤ 1) (hp : 1 ≤ p)
    (hv : 0 ≤ V) (hb : 0 ≤ B) (hj : 0 ≤ J) :
    fullPrice (Real.sqrt t) (V*Real.sqrt A) (A^2/t) (B*A/t) (J*A/t) (400*p^9*t) ≤
      fee V B J*p^9*A^2 := by
  let v := V*Real.sqrt A
  let d := A+4*J*(1+v)+B
  have he : defectPrice v (A^2/t) (B*A/t) (J*A/t) = d*A/t := by
    unfold defectPrice d
    ring
  have he' : v^2 = V^2*A := by unfold v;rw [mul_pow,Real.sq_sqrt ha]
  have hx : v ≤ V := mul_le_of_le_one_right hv
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by rwa [one_pow]⟩)
  have hy : 0 ≤ d := by unfold d v; positivity
  have hd : d ≤ 1+4*J*(1+V)+B :=
    add_le_add (add_le_add hu (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hx) (by positivity))) le_rfl
  have hp' := one_le_pow₀ (n := 9) hp
  have h₁ : 4*(1+v) + 16*J*V^2 ≤ (4*(1+V)+16*J*V^2)*p^9 :=
    (show _ ≤ 4*(1+V)+16*J*V^2 by linarith only [hx]).trans
      (le_mul_of_one_le_right (by positivity) hp')
  have h₂ : 6400*p^9*d^2 ≤ 6400*p^9*(1+4*J*(1+V)+B)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hd 2)
      (mul_nonneg (by norm_num) (zero_le_one.trans hp'))
  change fullPrice (Real.sqrt t) v (A^2/t) (B*A/t) (J*A/t) (400*p^9*t) ≤ _
  rw [fullPrice,Real.sq_sqrt ht.le,he]
  calc
    _ = 4*(1+v)*A^2 + 16*J*v^2*A + 6400*p^9*d^2*A^2 := by field_simp;ring
    _ = (4*(1+v)+16*J*V^2+6400*p^9*d^2)*A^2 := by rw [he'];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((add_le_add h₁ h₂).trans_eq (by unfold fee;ring)) (sq_nonneg _)

end Critical.Trajectory.FirstContact.Outer.Modulation
