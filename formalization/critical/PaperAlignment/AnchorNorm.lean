import FixedMass.PhysicalHeatCumulant
import PAM4D.StochasticCumulantDerivative

/-! Relative coordinates for the ordinary cumulants in §§T:pref and T:block. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators
local instance anchorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 165000

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
abbrev Ends := UnitTorus × UnitTorus
abbrev Relative (k : ℕ) := Fin (2*k-1) → UnitTorus

/-- Order the ends as left 0, right 0, left 1, right 1, ... . -/
def endpoints (n : ℕ) : (Fin (n+1) × Bool) ≃ Fin (2*(n+1)-1+1) where
  toFun p := ⟨2*p.1.val + if p.2 then 1 else 0, by split <;> omega⟩
  invFun i := (⟨i.val/2, by omega⟩, decide (i.val % 2 = 1))
  left_inv := by
    rintro ⟨i,b⟩
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Prod.mk.injEq,
      Fin.ext_iff, decide_eq_true_eq, decide_eq_false_iff_not] <;> constructor <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    simp only [decide_eq_true_eq]
    split <;> omega

def pairs (z : Relative (n+1)) (i : Fin (n+1)) : Ends :=
  (Fin.cons (α := fun _ => UnitTorus) 0 z (endpoints n (i,false)), Fin.cons (α := fun _ => UnitTorus) 0 z (endpoints n (i,true)))

@[simp] theorem anchored (z : Relative (n+1)) : (pairs z 0).1 = 0 := rfl
@[simp] theorem single (z : Relative 1) : pairs z 0 = (0,z 0) := rfl

theorem triple (z : Relative 3) :
    pairs z 0 = (0,z 0) ∧ pairs z 1 = (z 1,z 2) ∧ pairs z 2 = (z 3,z 4) :=
  ⟨rfl,rfl,rfl⟩

abbrev Kernel (Ω : Type*) := Ends → Ω → ℂ
variable (P : Measure Ω) (V T : Kernel Ω)

/-- Kernels here include the two heat factors, with no power of the radius. -/
def value (z : Relative (n+1)) : ℂ :=
  uvOrderedCumulant P (V ∘ pairs z)

def variation (z : Relative (n+1)) : ℂ :=
  ∑ i : Fin (n+1), uvOrderedCumulant P (update (V ∘ pairs z) i (T (pairs z i)))

theorem smoothed_value {t : ℝ} (ht : 0 < t) (A : Ω → UnitTorusOperator)
    (z : Relative (n+1)) :
    value P (fun p ω => physicalHeatSmoothedKernel ht (A ω) p) z =
    physicalRelativeCumulant P ht (fun _ => A) (endpoints n) z := rfl

def expense (k : ℕ) (r : ℝ) (f : Relative k → ℂ) : ℝ :=
  ordinaryCumulantNorm k r f

def U (r : ℝ) := expense 3 r (variation (n:=2) P V T)

theorem U_formula (r : ℝ) :
    U P V T r = r ^ (-2 : ℤ) * ∫ z : Relative 3,
      (1 + uvVertexDiameter (Fin.cons 0 z) / r)^8 *
        ‖∑ i : Fin 3, uvOrderedCumulant P (update (V ∘ pairs z) i (T (pairs z i)))‖ := rfl

theorem expense_nonneg {r : ℝ} (hr : 0 < r) (k : ℕ) (f : Relative k → ℂ) :
    0 ≤ expense k r f := by
  apply mul_nonneg (zpow_pos hr _).le
  apply integral_nonneg
  intro z
  exact mul_nonneg (by unfold uvScaledExteriorWeight; positivity) (norm_nonneg _)

end Critical.Tangent.Anchored
end
