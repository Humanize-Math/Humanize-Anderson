import Critical.TransitLockedFlow

noncomputable section
namespace Critical.Shield.Locked
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance transitLockedOrderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 400000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}


private theorem wave : 1 ≤ frequency (fun _ => 1) := by
  refine le_trans ?_ (Finset.single_le_sum (f:=fun i => (gridPoint (2*Real.pi/1)
    (fun _ : Fin 4 => (1:ℤ)) i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4)))
  norm_num [gridPoint]
  linarith only [Real.one_le_pi_div_two,le_abs_self (2*Real.pi)]

private theorem contraction_cube {r : ℝ} (hr : 0 ≤ r) :
    matrixCube ((1-r) • (1:KineticMatrix)) r := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rw [abs_le]
    constructor <;> linarith
  simpa [Matrix.one_apply_ne h] using hr

private theorem contraction_freq (r : ℝ) (k : Grid 4) :
    matrixSymbol ((1-r) • (1:KineticMatrix)) k = 1+(1-r)*frequency k := by
  change 1 + matrixForm _ (periodicFrequency 1 k) =
    1 + (1-r)*squareSum (periodicFrequency 1 k)
  rw [← matrixForm_one]
  simp only [matrixForm,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem identity_cube : matrixCube 1 (1/8) := fun i j => by
  rw [sub_self,abs_zero]
  norm_num

/-- Even on the narrow physical window, the identity frequency is not
ordered below every physical frequency. -/
theorem identity_not_ordered (hd : 0 < δ) (hu : δ ≤ 1/8) :
    ∃ G : KineticMatrix, ∃ hG : matrixCube G (1/8),
      matrixCube G (δ/256) ∧ ¬Frozen.Above (matrixHeat G hG) (matrixHeat 1 identity_cube) := by
  let G := (1-δ/512) • (1:KineticMatrix)
  have hc : matrixCube G (δ/512) := contraction_cube (by positivity)
  have hG : matrixCube G (1/8) := fun i j => (hc i j).trans (by linarith)
  refine ⟨G,hG,(fun i j => (hc i j).trans (by linarith)),?_⟩
  intro he
  let k : Grid 4 := fun _ => 1
  have hh : matrixSymbol 1 k ≤ matrixSymbol G k := he k
  rw [matrixSymbol_one,show massiveFrequency 1 k = 1+frequency k from rfl,
    show G = (1-δ/512) • (1:KineticMatrix) from rfl,contraction_freq] at hh
  linarith only [hh,mul_pos hd (show 0 < frequency k from zero_lt_one.trans_le wave)]

/-- A common symbol cannot meet both relative bounds of the selector
on the entire principal box.  This explains the varying choice outside
the narrow window. -/
theorem no_constant_sector (hu : δ ≤ 1/8) (a : HeatSymbol) :
    ¬∀ G : KineticMatrix, matrixCube G (1/16) → ∀ k,
      (1-δ/32)*matrixSymbol G k ≤ a.ω k ∧ a.ω k ≤ matrixSymbol G k := by
  intro h
  let k : Grid 4 := fun _ => 1
  have hI : matrixCube 1 (1/16) := fun i j => by rw [sub_self,abs_zero]; norm_num
  have hh := (h 1 hI k).1.trans (h _ (contraction_cube (by norm_num : (0:ℝ) ≤ 1/16)) k).2
  rw [matrixSymbol_one,show massiveFrequency 1 k = 1+frequency k from rfl,contraction_freq] at hh
  have hk : 1 ≤ frequency k := wave
  linarith only [hh,hk,hu,mul_le_mul_of_nonneg_right hu (zero_le_one.trans hk)]

end Critical.Shield.Locked
