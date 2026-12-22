import Critical.TransitArcCellRemainder
import Critical.TransitArcLegFlat

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

open Trajectory.Body
local instance arcLegTiltStepOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}


def stripValue (t : ℝ) (a : Coordinates.Kinetic) (k : I) :=
  refShift t a k * Real.exp (2*stripRate flatLeg t k)

def stripError (t : ℝ) (a L : Coordinates.Kinetic) (h : ℝ) (k : I) :=
  h⁻¹*(stripValue t (a + h • L) k - stripValue t a k) - stripSymbol flatLeg t a L k

theorem stripError_eq (t : ℝ) (a L : Coordinates.Kinetic) (h : ℝ) (k : I) :
    stripError t a L h k =
      (h⁻¹*(refShift t (a + h • L) k - refShift t a k) - slopeAt t a L k) *
        Real.exp (2*stripRate flatLeg t k) := by
  unfold stripError stripValue stripSymbol
  ring

theorem stripError_large (ht : 0 < t) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1/32) (k : I) :
    |h⁻¹*(refShift t (a + h • L) k - refShift t a k) - slopeAt t a L k| ≤
      4096/t * freeHeatSymbol (t/4) (massiveFrequency 1 k) := by
  let f := fun u : ℝ => refSymbol (a+u • L) k
  let F := fun u : ℝ => refShift t (a+u • L) k
  let D := fun u : ℝ => slopeAt t (a+u • L) L k
  have hc (s : ℝ) (hs : s ∈ Icc (0:ℝ) h) : ‖a+s • L‖ ≤ 1/8 :=
    arc_line_size ha hl ⟨hs.1,hs.2.trans hu⟩
  have hf (s : ℝ) : HasDerivAt f (metricSymbol L k) s := by
    unfold f
    simp_rw [symbol_add]
    simpa only [one_mul] using (((hasDerivAt_id' s).mul_const (metricSymbol L k)).const_add
      (refSymbol a k))
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) h) : HasDerivAt F (D s) s :=
    corrSlope_deriv ht (refSymbol_pos (hc s hs) k) (hf s)
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope F D hh
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  rw [sub_zero] at he
  have h₁ : D v = h⁻¹*(refShift t (a + h • L) k - refShift t a k) := by
    rw [he,div_eq_inv_mul]
    simp only [F,zero_smul,add_zero]
  have h₂ : D 0 = slopeAt t a L k := by simp only [D,zero_smul,add_zero]
  have hb (u : ℝ) (hu : u ∈ Icc (0:ℝ) h) : |D u| ≤ 8*cap t k := by
    refine (slopeAt_bound ht (hc u hu) L k).trans ?_
    have hp : 0 ≤ cap t k := by unfold cap freeHeatSymbol; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hl) hp
  rw [← h₁,← h₂]
  refine (abs_sub _ _).trans ((add_le_add (hb v (Ioo_subset_Icc_self hv))
    (hb 0 ⟨le_rfl,hh.le⟩)).trans ?_)
  rw [cap,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right ht]
  norm_num

theorem stripError_bound {u : ℝ} (ht : 0 < t) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1/32) (hh₂ : u^2 = h) (hp : 0 ≤ u) (k : I) :
    |stripError t a L h k| ≤ 4096/t*u * freeHeatSymbol (t/16) (massiveFrequency 1 k) := by
  let X := h⁻¹*(refShift t (a + h • L) k - refShift t a k) - slopeAt t a L k
  have he : |X| ≤ 4096/t*u * freeHeatSymbol (t/8) (massiveFrequency 1 k) := by
    have hc : |X|^2 ≤ (4096/t*h)*(4096/t*freeHeatSymbol (t/4) (massiveFrequency 1 k)) := by
      rw [sq]
      exact mul_le_mul (arc_shift_remainder ht ha hl hh hu k)
        (stripError_large ht ha hl hh hu k) (abs_nonneg _) (by positivity)
    have hs : freeHeatSymbol (t/4) (massiveFrequency 1 k) =
        freeHeatSymbol (t/8) (massiveFrequency 1 k)^2 := by
      unfold freeHeatSymbol
      rw [sq,← Real.exp_add]
      congr 1
      ring
    apply le_of_sq_le_sq _ (by unfold freeHeatSymbol; positivity)
    exact hc.trans_eq (by rw [hs,← hh₂]; ring)
  rw [stripError_eq,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,flat_rate]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold freeHeatSymbol
  rw [← Real.exp_add,Real.exp_le_exp,show massiveFrequency 1 k = 1+frequency k from rfl]
  have hf : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [ht,mul_nonneg ht.le hf]

end Critical.LinearFlow.Meter
