import Critical.TransitArcCellBend

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {s t x q h : ℝ}

open Trajectory.Body
local instance arcCellRemainderOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "I" => Grid 4
variable {a L : Coordinates.Kinetic}

theorem arc_line_size (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1) (hs : s ∈ Icc (0:ℝ) (1/32)) :
    ‖a + s • L‖ ≤ 1/8 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hs.1]
  linarith only [ha,hs.2,mul_le_of_le_one_right hs.1 hl]

theorem arc_metric_cost (ha : ‖a‖ ≤ 1/8) (hl : ‖L‖ ≤ 1) (k : I) :
    |metricSymbol L k| ≤ 8*refSymbol a k := by
  refine (symbol_cost L k).trans ?_
  have he := refSymbol_low ha k
  rw [show massiveFrequency 1 k = 1+frequency k from rfl] at he
  have hf : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [he,mul_le_mul_of_nonneg_right hl hf]

theorem arc_shift_remainder (ht : 0 < t) (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1)
    (hh : 0 < h) (hu : h ≤ 1/32) (k : I) :
    |h⁻¹*(refShift t (a + h • L) k - refShift t a k) - slopeAt t a L k| ≤
      4096/t*h := by
  let f := fun u : ℝ => refSymbol (a+u • L) k
  let F := fun u : ℝ => refShift t (a+u • L) k
  let D := fun u : ℝ => slopeAt t (a+u • L) L k
  let G := fun u : ℝ => corrBend t (f u) (metricSymbol L k)
  have hc (s : ℝ) (hs : s ∈ Icc (0:ℝ) h) : ‖a+s • L‖ ≤ 1/8 :=
    arc_line_size ha hl ⟨hs.1,hs.2.trans hu⟩
  have hf (s : ℝ) : HasDerivAt f (metricSymbol L k) s := by
    unfold f
    simp_rw [symbol_add]
    simpa only [one_mul] using (((hasDerivAt_id' s).mul_const (metricSymbol L k)).const_add
      (refSymbol a k))
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) h) : HasDerivAt F (D s) s :=
    corrSlope_deriv ht (refSymbol_pos (hc s hs) k) (hf s)
  have hg (s : ℝ) (hs : s ∈ Icc (0:ℝ) h) : HasDerivAt D (G s) s :=
    corrBend_deriv ht (refSymbol_pos (hc s hs) k) (hf s)
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope F D hh
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hm := Icc_subset_Icc_right (a:=(0:ℝ)) hv.2.le
  obtain ⟨u,uh,ue⟩ := exists_hasDerivAt_eq_slope D G hv.1
    (fun s hs => (hg s (hm hs)).continuousAt.continuousWithinAt)
    (fun s hs => hg s (hm (Ioo_subset_Icc_self hs)))
  have hb := hc u (hm (Ioo_subset_Icc_self uh))
  have hx : |G u| ≤ 4096/t := corrBend_le ht (refSymbol_pos hb k) (arc_metric_cost hb hl k)
  rw [sub_zero] at he ue
  have h₀ : D v-D 0 = G u*v := (eq_div_iff hv.1.ne').mp ue |>.symm
  have h₁ : D v = h⁻¹*(refShift t (a + h • L) k - refShift t a k) := by
    rw [he,div_eq_inv_mul]
    simp only [F,zero_smul,add_zero]
  have h₂ : D 0 = slopeAt t a L k := by simp only [D,zero_smul,add_zero]
  rw [← h₁,← h₂,h₀,abs_mul,abs_of_pos hv.1]
  exact mul_le_mul hx hv.2.le hv.1.le (by positivity)

end Critical.LinearFlow.Meter
