import Critical.TangentDuoCrudeGrids
import Critical.TangentDuoCrudeLimit

/-! Absorb the unweighted error term at every radius before applying the
triangular bound. The same enlarged initial budget works on both grids. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 420000

variable {N A β θ U c : ℝ} {D r : ℕ → ℝ} {J i : ℕ}

structure CrudeReady (N β θ : ℝ) : Prop where
  positive : 0 < β
  small : β ≤ 1/100
  scale : 8 ≤ Real.exp (β/8*N)
  factor : 1 + N^(β*θ/8) ≤ N^(β*θ/4)
  limit : ∀ A ≥ N, Real.exp ((2-β)*A) ≤ readingLimit A

theorem crude_ready (hb : 0 < β) (hb' : β ≤ 1/100000000) (hθ : 0 < θ) :
    ∀ᶠ N in atTop, CrudeReady N β θ := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (readingLimit_growth hb)
  have he := (tendsto_id.const_mul_atTop (show 0 < β/8 by positivity)).eventually
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (8:ℝ)))
  filter_upwards [eventually_ge_atTop T,eventually_gt_atTop (0:ℝ),he,
    (tendsto_rpow_atTop (show 0 < β*θ/8 by positivity)).eventually (eventually_ge_atTop 2)]
    with N hn hn' hs hk
  refine ⟨hb,by linarith only [hb'],hs,?_,fun A hA => ht A (hn.trans hA)⟩
  rw [show β*θ/4 = β*θ/8 + β*θ/8 by ring,Real.rpow_add hn']
  nlinarith only [hk]

theorem Fit.crude_minimum (h : Fit N A θ) (hi : i ≤ count N A θ) :
    Real.exp (-A)/2 ≤ radius N A θ i := by
  refine le_trans ?_ (h.brackets hi).1
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  have he : phase N A θ i = phase N A θ 0 + (i:ℝ)*step N A θ := by
    unfold phase
    push_cast
    ring
  rw [he,h.time_zero]
  linarith only [Real.log_pos h.positive,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) h.width.le]

theorem FlatGrid.crude_minimum (b : FlatGrid A β θ) (i : ℕ) :
    Real.exp (-A)/2 ≤ b.scale i := by
  have hf := b.fit.crude_minimum (Nat.zero_le _)
  have hl := Real.exp_le_exp.mpr (b.interval i).1
  rw [firstTime,Real.exp_log (b.fit.pos (Nat.zero_le _))] at hl
  exact hf.trans hl

theorem CrudeReady.shift (h : CrudeReady N β θ) (ha : N ≤ A)
    (hu : 0 ≤ U) (hr : ∀ i ≤ J, Real.exp (-A)/2 ≤ r i)
    (hd : ∀ i ≤ J, D i ≤ ((r i)^2 * (Real.exp ((2+β/8)*A)*U) +
      (c * ∑ j ∈ Finset.range i, (r i / r j)^2*(D j + U))) + U) :
    Triangular (fun i => D i + U) r J (Real.exp ((2+β/4)*A)*U) c := by
  have he : 8 ≤ Real.exp (β/8*A) := h.scale.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ha (div_nonneg h.positive.le (by norm_num))))
  have hbase : 2*Real.exp ((2+β/8)*A) ≤ Real.exp ((2+β/4)*A) := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [he] : 2 ≤ Real.exp (β/8*A))
      (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    congr 1
    ring
  intro i hi
  have ht : 2 ≤ (r i)^2*Real.exp ((2+β/8)*A) := by
    calc
      _ ≤ Real.exp (β/8*A)/4 := by linarith only [he]
      _ = (Real.exp (-A)/2)^2*Real.exp ((2+β/8)*A) := by
        rw [div_pow,div_mul_eq_mul_div _ (2^2:ℝ) _,←Real.exp_nat_mul,←Real.exp_add]
        push_cast
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (hr i hi) 2) (Real.exp_pos _).le
  have hx := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbase (sq_nonneg (r i))) hu
  linarith only [hd i hi,hx,mul_le_mul_of_nonneg_right ht hu]

theorem Fit.crude_triangle (h : Fit N A θ) (hR : CrudeReady N β θ)
    (hu : 0 ≤ U)
    (hd : ∀ i ≤ count N A θ, D i ≤
      ((radius N A θ i)^2 * (Real.exp ((2+β/8)*A)*U) +
        (N^(β*θ/8) * ∑ j ∈ Finset.range i, (radius N A θ i / radius N A θ j)^2*(D j + U))) + U)
    (hi : i ≤ count N A θ) : D i ≤ readingLimit A*U := by
  have hn := zero_lt_one.trans h.positive
  have hs := hR.shift h.low hu (fun _ hj => h.crude_minimum hj) hd
  have he := h.triangle hR.positive hR.small hu (by positivity) hR.factor le_rfl hs hi
  exact (le_add_of_nonneg_right hu).trans
    (he.trans (mul_le_mul_of_nonneg_right (hR.limit A h.low) hu))

theorem FlatGrid.crude_triangle (b : FlatGrid A β θ) (hR : CrudeReady A β θ)
    (hu : 0 ≤ U)
    (hd : ∀ i ≤ b.part.count, D i ≤
      ((b.scale i)^2 * (Real.exp ((2+β/8)*A)*U) +
        (A^(β*θ/8) * ∑ j ∈ Finset.range i, (b.scale i / b.scale j)^2*(D j + U))) + U)
    (hi : i ≤ b.part.count) : D i ≤ readingLimit A*U := by
  have ha := zero_lt_one.trans b.fit.positive
  have hs := hR.shift le_rfl hu (fun j _ => b.crude_minimum j) hd
  have he := b.triangle hR.positive hu (by positivity) hR.factor le_rfl hs hi
  exact (le_add_of_nonneg_right hu).trans
    (he.trans (mul_le_mul_of_nonneg_right (hR.limit A le_rfl) hu))

end Critical.Tangent.Radii
