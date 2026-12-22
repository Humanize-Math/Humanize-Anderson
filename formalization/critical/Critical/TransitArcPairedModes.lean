import Critical.TransitArcCentering

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates ProbabilityTheory Topology PAM4D
open TwoLoop.Return.Difference
open scoped NNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N D E m : ℝ} {V W : Grid 4 → Ω → ℝ} {X Y : Ω → ℝ}

theorem centered_mean (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (he : 0 ≤ E) (h : (∫ z, (X z - Y z - m)^2 ∂μ) ≤ E^2) :
    |(∫ z, X z ∂μ) - (∫ z, Y z ∂μ) - m| ≤ E := by
  let f := fun z => X z - Y z - m
  have hf : MemLp f 2 μ := (hx.sub hy).sub (memLp_const m)
  have hh := variance_nonneg f μ
  rw [variance_def' hf] at hh
  have ha := (sub_nonneg.mp hh).trans (show (∫ z, (f^2) z ∂μ) ≤ E^2 from h)
  have hb := (sq_le_sq₀ (abs_nonneg _) he).mp ((sq_abs _).trans_le ha)
  unfold f at hb
  have hs : Integrable (fun z => X z-Y z) μ := (hx.integrable one_le_two).sub (hy.integrable one_le_two)
  rw [integral_sub hs (integrable_const m),
    integral_sub (hx.integrable one_le_two) (hy.integrable one_le_two),
    integral_const,measureReal_univ_eq_one,one_smul] at hb
  exact hb

structure PairedModes (μ : Measure Ω) (N : ℝ) (V W : Grid 4 → Ω → ℝ) (E m : ℝ) : Prop where
  constant : (∫ z, (V 0 z - W 0 z - m)^2 ∂μ) ≤ (E/(4*N))^2
  positive : ∀ i j, |mean μ V (direction i j) - mean μ W (direction i j) - m| ≤ E/4
  negative : ∀ i j, |mean μ V (-direction i j) - mean μ W (-direction i j) - m| ≤ E/4

theorem PairedModes.change (h : PairedModes μ N V W E m)
    (hn : 1 ≤ N) (hd : D ≤ N) (he : 0 < E) (hu : E ≤ 1)
    (hv : MemLp (V 0) 2 μ) (hw : MemLp (W 0) 2 μ)
    (hr : raw μ N 0 W ∈ box D) : LowChange μ N V W E := by
  have hp := zero_lt_one.trans_le hn
  have h₁ : variance (W 0) μ ≤ 1^2 := by
    have hh : N*variance (W 0) μ ≤ N := hr.1.2.trans hd
    exact le_of_mul_le_mul_left (by simpa using hh : N*variance (W 0) μ ≤ N*1^2) hp
  have h₂ : E/(4*N) ≤ E/4 :=
    div_le_div_of_nonneg_left he.le (by norm_num) (by linarith only [hn])
  have h₃ : N*(2*1*(E/(4*N))+(E/(4*N))^2) ≤ E := by
    let B := E/(4*N)
    have hc : B^2 ≤ B := by
      rw [sq]
      exact mul_le_of_le_one_left (by unfold B; positivity) (by unfold B; linarith only [h₂,hu])
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) hp.le).trans ?_
    rw [show N*(2*1*B+B) = (3/4)*E by unfold B; field_simp; ring]
    linarith only [he]
  exact LowChange.of_pair hp zero_lt_one (by positivity) hv hw h₁ h.constant h₃
    ((centered_mean hv hw (by positivity) h.constant).trans h₂) h.positive h.negative

end Critical.LinearFlow.Meter
