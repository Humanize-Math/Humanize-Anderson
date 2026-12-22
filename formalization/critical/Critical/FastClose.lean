import Critical.FastResponse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Coordinates Topology Trajectory.Body Trajectory.Body.Link
set_option maxHeartbeats 400000

variable {N W D C J δ K ε r b v : ℝ} {a L : Kinetic} {x y u w : Fast} {p : Path}

/-- Endpoint comparisons at the level of variance and kinetic entries.
The velocity supplied by the scalar path is normalized by W/N. The
absolute error bounds and their leadingMark counterparts are separate. -/
structure Close (x u : Fast) (a L : Kinetic) (b v W N D A H : ℝ) : Prop where
  measured : x ∈ box D
  model : (N*b,a) ∈ box D
  mass : |x.1-N*b| ≤ A
  kinetic : ‖x.2-a‖ ≤ A
  drift : |u.1-W*v| ≤ A*(W/N)
  metric : ‖u.2-(W/N) • L‖ ≤ A*(W/N)
  size : |N*v| ≤ H
  direction : ‖L‖ ≤ H

variable {A H : ℝ}

theorem Close.cost (h : Close x u a L b v W N D A H) (hc : Control D C)
    (hn : 0 < N) (hw : 0 ≤ W) :
    ‖N • tangent x u - N • tangent (N*b,a) ((W/N) • (N*v,L))‖ ≤
      C*(1+H)*A*W := by
  have hp := zero_le_one.trans hc.large
  have hA := (abs_nonneg _).trans h.mass
  have hv : ‖(W/N) • (N*v,L)‖ ≤ H*(W/N) := by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hw hn.le),mul_comm H]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hw hn.le)
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact max_le h.size h.direction
  have hd : ‖x-(N*b,a)‖ ≤ A := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    exact max_le h.mass h.kinetic
  have hu : ‖u-(W/N) • (N*v,L)‖ ≤ A*(W/N) := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,Real.norm_eq_abs,← mul_assoc,div_mul_cancel₀ _ hn.ne']
    exact max_le h.drift h.metric
  have h₁ : ‖tangent x u-tangent x ((W/N) • (N*v,L))‖ ≤ C*(A*(W/N)) := by
    rw [← map_sub]
    exact ((tangent x).le_of_opNorm_le (hc.bound _ h.measured) _).trans
      (mul_le_mul_of_nonneg_left hu hp)
  have h₂ : ‖tangent x ((W/N) • (N*v,L))-tangent (N*b,a) ((W/N) • (N*v,L))‖ ≤
      C*A*(H*(W/N)) := by
    rw [← ContinuousLinearMap.sub_apply]
    exact ((tangent x-tangent (N*b,a)).le_of_opNorm_le ((hc.velocity h.measured h.model).trans
      (mul_le_mul_of_nonneg_left hd hp)) _).trans
      (mul_le_mul_of_nonneg_left hv (mul_nonneg hp hA))
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hn.le]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₁ h₂)) hn.le).trans_eq (by field_simp; ring)

theorem Close.transfer (h : Close x u a L b v W N D A H) (hc : Control D C)
    (hn : 0 < N) (hw : 0 ≤ W) (hb : 0 < b) (hK : C*(1+H)*A ≤ K*ε) :
    |(N • tangent x u).1 - variation (leading a) (leadingMark a L) b v * (W/N)| ≤ K*ε*W ∧
    ‖(N • tangent x u).2 - W • L‖ ≤ K*ε*W := by
  have hh := (h.cost hc hn hw).trans (mul_le_mul_of_nonneg_right hK hw)
  rw [map_smul,smul_comm N (W/N),ideal_response hc.positive hn hb h.model,
    Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at hh
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_smul,div_mul_cancel₀ W hn.ne',
    mul_comm (W/N) (variation _ _ _ _)] at hh
  exact max_le_iff.mp hh

end Critical.LinearFlow.Meter

