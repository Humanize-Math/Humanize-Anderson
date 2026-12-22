import Critical.TangentDuoCrudeTriangle
import Critical.TangentFlatGeometry

noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 420000

variable {N A β θ c U T : ℝ} {D : ℕ → ℝ} {J i : ℕ}

theorem triangular_log (hN : 1 < N) (hb : 0 < β)
    (hc : 0 ≤ c) (hk : 1+c ≤ N^(β*θ/4)) (hd : (J:ℝ)*(θ*Real.log N) ≤ 2*A) :
    (J:ℝ)*Real.log (1+c) ≤ β*A/2 := by
  have hn := zero_lt_one.trans hN
  have hl := Real.log_le_log (by positivity) hk
  rw [Real.log_rpow hn] at hl
  calc
    _ ≤ (J:ℝ)*(β*θ/4*Real.log N) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = β/4*((J:ℝ)*(θ*Real.log N)) := by ring
    _ ≤ β/4*(2*A) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

theorem Fit.triangle (h : Fit N A θ) (hb : 0 < β) (hb' : β ≤ 1/100)
    (hu : 0 ≤ U) (hc : 0 ≤ c) (hk : 1+c ≤ N^(β*θ/4))
    (hT : T ≤ Real.exp ((2+β/4)*A)*U)
    (hw : Triangular D (radius N A θ) (count N A θ) T c)
    (hi : i ≤ count N A θ) :
    D i ≤ Real.exp ((2-β)*A)*U := by
  have ha := (zero_lt_one.trans h.positive).trans_le h.low
  have h₀ := mul_pos h.power (Real.log_pos h.positive)
  have he (k : ℕ) (h₁ : k ≤ count N A θ) : radius N A θ k ≤ Real.exp (-β*A) := by
    refine (h.brackets h₁).2.trans (Real.exp_le_exp.mpr ?_)
    unfold phase
    linarith only [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₁ : (k:ℝ) ≤ (count N A θ:ℝ)))
      h.width.le,mul_le_mul_of_nonneg_right hb' ha.le]
  have hd : (count N A θ:ℝ)*(θ*Real.log N) ≤ 2*A := by
    have hθ := h.power
    have hl := Real.log_pos h.positive
    calc
      _ ≤ 2/θ*(N/Real.log N)*(θ*Real.log N) := mul_le_mul_of_nonneg_right h.duration h₀.le
      _ = 2*N := by field_simp
      _ ≤ _ := by linarith only [h.low]
  exact hw.exponential ha hb hu hc hT (fun _ hj => h.pos hj) he
    (triangular_log h.positive hb hc hk hd) hi

theorem FlatGrid.triangle (b : FlatGrid A β θ) (hb : 0 < β)
    (hu : 0 ≤ U) (hc : 0 ≤ c) (hk : 1+c ≤ A^(β*θ/4))
    (hT : T ≤ Real.exp ((2+β/4)*A)*U)
    (hw : Triangular D (fun k => Real.exp (b.atTime k)) b.part.count T c)
    (hi : i ≤ b.part.count) :
    D i ≤ Real.exp ((2-β)*A)*U := by
  have ha := zero_lt_one.trans b.fit.positive
  have hd : (b.part.count:ℝ)*(θ*Real.log A) ≤ 2*A :=
    b.part.total.1.trans (by linarith only [b.fit.first_interval.1,mul_pos hb ha])
  exact hw.exponential ha hb hu hc hT (fun _ _ => Real.exp_pos _)
    (fun k _ => Real.exp_le_exp.mpr (b.interval k).2)
    (triangular_log b.fit.positive hb hc hk hd) hi

end Critical.Tangent.Radii
