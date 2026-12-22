import Critical.LoopMargin
import Critical.LoopLow

/-! Identification of the determinant reading used in the clock.
The kinetic error is an additive error in the original coordinates. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter Set
open scoped Topology
set_option maxHeartbeats 160000
variable {a b A B t u η x y z r R M : ℝ}
open Modes
variable {G Z V H : KineticMatrix} {q D K E c b₀ τ : ℝ}

theorem Margin.trace (h : Margin q D b₀ E η R) (hv : |V.trace-Z.trace| ≤ 64*η*q*R)
    (hz : ∀ i j, |Z i j-q*H i j| ≤ q*E/4096)
    (hh : |H.trace - d₀/4| ≤ E/4096) :
    |V.trace-D*b₀/4| ≤ E*(D*b₀) := by
  have hp := h.coupling
  have he := h.error
  have hd : 0 ≤ D := by linarith only [h.lower]
  have ha : |Z.trace-q*H.trace| ≤ 4*(q*E/4096) := by
    have hu := trace_cost_entry (V := Z) (Z := q • H) (M := q*E/4096) hz
    simpa only [Matrix.trace_smul,smul_eq_mul] using hu
  have hb : |q*H.trace-q*(d₀/4)| ≤ q*(E/4096) := by
    rw [← mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hh hp.le
  have hc : |q*(d₀/4)-q*(D/4)| ≤ q*(9*η/4) := by
    rw [← mul_sub,← sub_div,abs_mul,abs_div,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h.leading (by norm_num)) hp.le
  have hm : |D*b₀-D*q| ≤ q*E/768 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hd]
    exact h.variance
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp ha,abs_le.mp hb,abs_le.mp hc,abs_le.mp hm,
    mul_le_mul_of_nonneg_left h.mixed hp.le,mul_le_mul_of_nonneg_left h.size hp.le,
    mul_le_mul_of_nonneg_left h.mass he,mul_nonneg hp.le he]

theorem determinant_test {p : Endpoint}
    (h : Margin p.q p.D p.b₀ (K*τ) η R) (hG : matrixCube G η)
    (hl : p.D*Real.sqrt G.det = d₀)
    (hv : p.run.value 0 = Real.sqrt (G+Z).det/(d₀*p.b₀))
    (ht : ∀ i j, |H i j| ≤ R)
    (hz : ∀ i j, |Z i j-p.q*H i j| ≤ p.q*(K*τ)/4096)
    (hh : |H.trace-d₀/4| ≤ K*τ/4096) :
    p.TraceTest K τ := by
  have hp := p.hD
  have hb := p.b_pos
  have hg : 0 < Real.sqrt G.det :=
    pos_of_mul_pos_right (by rw [hl];exact d₀_range.1) hp.le
  obtain ⟨V,hV,he⟩ := factor (Real.sqrt_pos.mp hg) Z
  obtain ⟨hu,hd⟩ := h.relative hG hV ht hz
  obtain ⟨h₁,h₂,h₃⟩ := h.quadratic
  refine ⟨V,4*p.q*R,?_,h₁,h₂,hu,h.trace hd hz hh,h₃⟩
  rw [hv,he,← hl]
  field_simp
  ring

end Critical.TwoLoop.Return.Difference
