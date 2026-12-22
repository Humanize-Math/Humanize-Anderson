import PaperAlignment.WaveRowShift
import Critical.SeedNear
import PaperAlignment.ShapeFamily
import PaperAlignment.VaryEndpointClock

/-! The physical reciprocal clock on wave records. The bare coupling
alone is not the clock. Each finite point uses the square root of the
determinant of its own kinetic matrix before applying couplingClock. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass ContDiff
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ : ℝ} {q : Chart} {ν : ℝ → Law}

open Single Shield Method

namespace WaveRow
variable {j : ℕ} (a : WaveRow φ W j u)
open TwoLoop.Return.FinitePart

private theorem terminal_limit {i : ℕ → Cutoff}
    (hi : Tendsto i atTop (Cutoff.approach u)) :
    Tendsto (fun n => couplingClock (i n).y - (i n).length) atTop (𝓝 u) := by
  have ht := VaryEndpoint.ratio_limit hi
  have h := (((Cutoff.tendsto_iff.mp hi).2).sub ((ht.log one_ne_zero).const_mul (21/32))).add_const u
  rw [Real.log_one,mul_zero,sub_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (lt_mem_nhds zero_lt_one)] with n hn
  have hp := (div_pos_iff_of_pos_right (i n).length_pos).mp hn
  rw [Cutoff.error,couplingClock,Real.log_div hp.ne' (i n).length_pos.ne']
  ring

theorem finite_control (φ : UnitTorusMollifier) {C : ℝ} (hC : 0 < C) :
    ∃ B > 0, ∀ᶠ k in atTop, ∀ G : Modes.KineticMatrix, Modes.matrixCube G (C/scale k) →
      |paperCoefficient φ (entries G) - Shape.correction φ| ≤ B/scale k := by
  have h₀ : clockMatrix ⁻¹' TwoLoop.Return.FinitePart.interior ∈ 𝓝 (0:Lifts.MatrixData) :=
    (interior_open.preimage clockMatrix_smooth.continuous).mem_nhds
      (show clockMatrix 0 ∈ TwoLoop.Return.FinitePart.interior by rw [clockMatrix_zero]; exact origin_mem)
  have hd : DifferentiableAt ℝ (paperCoefficient φ) 0 :=
    ((coefficient_smooth φ).contDiffAt h₀).differentiableAt (by simp)
  obtain ⟨A,hA,hv⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp hv.bound
  refine ⟨A*C,by positivity,?_⟩
  filter_upwards [((tendsto_const_nhds (x := C)).div_atTop scale_tendsto).eventually
    (gt_mem_nhds hr)] with k hk G hG
  have he : ‖entries G‖ ≤ C/scale k := by
    rw [pi_norm_le_iff_of_nonempty]
    intro l
    rw [entries,Real.norm_eq_abs]
    exact hG _ _
  have hh := hf (y := entries G) (by rw [dist_zero_right]; exact he.trans_lt hk)
  simp only [sub_zero,Real.norm_eq_abs] at hh
  rw [mul_div_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left he hA.le)

theorem bare_clock {i : ℕ → Cutoff} {b : ℕ → ℝ} {x : ℝ}
    (hi : Tendsto i atTop (Cutoff.approach u)) (hx : Tendsto b atTop (𝓝 x)) :
    ∃ D δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      let p := a.q.Mark (i n) (b n) k
      |couplingClock (p.i.y*Real.sqrt p.G.det) - scale k +
        paperCoefficient φ (entries p.G) - (u+Shape.correction φ)| ≤ D*scale k^(-δ) := by
  obtain ⟨C,δ,hC,hd,h⟩ := a.p.comparison.single.propagate
    (show 0 < |x|+1 by positivity)
  obtain ⟨B,hB,hcoef⟩ := finite_control φ hC
  let η := min δ 1
  have he : 0 < η := lt_min hd zero_lt_one
  have ht := (a.q.model φ (Seed.copy W 0)).diverges (u := u)
  have hb : ∀ᶠ n in atTop, |b n| ≤ |x|+1 := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  refine ⟨C/(1-2^(-η)) + 1 + B,η,he,?_⟩
  filter_upwards [h,hcoef,scale_tendsto.eventually (eventually_ge_atTop (1:ℝ))] with k hk hck hs
  have hlate : ∀ᶠ n in atTop, |couplingClock (i n).y - (i n).length - u| ≤ scale k^(-η) := by
    have hh := (terminal_limit hi).sub_const u
    rw [sub_self] at hh
    exact (hh.abs.eventually (ge_mem_nhds (by rw [abs_zero]; exact Real.rpow_pos_of_pos (scale_pos k) _)))
  filter_upwards [hi.eventually hk,hb,hlate,hi.eventually (ht.eventually (eventually_gt_atTop k))]
    with n hn hn' hlate' hl
  let p := a.q.Mark (i n) (b n) k
  let z := (a.q.plan (i n)).base+(i n).width*b n
  let y := p.i.y*Real.sqrt p.G.det
  have hf := (hn _ hn').increase hC.le (le_refl C) (show η ≤ δ from min_le_left _ _)
  have hki : k < (i n).last := hl
  have hm : Modes.matrixCube p.G (C/scale k) := hf.matrix_bound hC le_rfl hki
  have hc := hck p.G hm
  have hsum := Paths.sum_poly (a.q.adjusted (i n) z) hC he hki.le (fun l hj hj' => by
    rw [Real.dist_eq]
    exact (hf.1 l hj hj').record.bound)
  rw [Real.dist_eq] at hsum
  simp only [adjusted,clockAt,lengthAt,if_pos hki,lt_self_iff_false,if_false] at hsum
  have hy : |(couplingClock y-scale k) - (couplingClock (i n).y - (i n).length)| ≤
      C/(1-2^(-η))*scale k^(-η) :=
    hsum.trans_eq (by unfold Dyadic.poly; ring)
  have hc' : |paperCoefficient φ (entries p.G) - Shape.correction φ| ≤ B * scale k^(-η) := by
    apply hc.trans
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs
      (neg_le_neg (min_le_right δ 1))) hB.le
  change |couplingClock y - scale k + paperCoefficient φ (entries p.G) - (u+Shape.correction φ)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hy,abs_le.mp hlate',abs_le.mp hc']

end WaveRow
end Trajectory.Chart
end Critical
