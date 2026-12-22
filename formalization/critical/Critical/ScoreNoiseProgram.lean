import Critical.ScoreNoiseLayer
import Critical.ScoreNoiseAverage

/-!
# Recursive Gaussian changes of variables for frozen mask choices

Each recorded coordinate is the evaluation against the actual periodized
mollifier. After undoing the normalization it equals the smoothed decision
plus the fresh noise. The layer count and the scalar variance at the anchor
give a deterministic seventh-degree variance bound.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory Modes Readout Shield Set Real
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

namespace Parameters
variable (q : Parameters)

def variance : ℝ≥0 := ⟨(q.C + 16*q.rate^2*q.C^9)*q.N^7,by
  have := q.constant
  have := q.pos
  positivity⟩

theorem variance_bound {n : ℕ} {v : ℝ≥0} (hn : (n : ℝ) ≤ q.C*q.N)
    (hg : q.g ≤ q.C) (hv : (v : ℝ)⁻¹ ≤ q.C*q.N^7) :
    (v:ℝ)⁻¹ + n*q.rms^2 ≤ (q.variance:ℝ) := by
  have hp := q.pos
  have hc := q.constant
  have hr := q.rate_nonneg
  have hg' := q.amplitude
  have h : q.rms ≤ 4*q.rate*q.C^3*q.N^3*q.C :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have h₀ : 0 ≤ q.rms := by unfold rms; positivity
  refine (add_le_add hv (mul_le_mul hn (pow_le_pow_left₀ h₀ h 2)
    (sq_nonneg _) (by positivity))).trans_eq ?_
  change _ = (q.C + 16*q.rate^2*q.C^9)*q.N^7
  ring

end Parameters

namespace Layer
variable {q : Parameters} {X : Type} [MeasurableSpace X] (b : Layer q X)

theorem sqrt_pos : 0 < Real.sqrt b.t := Real.sqrt_pos.mpr b.positive

theorem shift_test (ρ : Density) (z : X × ℝ) (x : UnitTorus) :
    ⟪b.shift.vector z,ρ.φ.test b.sqrt_pos x⟫_ℝ =
      q.N/b.t * b.signal.smooth ρ b.sqrt_pos z x := by
  rw [L2.inner_def,Choice.smooth,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [b.mean_coe z,ρ.test b.sqrt_pos x] with y he hy
  simp [he,hy,mul_assoc,mul_comm,mul_left_comm]

end Layer

structure Program (q : Parameters) (I : Type) (n : ℕ) where
  ρ : Density
  points : I → UnitTorus
  stages : ∀ j, j < n → Layer q (Fin j → I → ℝ)

namespace Program
variable {q : Parameters} {I T : Type} [MeasurableSpace T] {n : ℕ}
    {P : ProbabilityMeasure T} {v : ℝ≥0} (d : Program q I n)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T))

def protocol : Protocol I n q.rms where
  test j := if hj : j < n then
    (fun i => d.ρ.φ.test (d.stages j hj).sqrt_pos (d.points i)) else 0
  m j := if hj : j < n then (d.stages j hj).shift.vector else 0
  h j := if hj : j < n then (d.stages j hj).tangent.vector else 0
  mean j hj := by rw [dif_pos hj]; exact (d.stages j hj).shift.measurable
  direction j hj := by rw [dif_pos hj]; exact (d.stages j hj).tangent.measurable
  bound j hj := by rw [dif_pos hj]; exact (d.stages j hj).tangent_norm
  curve j hj := by simp only [dif_pos hj]; exact (d.stages j hj).curve

theorem displacement (j : ℕ) (hj : j < n) (z : Space T) (i : I) :
    let b := d.stages j hj
    q.N⁻¹*b.t*(d.protocol.displaced W (j+1) z).1 (Fin.last j) i =
      b.signal.smooth d.ρ b.sqrt_pos (d.protocol.displaced W j z) (d.points i) +
      q.N⁻¹*b.t*W.evaluate (d.ρ.φ.test b.sqrt_pos (d.points i)) (z.1 j) := by
  dsimp only
  rw [d.protocol.displacement]
  have hm : d.protocol.m j = (d.stages j hj).shift.vector := dif_pos hj
  have ht : d.protocol.test j =
      fun i => d.ρ.φ.test (d.stages j hj).sqrt_pos (d.points i) := dif_pos hj
  rw [hm,ht,(d.stages j hj).shift_test]
  have hn := q.pos.ne'
  have hb := (d.stages j hj).positive.ne'
  field_simp
  ring

theorem change_law (hv : v ≠ 0) :
    (Protocol.base P v).map (d.protocol.displaced W n) =
      ((d.protocol.line W).run W hv).ν.map (d.protocol.fixed W n) :=
  d.protocol.change_law W hv

theorem truncate (hv : v ≠ 0) (hn : (n : ℝ) ≤ q.C*q.N)
    (hg : q.g ≤ q.C) (hk : (v : ℝ)⁻¹ ≤ q.C*q.N^7)
    {K A : ℝ} (ha : 2*(q.variance:ℝ)+K*q.N+1 ≤ A) :
    let p := (d.protocol.line W).run W hv
    Integrable (fun z => Predictable.discarded A (Predictable.total p.Y (n+1) z)) p.ν ∧
      (∫ z, Predictable.discarded A (Predictable.total p.Y (n+1) z) ∂p.ν) ≤ exp (-(K*q.N)) :=
  ((d.protocol.line W).run W hv).truncate (q.variance_bound hn hg hk) ha

theorem realave (hv : v ≠ 0) (hn : (n : ℝ) ≤ q.C*q.N)
    (hg : q.g ≤ q.C) (hk : (v : ℝ)⁻¹ ≤ q.C*q.N^7)
    {K A M h : ℝ} {cost : State I n → ℝ}
    (hc : Measurable cost) (hC : ∀ s, cost s ∈ Icc 0 M) (hm : 0 ≤ M)
    (hA : 2*(q.variance:ℝ)+K*q.N+1 ≤ A) (ha : 0 ≤ A) (hh : 0 < h) (hs : h*A ≤ 1) :
    (∫ z, cost (d.protocol.displaced W n z) ∂Protocol.base P v) ≤
      2/h * (∫ z, ∫ u in Ioc 0 h, cost ((d.protocol.displaced W n z).1,z.2+u)
        ∂volume ∂Protocol.base P v) + h*M*exp (-(K*q.N)) :=
  d.protocol.realave W hv hc hC hm (q.variance_bound hn hg hk) hA ha hh hs

end Program
end Critical.ScoreNoise
