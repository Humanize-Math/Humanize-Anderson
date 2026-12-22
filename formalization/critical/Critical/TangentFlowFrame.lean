import Critical.TangentFlowEnvelope


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowFrameFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

local instance ovNextFlowFrameTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
variable {A : Ω → ℝ} {K : ℝ} {V : ℝ → Ω → Op} {D D' : ℝ → Ω → I → H}

def ledger (a : RealAxis.HeatSymbol) (V : ℝ → Ω → Op) (D : ℝ → Ω → I → H)
    (t : ℝ) : Channels Ω := fun i j =>
  ⟨fun z => entry (V t z) i j,fun z => marked a t (V t z) (D t z) i j⟩

structure Frame (a : RealAxis.HeatSymbol) (t K : ℝ) (V : ℝ → Ω → Op)
    (D D' : ℝ → Ω → I → H) : Prop where
  positive : 0 ≤ K
  law : ∀ z, MassEq a t (fun s => V s z) (fun s => D s z) (D' t z)
  meas : ∀ j, Measurable (fun z => V t z (e j))
  measD : ∀ j, Measurable (fun z => D t z j)
  bound : ∀ z, ‖V t z‖ ≤ K
  lift : ∀ z, ‖liftWave a t (V t z)‖ ≤ K

namespace Frame
variable (h : Frame a t K V D D')
include h

theorem measured (i j : I) : Measurable (ledger a V D t i j).value :=
  (innerSL ℂ (e i)).measurable.comp (h.meas j)

theorem measuredD (i j : I) : Measurable (ledger a V D t i j).tangent := by
  have he : Measurable (fun z => liftWave a t (V t z) (e i)) :=
    measurable_const.add ((green a (radiusTime t)).measurable.comp (h.meas i))
  have hc : Continuous (fun p : H × H => ⟪p.1,p.2⟫_ℂ) := continuous_fst.inner continuous_snd
  exact hc.measurable.comp (he.prodMk (h.measD j))

theorem raw (z : Ω) (i j : I) : ‖entry (V t z) i j‖ ≤ K := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  exact ((V t z).le_of_opNorm_le (h.bound z) _).trans_eq
    (by rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one])

theorem wave (z : Ω) (i : I) : ‖liftWave a t (V t z) (e i)‖ ≤ K :=
  ((liftWave a t (V t z)).le_of_opNorm_le (h.lift z) _).trans_eq
    (by rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one])

theorem right (z : Ω) (i j : I) :
    ‖marked a t (V t z) (D t z) i j‖ ≤ K*‖D t z j‖ :=
  (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (h.wave z i) (norm_nonneg _))

theorem left (z : Ω) (i j : I) :
    ‖marked a t (V t z) (D t z) i j‖ ≤ K*‖D' t z i‖ := by
  rw [marked,((h.law z).across i j).self_of_nhds,mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h.wave z j) (norm_nonneg _))

end Frame


end Critical.Tangent.Cubic
