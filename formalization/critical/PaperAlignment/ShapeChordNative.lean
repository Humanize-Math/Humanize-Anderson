import PaperAlignment.ShapeChordAggregate
import Critical.PivotRows

/-! Freezing the reference at the actual central kinetic matrix gives
the observed modes, including the zero mode of the physical field. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordNativeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

open Shield.Reset LinearFlow
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
variable (h : (F.pinned r₀).Room w)
local notation "c₀" => h.contact p.bound p.arc

open TwoLoop.Physical LinearFlow.Meter
local notation "E₀" => h.safe (k₀)


def nativeRef : Shield.Reset.Reference (c₀) where
  G := h.data.G
  cube := h.cube
  near := ⟨h.data.G,h.cube,rfl,fun _ _ => by
    rw [sub_self,abs_zero]
    exact div_nonneg q.beta.le (by norm_num)⟩

theorem native_inverse (z : ℕ → Ω) : (nativeRef p h).R z = (c₀).G z :=
  ((nativeRef p h).inverse z).unique ((c₀).inverse z)

theorem native_coefficient (k : Grid 4) :
    Reference.coefficient (t₀) (nativeRef p h).G k = refSum (radiusTime y) (kinetic w.2.1) k := by
  have he : (nativeRef p h).G = G w.2.1 := (values _ _ h.inside).2.2
  rw [he]
  change Reference.coefficient (Real.exp (- -y)^2) _ _ = _
  rw [neg_neg]
  rfl

theorem native_mode (k : Grid 4) (z : ℕ → Ω) :
    markedMode p h (nativeRef p h) k z = obs k ((c₀).field z) := by
  have hh := ((p.mode_frame h).1.solve z).1
  rw [p.mode_screen h] at hh
  rw [← p.mode_eq k h,p.mode_read h,ordinary,markedMode,native_coefficient,native_inverse,
    hh.unique ((c₀).inverse z)]

theorem native_price (k : Grid 4) :
    p.factorAt h k = (Reference.coefficient (t₀) (nativeRef p h).G k)^2 * (c₀).base^2 := by
  have hx : 0 < matrixSymbol h.data.G k := (matrixHeat h.data.G h.cube).pos k
  have he : Reference.coefficient (t₀) (nativeRef p h).G k =
      1/cutoffGreenSymbol (c₀).S (matrixSymbol h.data.G k) := by
    symm
    rw [div_eq_iff (cutoffGreenSymbol_pos (c₀).positive hx).ne',mul_comm]
    exact (cutoffGreenSymbol_mul_regularized (c₀).positive hx).symm
  rw [he,factorAt,div_pow,one_pow]
  ring

end ShapeGauges
end Critical.Shield.Method.Vary
end