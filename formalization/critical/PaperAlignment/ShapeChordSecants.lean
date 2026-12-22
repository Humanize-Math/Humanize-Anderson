import PaperAlignment.ShapeChordRate
import PaperAlignment.ShapeChordPath
import PaperAlignment.ShapeChordVariance

/-! Spectral and variance differences of measured random variables,
up to the explicit discarded set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordSecantsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 145000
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

open Tangent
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

open TwoLoop.Physical
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
variable (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (σ : ℝ) (X : Bloc)
local notation "M₀" => nativeRef p h


variable (t : ℕ → ℝ) (r : ℕ → Shape)
  (rooms : ∀ n, (F.pinned (r n)).Room (w + t n • (directionAt σ w.2.1.2.1 X)))
  (refs : ∀ n, Shield.Reset.Reference ((rooms n).contact (reroute p (r n)).bound (reroute p (r n)).arc))
  (fixed : ∀ n, (refs n).G = (nativeRef p h).G)
  (tending : Tendsto t atTop (𝓝 0)) (speed : ∀ n, (r n).val = r₀.val + t n*X.1)
  (nonzero : ∀ n, t n ≠ 0)

def differenceAt (k : Grid 4) (n : ℕ) := modeDiff p h (M₀) rooms refs k n

def meanDifference (n : ℕ) (k : Grid 4) := ∫ z in (E₀), differenceAt p h σ X t r rooms refs k n z ∂ν₀

include fixed tending speed nonzero in
theorem mean_derivative (k : Grid 4) :
    Tendsto (fun n => meanDifference p h σ X t r rooms refs n k) atTop (𝓝 (spectrum p h hw σ X k)) := by
  have hh := (mode_integral p h (M₀) rooms refs fixed rfl tending speed nonzero k
    (Y:=fun _ => 1) measurable_const zero_le_one (fun _ => abs_one.le)).2
  simp only [one_mul] at hh
  rw [← native_spectrum p h hw σ X k]
  exact hh

include fixed tending speed nonzero in
theorem matrix_derivative :
    Tendsto (fun n => Match.project (meanDifference p h σ X t r rooms refs n))
      atTop (𝓝 (kineticRow p h hw σ X)) := by
  have hh : Continuous (fun x => Match.project x) := by
    refine continuous_pi fun i => ?_
    simp only [Match.project,LinearMap.coe_mk,AddHom.coe_mk,TwoLoop.Physical.matrix,Matrix.of_apply,
      Critical.Coordinates.extract,TwoLoop.Physical.diff]
    split <;> fun_prop
  exact (hh.tendsto _).comp (tendsto_pi_nhds.mpr (mean_derivative p h hw σ X t r rooms refs fixed tending speed nonzero))

include fixed tending speed nonzero in
theorem scalar_derivative :
    Tendsto (fun n => (c₀).S * meanDifference p h σ X t r rooms refs n 0) atTop
      (𝓝 (massRow p h hw σ X)) := by
  rw [massRow_eq]
  exact (mean_derivative p h hw σ X t r rooms refs fixed tending speed nonzero 0).const_mul _

def movingScalar (n : ℕ) := markedMode (reroute p (r n)) (rooms n) (refs n) 0

def complement (n : ℕ) :=
  2 * ∫ z in (E₀)ᶜ, centered p h (M₀) z * differenceAt p h σ X t r rooms refs 0 n z ∂ν₀

include fixed tending speed nonzero in
theorem variance_derivative :
    Tendsto (fun n => (variance (movingScalar p σ X t r rooms refs n) ν₀ -
      variance (markedMode p h (M₀) 0) ν₀)/t n - complement p h σ X t r rooms refs n)
      atTop (𝓝 (varianceRow p h hw σ X)) := by
  obtain ⟨K,hK,he⟩ := centered_price p h (M₀)
  have hl := (mode_integral p h (M₀) rooms refs fixed rfl tending speed nonzero 0
    (centered_meas p h (M₀)) hK he).2
  have hc := (mode_data p h (M₀) rooms refs fixed rfl tending speed nonzero 0).1
  rw [← native_variance p h hw σ X]
  exact variance_restricted (E:=E₀) (h.safe_meas p.bound) nonzero tending (mode_mem p h (M₀) 0)
    (fun n => mode_mem (reroute p (r n)) (rooms n) (refs n) 0)
    (modeFee_moment p h (M₀) (directionAt σ w.2.1.2.1 X) X.1 0 (n:=2) (by decide)) hc hl

end ShapeGauges
end Critical.Shield.Method.Vary
end