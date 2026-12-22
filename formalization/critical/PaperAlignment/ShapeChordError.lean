import PaperAlignment.ShapeChordPath
import Critical.TransitArcOriginRare

/-! The discarded integral is priced by the square root of the
exceptional probability and a finite fourth moment at the same cutoff. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance chordErrorOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 140000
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

open scoped ENNReal
variable {l : ℝ}
variable (t : ℕ → ℝ) (r : ℕ → Shape)
  (rooms : ∀ n, (F.pinned (r n)).Room (w + t n • v))
  (refs : ∀ n, Shield.Reset.Reference ((rooms n).contact (reroute p (r n)).bound (reroute p (r n)).arc))
  (fixed : ∀ n, (refs n).G = (nativeRef p h).G)
  (tending : Tendsto t atTop (𝓝 0)) (speed : ∀ n, (r n).val = r₀.val + t n*l)
  (nonzero : ∀ n, t n ≠ 0)
include fixed speed nonzero

theorem weighted_error (hv : v.1 = 0) (k : Grid 4) {Y : (ℕ → Ω) → ℝ} (hY : Measurable Y)
    {K : ℝ} (hp : 0 ≤ K) (hK : ∀ z, |Y z| ≤ K) (n : ℕ) (E : Set (ℕ → Ω)) :
    |∫ z in E, Y z * modeDiff p h (nativeRef p h) rooms refs k n z ∂ν₀| ≤
      Real.sqrt ((ν₀).real E) * (eLpNorm (fun z => K * modeFee p h (nativeRef p h) v l k z)
        (4:ℕ) (ν₀)).toReal := by
  let c := fun z => K * modeFee p h (nativeRef p h) v l k z
  have hi : MemLp c (4:ℕ) (ν₀) :=
    (modeFee_moment p h (nativeRef p h) v l k (n:=4) (by decide)).const_mul K
  have hb : Even.Bound (ν₀) 4 c (eLpNorm c (4:ℕ) (ν₀)).toReal :=
    ⟨ENNReal.toReal_nonneg,hi.1,(ENNReal.ofReal_toReal hi.2.ne).symm.le⟩
  rw [← Real.norm_eq_abs]
  refine (hb.major (hY.mul (modeDiff_meas p h (nativeRef p h) rooms refs k n)).aestronglyMeasurable
    ?_).event_mean_four E
  filter_upwards [mode_dominated p h (nativeRef p h) rooms refs fixed hv speed k n
    (nonzero n)] with z hz
  rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
  exact (mul_le_mul (hK z) hz (abs_nonneg _) hp).trans (le_abs_self _)

end ShapeGauges
end Critical.Shield.Method.Vary
end