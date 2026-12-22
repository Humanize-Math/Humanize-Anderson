import PaperAlignment.ShapeSweepJetReport
import Critical.AnnulusTransport
import Critical.TransitFreezeDiscount

/-! The terminal motion cancels in the signed average. Only the two
complements of the good histories are paid without cancellation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetMotion : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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
  {a : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
open RealAxis (Controlled)
variable {y X Z σ l : ℝ} {f : Fourier → ℝ}

variable (p : (F.pinned r₁).Large X Z)
    (b : (F.pinned r₀).Shot (-Critical.Budget.a*Z)) (h : (F.pinned r₀).Room w) (hf : Controlled Z f)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*Z)
local notation "τ₀" => Lens.dampRate Z
local notation "E₀" => h.safe (j₀)

include hf p in
theorem moving_test {e D : ℝ} {U : (ℕ → Ω) → UnitTorusOperator} (hl : A/2 ≤ -w.1)
    (hq : ChargeBudget φ ψ W A)
    (hbad : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hv : v.1 = 0) (hu : ‖v‖ ≤ Real.exp (8*A)) (hvel : |l| ≤ 1)
    (ha : ∀ n, (F.pinned (rₐ n)).Room (a n+θ n • v))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (a n))
    (hw : ∀ n, (a n).1 = w.1) (ht : ∀ n, 0 < θ n)
    (hr : ∀ n, (rₐ n).val = (rᵦ n).val + θ n*l)
    (hc : Chord θ (fun n => (rₐ n).val) (fun n => (rᵦ n).val) r₀.val l)
    (hd : Chord θ (fun n => a n+θ n • v) a w v)
    (hm : AEStronglyMeasurable U ((ν₀).restrict (E₀)))
    (data : MotionData (F.pinned r₀) U)
    (hread : data.Read (b.stillObserved τ₀ f w) (b.stillGradient h τ₀ f))
    (hD : 0 ≤ D) (hTest : Tested b h v l U D)
    (hs : D*stillPrice β τ₀/(h.contact b.bound b.arc).S^3 + 2*Real.exp (-A) < e) :
    ∀ᶠ n in atTop, |(F.pinned (rᵦ n)).still Z f (a n) -
      (F.pinned (rₐ n)).still Z f (a n+θ n • v)| ≤ e*θ n := by
  apply moving_average p b h hf hl hq hbad hv hu hvel ha hb hw ht hr hc hd
  intro d hi
  let V := potentialTrend h (-Critical.Budget.a*Z) v l
  have hM := trend_meas h ha hb hw hv hc hd b.bound
  have ho := report_square b h hM hm hD hTest
  obtain ⟨hi',hz⟩ := hread.cancel
  have hc' : |∫ z in (E₀), d z ∂ν₀| ≤ D*stillPrice β τ₀/(h.contact b.bound b.arc).S^3 +
      Real.exp (-A) := by
    apply signed_cancellation (h.safe_meas b.bound) hbad hi' hz hread.integrable
      hread.bound hi ho.1 (h.contact b.bound b.arc).positive
      (stillPrice_nonneg _ _) hD _ ho.2
    exact .of_forall fun z => by
      change _ * (b.stillJet τ₀ f h v V z + b.stillGradient h τ₀ f z (U z))^2 ≤ _
      rw [b.still_pair h v V U]
      exact b.energy_still h (σ := τ₀) (Real.exp_pos _) hf v (V+U) z
  linarith only [hc',hs]

end ShapeGauges
end Critical.Shield.Method.Vary
end
