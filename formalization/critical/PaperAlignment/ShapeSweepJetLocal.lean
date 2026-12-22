import PaperAlignment.ShapeSweepJetMotion

/-! Local bound at an arbitrary common point, evaluated along a sequence
of positive, vanishing increments with origins converging to the point. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetLocal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem local_test {e D : ℝ} {U : (ℕ → Ω) → UnitTorusOperator} (hl : A/2 ≤ -w.1)
    (hq : ChargeBudget φ ψ W A)
    (hbad : (ν₀).real (E₀)ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hv : v.1 = 0) (hu : ‖v‖ ≤ Real.exp (8*A))
    (ha : ∀ n, (F.pinned (rₐ n)).Room (a n+θ n • v))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (a n))
    (hw : ∀ n, (a n).1 = w.1) (ht : ∀ n, 0 < θ n)
    (hr : ∀ n, (rₐ n).val = (rᵦ n).val + θ n)
    (hθ : Tendsto θ atTop (𝓝 0)) (hr₀ : Tendsto (fun n => (rᵦ n).val) atTop (𝓝 r₀.val))
    (ha₀ : Tendsto a atTop (𝓝 w))
    (hm : AEStronglyMeasurable U ((ν₀).restrict (E₀)))
    (hA : transportStart β ≤ A) (hZ : Z ≤ A) (hu' : b.FixedTransport h U)
    (hD : 0 ≤ D) (hTest : Tested b h v 1 U D)
    (hs : D*stillPrice β τ₀/(h.contact b.bound b.arc).S^3 + 2*Real.exp (-A) < e) :
    ∀ᶠ n in atTop, |(F.pinned (rᵦ n)).still Z f (a n) -
      (F.pinned (rₐ n)).still Z f (a n+θ n • v)| ≤ e*θ n := by
  have ht' : ∀ᶠ n in atTop, θ n ≠ 0 := .of_forall fun n => (ht n).ne'
  have hc : Chord θ (fun n => (rₐ n).val) (fun n => (rᵦ n).val) r₀.val 1 := by
    have hh := Chord.directional (1:ℝ) ht' hθ hr₀
    simpa only [smul_eq_mul,mul_one,← hr] using hh
  have hd := Chord.directional v ht' hθ ha₀
  have hy : -A ≤ -Critical.Budget.a*Z := by
    unfold Critical.Budget.a
    linarith only [F.pos,hZ]
  obtain ⟨data,hread⟩ := hu'.fixed hA hy hZ
  exact moving_test p b h hf hl hq hbad hv hu (by norm_num : |(1:ℝ)| ≤ 1)
    ha hb hw ht (fun n => by rw [mul_one,hr n]) hc hd hm data (hread hf) hD hTest hs

end ShapeGauges
end Critical.Shield.Method.Vary
end
