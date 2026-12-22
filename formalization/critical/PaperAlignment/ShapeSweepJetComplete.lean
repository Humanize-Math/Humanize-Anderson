import PaperAlignment.ShapeSweepJetSpeed
import PaperAlignment.ShapeSweepJetRaw

/-! Local comparison for the terminal direction of the actual sensor.
The input to the motion is a finite collection of pairs of Gaussian
coordinates. The difference quotient is estimated after integration. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetComplete : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Lifts (MatrixData)
open Tangent.Radii
open scoped ENNReal
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "Op" => UnitTorusOperator
variable {τ C K L : ℝ} (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
    (d : Fit N A τ) (hu : β ≤ 1/100000000)
    {U : ℕ → Bloc → (ℕ → Ω) → Op}
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "centre" => hw.self_of_nhds

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ]
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)

theorem TapeReady.test_sensor (r : TapeReady F) {u : State} {α e : ℝ}
    (hL : A ≤ -w.1) (hA : 64 ≤ A) (hP : Match.ShapeSolve.price C K ≤ A)
    (hbad : (ν₀).real ((centre).safe (j₀))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hC : 1 ≤ C) (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (he : C*Real.exp (-5*α*A) ≤ e)
    (hc : (shapeSensor hw d hu U).Controlled C K (-w.1) w.2.1.2.1 u)
    (D : (centre).RawMotion (j₀) Γ I)
    (hU : U (endIndex) (Match.ShapeSolve.vector (rad 0) w.2.1.2.1 u) = D.response (j₀))
    (ha : ∀ n, (F.pinned (rₐ n)).Room (a n+θ n • ((0,u,0) : Input)))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (a n))
    (hw' : ∀ n, (a n).1 = w.1) (ht : ∀ n, 0 < θ n)
    (hr : ∀ n, (rₐ n).val = (rᵦ n).val + θ n)
    (hθ : Tendsto θ atTop (𝓝 0)) (hr₀ : Tendsto (fun n => (rᵦ n).val) atTop (𝓝 r₀.val))
    (ha₀ : Tendsto a atTop (𝓝 w)) (hf : Controlled A f) :
    ∀ᶠ n in atTop, |(F.pinned (rᵦ n)).still A f (a n) -
      (F.pinned (rₐ n)).still A f (a n+θ n • ((0,u,0) : Input))| ≤ e*θ n := by
  obtain ⟨hg,hg',hv⟩ := speed_bound (u := u) (centre) hL hA hP hc.1 hc.2.1 hc.2.2.1
  let p := r.shot r₀
  have hp := sensor_test hw d hu p hg hc
  rw [hU] at hp
  have hl : A/2 ≤ -w.1 := by linarith only [hL,hA]
  obtain ⟨hm,_,hm'⟩ := r.raw (centre) hl p D
  exact r.test p (centre) hl hbad rfl hv ha hb hw' ht hr hθ hr₀ ha₀ hm hm' d
    hg hg' hC hα he hp hf

end ShapeGauges
end Critical.Shield.Method.Vary
end
