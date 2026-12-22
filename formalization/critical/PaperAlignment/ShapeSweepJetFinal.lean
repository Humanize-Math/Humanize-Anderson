import PaperAlignment.ShapeSweepJetComplete
import PaperAlignment.ShapeSweepTestTable

/-! Local comparison at fixed length A in the physical (mass, coupling,
kinetic matrix) coordinates. The two endpoints may move simultaneously. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetFinal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {a : ℕ → State} {θ : ℕ → ℝ} {v : Input}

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
variable {τ C K L : ℝ} {x : State} (hw : ∀ᶠ u in 𝓝 ((-A,x,0) : Input), (F.pinned r₀).Room u)
    (d : Fit N A τ) (hu : β ≤ 1/100000000)
    {U : ℕ → Bloc → (ℕ → Ω) → Op}
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rad" => Tangent.Radii.radius N A τ
local notation "centre" => hw.self_of_nhds

variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ]
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)

theorem TapeReady.final_test (r : TapeReady F) {u : State} {α e : ℝ}
    (hA : 64 ≤ A) (hP : Match.ShapeSolve.price C K ≤ A)
    (hbad : (ν₀).real ((centre).safe (j₀))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hC : 1 ≤ C) (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (he : C*Real.exp (-5*α*A) ≤ e)
    (hc : (shapeSensor hw d hu U).Controlled C K A x.2.1 u)
    (D : (centre).RawMotion (j₀) Γ I)
    (hU : U (endIndex) (Match.ShapeSolve.vector (rad 0) x.2.1 u) = D.response (j₀))
    (ha : ∀ n, (F.pinned (rₐ n)).Room (-A,a n+θ n • u,0))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (-A,a n,0))
    (ht : ∀ n, 0 < θ n)
    (hr : ∀ n, (rₐ n).val = (rᵦ n).val + θ n)
    (hθ : Tendsto θ atTop (𝓝 0)) (hr₀ : Tendsto (fun n => (rᵦ n).val) atTop (𝓝 r₀.val))
    (ha₀ : Tendsto a atTop (𝓝 x)) (hf : Controlled A f) :
    ∀ᶠ n in atTop, |(F.pinned (rᵦ n)).still A f (-A,a n,0) -
      (F.pinned (rₐ n)).still A f (-A,a n+θ n • u,0)| ≤ e*θ n := by
  let c (n : ℕ) : Input := (-A,a n,0)
  have hc' : (shapeSensor hw d hu U).Controlled C K (-(-A)) x.2.1 u := by
    rw [neg_neg]
    exact hc
  have hh (n : ℕ) : c n + θ n • ((0,u,0) : Input) = (-A,a n+θ n • u,0) := by
    simp [c]
  have ha' (n) : (F.pinned (rₐ n)).Room (c n + θ n • ((0,u,0) : Input)) := by
    rw [hh]
    exact ha n
  have ht' : Tendsto c atTop (𝓝 ((-A,x,0) : Input)) :=
    tendsto_const_nhds.prodMk_nhds (ha₀.prodMk_nhds tendsto_const_nhds)
  have hres := r.test_sensor hw d hu (a := c) (by exact (neg_neg A).ge)
    hA hP hbad hC hα he hc' D hU ha' hb (fun _ => rfl) ht hr hθ hr₀ ht' hf
  filter_upwards [hres] with n hn
  rw [hh] at hn
  exact hn

end ShapeGauges
end Critical.Shield.Method.Vary
end
