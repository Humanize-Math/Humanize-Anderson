import PaperAlignment.ShapeSweepJetBudget

/-! All numerical cutoffs for the terminal test can be chosen before
the interpolated shape and the moving base point. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeSweepJetReady : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Radii Critical.Budget

structure Prepared (F : ShapeGauges W φ ψ m B A) : Prop where
  large : (F.pinned ⟨0,le_rfl,zero_le_one⟩).Large (Real.exp (2*A)) A
  budget : ChargeBudget φ ψ W A
  start : transportStart β ≤ A
  length : 40 ≤ A
  size : 32768 * (‖Lens.image‖ * (1+8/β)^2) ≤ A

theorem prepared (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hb : β ≤ 1/100000000) :
    ∀ᶠ A in atTop, ∀ F : ShapeGauges W φ ψ m B A, Prepared F := by
  filter_upwards [large_tests W (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) m B hb,
    charge_budget φ ψ W,eventually_ge_atTop (transportStart β),eventually_ge_atTop (40:ℝ),
    eventually_ge_atTop (32768 * (‖Lens.image‖ * (1+8/β)^2))] with A ha hq hs hl hm F
  exact ⟨ha A ⟨le_rfl,by linarith only [hl]⟩ _,hq,hs,hl,hm⟩

theorem Prepared.shot (r : Prepared F) (u : Shape) :
    (F.pinned u).Shot (-Critical.Budget.a*A) := by
  obtain ⟨hi,hj⟩ := (F.pinned u).test_index r.large.charges
  exact ⟨hi,hj⟩

theorem Prepared.test (r : Prepared F)
    (b : (F.pinned r₀).Shot (-Critical.Budget.a*A)) (h : (F.pinned r₀).Room w)
    {e C α τ g : ℝ} {U : (ℕ → Ω) → UnitTorusOperator} (hl : A/2 ≤ -w.1)
    (hbad : (ν₀).real (h.safe (F.grid.firstFace (-Critical.Budget.a*A)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hv : v.1 = 0) (hu : ‖v‖ ≤ Real.exp (8*A))
    (ha : ∀ n, (F.pinned (rₐ n)).Room (a n+θ n • v))
    (hb : ∀ n, (F.pinned (rᵦ n)).Room (a n))
    (hw : ∀ n, (a n).1 = w.1) (ht : ∀ n, 0 < θ n)
    (hr : ∀ n, (rₐ n).val = (rᵦ n).val + θ n)
    (hθ : Tendsto θ atTop (𝓝 0)) (hr₀ : Tendsto (fun n => (rᵦ n).val) atTop (𝓝 r₀.val))
    (ha₀ : Tendsto a atTop (𝓝 w))
    (hm : AEStronglyMeasurable U ((ν₀).restrict (h.safe (F.grid.firstFace (-Critical.Budget.a*A)))))
    (hu' : b.FixedTransport h U)
    (d : Fit N A τ) (hg : 0 < g) (hg' : g ≤ 1) (hC : 1 ≤ C)
    (hα : 10*α ≤ tau Critical.Budget.a) (he : C*Real.exp (-5*α*A) ≤ e)
    (hTest : Tested b h v 1 U (terminalPrice N A τ C g)) (hf : Controlled A f) :
    ∀ᶠ n in atTop, |(F.pinned (rᵦ n)).still A f (a n) -
      (F.pinned (rₐ n)).still A f (a n+θ n • v)| ≤ e*θ n := by
  have ht₁ := terminalPrice_bounds d hC hg hg'
  exact local_test r.large b h hf hl r.budget hbad hv hu ha hb hw ht hr hθ hr₀ ha₀ hm
    r.start le_rfl hu' ht₁.1 hTest (terminal_discount hC hα r.length r.size ht₁.2 he)

end ShapeGauges
end Critical.Shield.Method.Vary
end
