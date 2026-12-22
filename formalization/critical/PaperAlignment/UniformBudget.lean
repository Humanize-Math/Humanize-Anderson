import PaperAlignment.UniformPrice
import PaperAlignment.UniformShift
import Critical.TransitArcGreenRoutes
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}

open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal

structure UniformBudget (C₀ K₀ F V Q : ℝ) : Prop where
  positive : 0 ≤ V
  big : 8 ≤ Q
  start : V ≤ Q
  scalar : 32*(1+C₀) ≤ V
  matrix : endPrice K₀ 2 ≤ V
  thermal : F ≤ V
  charge : Reading.charge*(5*V) ≤ Q/8

theorem uniform_budget (C₀ K₀ F W₀ : ℝ) :
    ∃ V ≥ W₀, ∃ Q : ℝ, UniformBudget C₀ K₀ F V Q := by
  obtain ⟨V,h,h₀,h₁,h₂,h₃⟩ := ((eventually_ge_atTop W₀).and
    ((eventually_ge_atTop (0:ℝ)).and ((eventually_ge_atTop (32*(1+C₀))).and
      ((eventually_ge_atTop (endPrice K₀ 2)).and (eventually_ge_atTop F))))).exists
  obtain ⟨Q,h₄,h₅,h₆⟩ := ((eventually_ge_atTop (8:ℝ)).and
    ((eventually_ge_atTop V).and (eventually_ge_atTop (8*(Reading.charge*(5*V)))))).exists
  exact ⟨V,h,Q,h₀,h₄,h₅,h₁,h₂,h₃,by linarith only [h₆]⟩

theorem constant_depth {V Q : ℝ} (d : Board g (-M,x,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀)
    (t : PairThresholds C C₀ K₀ H J R β N M θ) (hc : 1 ≤ C)
    (w : UniformBudget C₀ K₀ (1+2*q.setup.loss.K) V Q)
    (v : d.ActualRows p e σ C₀ K₀ H) (hpair : d.PairedSamples p e σ)
    (hC : 0 ≤ C₀) (hσ : 0 < σ)
    (hg : 0 < x.2.1) (hg' : 2 ≤ N*x.2.1^2) (hu : x.2.1^2 * M ≤ 64)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/5000)
    (hw : RouteBalance N θ (endPrice K₀ (markPrice H)))
    (hgain : 32*endPrice K₀ (markPrice H)*N^(1/50:ℝ) ≤ Real.sqrt N) :
    let Y := readingVelocity (s₀) x.2.1 e
    p.terminalRows.D 0 Y ≤ V*σ → p.terminalRows.F 0 Y ≤ V*σ →
    (∀ i < p.grid.part.count,
      |Real.exp (p.grid.atTime (i+1))^2*p.terminalSignal i Y 0| ≤ 32*(1+C₀)*σ) →
    (∀ i < p.grid.part.count, Fourth.Thermal.Estimate (Real.exp (p.grid.atTime (i+1))^2)
      (p.terminalIncrement i Y) (Real.exp (p.grid.atTime (i+1))^2*(V*σ))) →
    ∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ Q*σ := by
  intro Y hD hF hcarry hthermal
  let p₂ := (p.grid.geometry t.last hg hu).budget t.last.ready
  have hV := mul_nonneg w.positive hσ.le
  have hQ := hV.trans (mul_le_mul_of_nonneg_right w.start hσ.le)
  have hfy : ∀ i ≤ p.grid.part.count, p.warmSignal i Y ≤ 2*(V*σ) := by
    intro i hi
    induction i with
    | zero => rw [p.warmSignal_zero]; linarith only [hV,hF]
    | succ i ih =>
      have hi' : i < p.grid.part.count := hi
      have hb : p.warmSignal (i+1) Y ≤ p₂.d i*p.warmSignal i Y + (V*σ) := by
        have ht := (p.warmSignal_estimate i Y).transport (g:=p.terminalSignal (i+1) Y)
          (sq_pos_of_pos (Real.exp_pos (p.grid.atTime i)))
          (sq_pos_of_pos (Real.exp_pos (p.grid.atTime (i+1))))
          ((Fourth.Thermal.cut_bounds i (sq_nonneg _)).2.trans
            (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
              (p.grid.ordered (Nat.le_succ i))) 2)) (hthermal i hi')
        rw [← div_pow,← inv_div,inv_pow] at ht
        rw [FlatBoard.warmSignal,FlatBoard.warmSignal,Fourth.Thermal.cut_succ]
        exact ht
      have hscale := (p₂.flat_scale hc hi').1
      linarith only [hb,ih hi'.le,mul_le_mul_of_nonneg_right hscale (p.warmSignal_nonneg i Y)]
  have hm := mul_le_mul_of_nonneg_right w.scalar hσ.le
  have hm' : ∀ i ≤ p.grid.part.count, |p.terminalRows.m i Y| ≤ V*σ := by
    intro i hi
    exact (v.mass₂ i hi).trans (by linarith only [hm,mul_nonneg (by positivity : 0 ≤ 1+C₀) hσ.le])
  have hz : ∀ i ≤ p.grid.part.count, ‖p.terminalRows.z i Y‖ ≤ V*σ :=
    fun i hi => (v.matrix₂ i hi).trans (mul_le_mul_of_nonneg_right w.matrix hσ.le)
  have hc' : Reading.charge*(2*(V*σ)+2*(V*σ)+V*σ) ≤ Q*σ/8 := by
    linarith only [mul_le_mul_of_nonneg_right w.charge hσ.le]
  intro i hi
  induction i with
  | zero => exact hD.trans (mul_le_mul_of_nonneg_right w.start hσ.le)
  | succ i ih =>
    have hi' : i < p.grid.part.count := hi
    have hp := p.post_uniform hw hθ hθ' d.fit.low d.fit.high hg hg' hσ w.big hgain
      (ih hi'.le) (v.scalar₂ i hi') (hpair.tail i hi')
    have hcl := p.scaled_late Y hQ ((hcarry i hi').trans hm) (hm' (i+1) hi)
      (fun j hj => hz j (hj.trans hi)) (hthermal i hi') hc'
    have hres := p.warm_charge_residue (i+1) Y (show 0 ≤ Q*σ/4 by positivity)
      (fun z => hcl z (hp z))
    have hb : p.warmCharge (i+1) Y ≤ 2*(V*σ)+2*(V*σ)+V*σ := by
      unfold FlatBoard.warmCharge
      linarith only [hm' _ hi,hz _ hi,hfy _ hi,hV]
    exact hres.trans (by linarith only [hQ,(mul_le_mul_of_nonneg_left hb Reading.charge_nn).trans hc'])

end Board
end Gauge
end Critical.Shield.Method.Vary
