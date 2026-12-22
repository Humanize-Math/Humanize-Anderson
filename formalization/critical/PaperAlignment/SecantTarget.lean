import PaperAlignment.SecantLast

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantTargetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

theorem ZeroMassTrack.terminal_charge (h : v.ZeroMassTrack J R T p z c)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hf : HasDerivAt (line₀) e r)
    (fr : v.FreeLevel ((line₀) r)) (b₀ : v.Large X L)
    (hb : β ≤ 1/100) (hs : radiusTime (-β*L) ≤ β)
    {h₀ : v.Room (pt₀)} (d : FlatTape h₀ Γ I) (z₀ : Bounds)
    (hp : 1 ≤ d.plan.C) (hQ : 1 ≤ Q) (hσ : 0 ≤ σ)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*σ)
    (hk : ‖kinetic e‖ ≤ σ)
    (hc : 1600*d.plan.C ≤ Real.exp (5*L))
    (hC : 400*d.plan.C*(1024/β^2) ≤ 1601*Q)
    (hh : 1601*(Q*σ)+|-e.1*d.start^2| ≤ H)
    (hj : ∀ i' : ℕ, v.terminalCut ≤ i' → i' < v.grid.k → v.grid.logPoint (i'+1) = -β*L →
      RightSlope (fun u => v.jumpAt i' ((line₀) u)) r ((d.plan.slack H/2)/2)) :
    |(d.rows z₀).m d.plan.J (fixedColumn d.start (pt₀).2.1.2.1 e)| ≤ d.plan.slack H := by
  have hn := stationary_norm v.pos.le d.length hQ hσ hv hh
  have hm : 1601*(Q*σ) ≤ H := (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  have hc' := terminal_reserve (R:=0) (β:=β) d.plan hp (by simpa using hC) hc hσ hQ hm
  let g := d.shot d.plan.J
  have hH : 0 ≤ H := (by positivity : 0 ≤ 1601*(Q*σ)).trans hm
  have hl : 0 ≤ d.plan.slack H/2 :=
    div_nonneg (div_nonneg hH (mul_nonneg (by norm_num) d.plan.constant)) (by norm_num)
  have he : RightSlope (fun u => g.scalarAt (secantInput L (line₀) u)) r
      (2400*0*σ+d.plan.slack H/2) := by
    have hh' {Y : ℝ} (hy : Y = -β*L) (p' : v.Shot Y) :
        RightSlope (fun u => p'.scalarAt (secantInput L (line₀) u)) r
          (2400*0*σ+d.plan.slack H/2) := by
      subst Y
      exact h.initial_side hi hr hf fr p' (by simp) hl hj
    exact hh' d.last g
  have ht := g.final_row (f:=secantInput L (line₀)) (t:=r) (e:=e) b₀ hb d.last
    ((congrArg radiusTime d.last).le.trans hs) ((Real.exp_pos _).trans_le d.length)
    d.around (secantInput_deriv L hf) h₀ (fr.rare g d.last.le h₀) he
  refine ht.trans ((add_le_add (add_le_add le_rfl ?_) ?_).trans hc')
  · exact mul_le_mul_of_nonneg_left hk (by positivity)
  exact mul_le_mul_of_nonneg_left hn (by positivity)


end Gauge
end Critical.Shield.Method.Vary
