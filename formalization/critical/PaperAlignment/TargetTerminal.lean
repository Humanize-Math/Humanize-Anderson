import PaperAlignment.TargetSlope
import PaperAlignment.SecantRawTerminal

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetTerminalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000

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

open Tangent.Radii Tangent.Cylindrical.Local.Lattice
variable {θ S U V M : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
variable {hb : β ≤ 1/100000000}

variable {ρ₀ : ℝ}

theorem TargetTrack.raw_terminal_bound (h : v.TargetTrack J R T ρ₀ p z c)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hf : HasDerivAt (line₀) e r)
    (fr : v.FreeLevel ((line₀) r))
    (b₀ : v.Large X L) (hβ : β ≤ 1/100) (hs : radiusTime (-β*L) ≤ β)
    (hσ : 0 ≤ σ) (hcost : 48*(1024/β^2)*‖e.2.2‖ ≤ σ)
    (hv : ‖((0,e,0):Input)‖ ≤ Real.exp (4*L)*H)
    (hU : |2*((line₀) r).2.1*e.2.1*ρ₀| ≤ σ/6)
    (h₁ : 12*H ≤ Real.exp (5*L)*σ)
    (hj : ∀ j, v.terminalCut ≤ j → j < v.grid.k → v.grid.logPoint (j+1) = -β*L →
      RightSlope (fun s => v.jumpAt j ((line₀) s)) r ((σ/3)/2)) :
    v.TerminalControl ((line₀) r) (-e) σ := by
  have hsmall : (4*Real.exp (-(9*L)))*‖((0,e,0):Input)‖ ≤ σ/3 := by
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
    rw [show (4*Real.exp (-(9*L)))*(Real.exp (4*L)*H) =
      4*H / Real.exp (5*L) by
        rw [div_eq_mul_inv,← Real.exp_neg,show -(5*L) = -(9*L)+4*L by ring,Real.exp_add]
        ring,div_le_iff₀ (Real.exp_pos _)]
    linarith only [h₁]
  intro hw₀ hw p₀
  have hg : 0 < (pt₀).2.1.2.1 :=
    pos_of_mul_pos_left (Real.pi_pos.trans_le hw₀.inside.strength.1) (Real.sqrt_nonneg _)
  have he := h.initial_side hi hr hf fr p₀ hU (by positivity : 0 ≤ σ/3) hj
  have hu := p₀.final_row (f:=secantInput L (line₀)) (t:=r) (e:=e) b₀ hβ rfl hs
    (show (0:ℝ) < 1 by norm_num) hw (secantInput_deriv L hf) hw₀ (fr.rare p₀ le_rfl hw₀) he
  have heq : ((0,-e,0):Input) = -((0,e,0):Input) := by
    simp only [Prod.neg_mk,neg_zero]
  rw [Shot.mass_physical,fixedColumn_eq zero_lt_one hg] at hu
  rw [heq]
  refine hu.trans ?_
  change _ + 1024/β^2 * ‖e.2.2‖ + _ ≤ _
  linarith only [hcost,hsmall,hσ]

end Gauge
end Critical.Shield.Method.Vary
