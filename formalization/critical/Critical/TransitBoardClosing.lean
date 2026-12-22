import Critical.TransitBoardSpeed
import Critical.TransitArcBackClosing

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBoardClosingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 870000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}


variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)


variable {X H : ℝ}
local notation "A₀" => scale (j+1)
local notation "t₀" => -(β/2) * A₀
local notation "cost₀" => naturalSize (j+1) w y
local notation "w₀" => levelInput j w y f t
local notation "v₀" => Prod.fst (Prod.snd (levelVelocity j w y f t))
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h : g.Room (levelInput j w y f t)}

variable {C : ℝ}

open Tangent.Radii
open Tangent.Cylindrical.Local.Lattice


namespace FlatBoard

omit [StandardBorelSpace Ω] [Nonempty Ω] in
/-- At the terminal face only the slope of the jumps has to be controlled.
The normalization may be chosen independently of the iteration budget. -/
theorem fixed_terminal {σ : ℝ} (path : g.LevelPath J R T w y a u f)
    (ht : t ∈ Ioo (0:ℝ) 1) (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (A₀)) (hm : D₀/(A₀) ≤ 1/128)
    (b : g.Large X (A₀)) (hb : β/2 ≤ 1/100) (hs : radiusTime (t₀) ≤ β/2)
    (pt : g.LevelPoint w y f t) (hf : g.FreeLevel (levelState j w y f t))
    (hσ : 0 ≤ σ) (hcost : (2400*R+1024/(β/2)^2)*(cost₀) ≤ σ/3)
    (hv : ‖((0,(v₀),0):Input)‖ ≤ Real.exp (4*(A₀))*H)
    (h₁ : 12*H ≤ Real.exp (5*(A₀))*σ)
    (hj : ∀ i, g.terminalCut ≤ i → i < g.grid.k → g.grid.logPoint (i+1) = (t₀) →
      RightSlope (fun s => g.jumpAt i (levelState j w y f s)) t ((σ/3)/2)) :
    g.TerminalControl (levelState j w y f t) (-(v₀)) σ := by
  have ha := scale_pos (j+1)
  have he := coupling_fee path ht e d hm
  have hk : ‖kinetic (v₀)‖ ≤ (cost₀) :=
    le_add_of_nonneg_right (div_nonneg (abs_nonneg _) ha.le)
  have hsmall : (4*Real.exp (-(9*(A₀))))*‖((0,(v₀),0):Input)‖ ≤ σ/3 := by
    refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
    rw [show (4*Real.exp (-(9*(A₀))))*(Real.exp (4*(A₀))*H) =
      4*H / Real.exp (5*(A₀)) by
        rw [div_eq_mul_inv,← Real.exp_neg,show -(5*(A₀)) = -(9*(A₀))+4*(A₀) by ring,Real.exp_add]
        ring,div_le_iff₀ (Real.exp_pos _)]
    linarith only [h₁]
  intro h hw p
  have hg : 0 < (w₀).2.1.2.1 :=
    pos_of_mul_pos_left (Real.pi_pos.trans_le h.inside.strength.1) (Real.sqrt_nonneg _)
  have hr := jump_slope (g:=g) (f:=levelState j w y f) (by positivity : 0 ≤ σ/3) hj
  have he' := pt.first ht hf p he hr
  have hu := p.final_row (f:=levelInput j w y f) (t:=t) (e:=(v₀)) b hb rfl hs
    (show (0:ℝ) < 1 by norm_num) hw pt.velocity h (hf.rare p le_rfl h) he'
  have heq : ((0,-(v₀),0):Input) = -((0,(v₀),0):Input) := by
    simp only [Prod.neg_mk,neg_zero]
  rw [Shot.mass_physical,fixedColumn_eq zero_lt_one hg] at hu
  rw [heq]
  refine hu.trans ?_
  linarith only [hcost,hsmall,mul_le_mul_of_nonneg_left hk
    (show 0 ≤ 1024/(β/2)^2 by positivity)]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
