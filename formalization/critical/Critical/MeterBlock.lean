import Critical.MeterSpeed

/-! Readouts between block endpoints. The powers used here leave
space for a polynomial loss inside a block and its rounded radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
open Trajectory (Rules velocities direction)
open Trajectory.Chart (moveCost)
open Lifts (MatrixData)
variable {C b : ℝ} {r : Rules}

namespace Pivot
variable (a : Pivot C N) (ρ : State)

structure Read (A y : ℝ) (i : ℕ) (u : ℝ) : Prop where
  index : i ≤ a.p.J
  positive : 0 ≤ u
  price : u ≤ Real.exp (A/32)
  origin : a.p.s 0 ≤ Real.exp (-3*A/4)
  radius : Real.exp y ≤ Real.exp (A/8)*a.p.s i

theorem read_bound (he : a.hit ρ) {i : ℕ} {u : ℝ} (h : a.Read A y i u) :
    0 ≤ u*(a.series ρ).D i ∧
    u*(a.series ρ).D i ≤ 4*(1+C)*Real.exp ((-A/2-y)/4) := by
  have hc := a.ready.constant
  have hi := a.p.radius i h.index
  have hh : a.p.s 0/a.p.s i ≤ Real.exp (-3*A/4 + A/8 - y) := by
    rw [Real.exp_sub,Real.exp_add,div_le_div_iff₀ hi (Real.exp_pos _),mul_assoc]
    exact mul_le_mul h.origin h.radius (Real.exp_pos _).le (Real.exp_pos _).le
  have hg := Real.rpow_le_rpow
    (div_pos (a.p.radius 0 (Nat.zero_le _)) hi).le hh (by norm_num : (0:ℝ) ≤ 1/4)
  have hd := ((a.chain ρ).nonneg i h.index).1
  refine ⟨mul_nonneg h.positive hd,(mul_le_mul h.price
    ((a.all_decay ρ he i h.index).trans (mul_le_mul_of_nonneg_left hg
      (by positivity))) hd (Real.exp_pos _).le).trans_eq ?_⟩
  rw [← Real.exp_mul,mul_left_comm,← Real.exp_add]
  congr 2
  ring

def Transfers (w : Input) (p : s.Shot y) : Prop :=
  ∀ h : s.Room w, h.Exclusion (s.grid.firstFace y) (Gauge.crudePrice m) ∧
    ∃ (U : (ℕ → Ω) → UnitTorusOperator) (i : ℕ) (u : ℝ),
      p.Annular w U ∧ p.Points h (direction (a.move ρ)) U (u*(a.series ρ).D i) ∧
        a.Read A y i u

theorem terminal (he : a.hit ρ) (hc : C ≤ N) (ha : N ≤ A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) {p : s.Shot y} (ht : a.Transfers ρ w p) :
    p.Terminal w (direction (a.move ρ)) (4*(1+C)) := by
  refine ⟨a.speed_bound ρ he hc ha,fun h => ?_⟩
  obtain ⟨hf,U,i,u,hu,hp,hr⟩ := ht h
  obtain ⟨h₁,h₂⟩ := a.read_bound ρ he hr
  exact ⟨hf,U,-A/2,_,hu,hp.oscillation hw,le_rfl,h₁,h₂⟩

end Pivot
end Critical.Shield.Method.Vary
