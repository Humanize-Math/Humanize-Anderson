import Critical.TransitFlatLast

noncomputable section
namespace Critical.Trajectory
open Filter Set Topology

theorem RightSlope.two {x : ℕ → ℝ → ℝ} {a b : ℕ} {t V : ℝ} (hv : 0 ≤ V)
    (hl : a ≤ b) (hu : b ≤ a+2)
    (h : ∀ i, a ≤ i → i < b → RightSlope (fun s => x (i+1) s - x i s) t (V/2)) :
    RightSlope (fun s => x b s - x a s) t V := by
  rcases (show b = a ∨ b = a+1 ∨ b = a+2 by omega) with rfl|rfl|rfl
  · intro ε he
    filter_upwards with u
    simpa using add_nonneg hv he.le
  · intro ε he
    filter_upwards [h a le_rfl (Nat.lt_succ_self a) ε he] with u hu'
    exact hu'.trans (by linarith only [hv])
  intro ε he
  filter_upwards [h a le_rfl (by omega) _ (half_pos he),
    h (a+1) (by omega) (by omega) _ (half_pos he)] with u h₀ h₁
  rw [show (x (a+2) u - x a u) - (x (a+2) t - x a t) =
       (x (a+1) u - x a u - (x (a+1) t - x a t)) +
       (x (a+2) u - x (a+1) u - (x (a+2) t - x (a+1) t)) by ring,add_div]
  exact (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans_eq (by ring))

end Critical.Trajectory

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatTwoInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)




variable (g : Gauge W φ m B A)



open Trajectory (RightSlope)

theorem jump_slope {f : ℝ → State} {V : ℝ} (hv : 0 ≤ V)
    (h : ∀ i, g.terminalCut ≤ i → i < g.grid.k → g.grid.logPoint (i+1) = -β*A →
      RightSlope (fun u => g.jumpAt i (f u)) t (V/2)) :
    RightSlope (fun u => g.lastJump (f u)) t V := by
  obtain ⟨hl,hu,he⟩ := g.cut_range
  simp_rw [g.jump_range]
  exact RightSlope.two (x:=fun i u => heightAt (g.sample (f u)) P i (-β*A)) hv hl hu
    (fun i hi hj => h i hi hj (he i hi hj))

end Gauge
end Critical.Shield.Method.Vary
