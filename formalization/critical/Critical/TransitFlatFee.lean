import Critical.TransitFlatJump
import Critical.TransitFlatSpeed
import Critical.TransitLevelFree
import Critical.StripRightSlope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatFeeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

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
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

variable {f : ℝ → ℝ} {a : ℝ}




open Trajectory (RightSlope)
variable {U : ℝ}

theorem coupling_fee (h : g.LevelPath J R T w y a u f)
    (ht : t ∈ Ioo (0:ℝ) 1) (e : Ends (β/2) D₀ (j+1) w y)
    (d : Window D₀ T (scale (j+1))) (hm : D₀/scale (j+1) ≤ 1/128) :
    |2*couplingAt (j+1) w y t * deriv (couplingAt (j+1) w y) t *
        terminalValue (g.sample (levelState j w y f t)) P| ≤
      2400*R*naturalSize (j+1) w y := by
  have hn := scale_pos (j+1)
  have he := (coupling_gain e d (by linarith only [q.short]) hm ht).1
  have hr : 0 ≤ R := by linarith only [h.price,abs_nonneg u]
  have hv : |terminalValue (g.sample (levelState j w y f t)) P| ≤ (3/2)*R :=
    (congrArg abs (h.level _ (Ioo_subset_Icc_self ht)).actual.symm).le.trans h.price
  have ha : Secant.weight (scale (j+1)) (firstChange (j+1) w y) (secondChange w y) =
      naturalSize (j+1) w y*scale (j+1) := by
    rw [Secant.weight,naturalSize,add_mul,div_mul_cancel₀ _ hn.ne']
    ring
  rw [ha,sq,← mul_assoc,← mul_assoc (1600:ℝ)] at he
  have hk : |2*couplingAt (j+1) w y t * deriv (couplingAt (j+1) w y) t| ≤
      1600*naturalSize (j+1) w y := by
    refine (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [d.large] :
      1 ≤ scale (j+1))).trans (le_of_mul_le_mul_right ?_ hn)
    exact he
  rw [abs_mul]
  exact (mul_le_mul hk hv (abs_nonneg _) ((abs_nonneg _).trans hk)).trans_eq (by ring)

end Gauge
end Critical.Shield.Method.Vary
