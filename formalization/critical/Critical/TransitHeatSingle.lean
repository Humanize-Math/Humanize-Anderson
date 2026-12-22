import Critical.TransitHeatPrepared
import Critical.TransitFixedSingle
import Critical.TransitCloudRun
import Critical.TransitCloudPolynomial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatSingleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)


theorem single_local {d n l : ℕ} {C ε Z U b η D κ H : ℝ}
    (hk : PreparedWindow s d n b K η C ε D κ l) (he : 0 ≤ ε) (hb : 0 ≤ b)
    (hU : 0 ≤ U) (hZ : 0 ≤ Z) (ht : t₀ ≤ A^d*t₁) (ha : A*t₁ ≤ t₀)
    (hv : ‖V j-V i‖ ≤ 2*Z) (x y : UnitTorus)
    (hy : 24*(aperture A n*Real.sqrt t₀)+dist x y ≤ H)
    (hx : h.Vacant z x (aperture A n*Real.sqrt t₀) (t₁/8) i j)
    (hm : h.ActiveMajor z v V x (aperture A n*Real.sqrt t₀) i j (fun _ => responseGain m*U))
    (hu : V j-V i = ∑ l ∈ Finset.Ico i j, s.update l (h.maskRate l z v (V l))) :
    let T := sandwich (d₀) z v.2.1 (V i)
    let Y := Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1))) T y H)
    let X := A^(d+2)
    ‖h.sensorInserted hj z v (V j) x‖ ≤
      t₀*(X^7*(Y+Real.exp (-η*A)*(‖T‖+Z))) + rowGain m A d C ε * U := by
  have hfx : h.FrozenVacant z x (aperture A n*Real.sqrt t₀) (t₁/8) i j := by
    intro l hl ht a ha
    rw [← h.mask_sensor ((Finset.mem_Ico.mp hl).2.trans hj) z]
    exact hx l hl ht a ha
  have hm' : Frozen.Reference.Active s (fun l => h.maskRate l z v (V l)) x
      (aperture A n*Real.sqrt t₀) i j (fun _ => responseGain m*U) := by
    intro l hl
    refine ⟨(hm l hl).1,?_⟩
    intro a ha
    by_cases hf : h.mask l z a = 0
    · rw [h.inactive_rate l z v (V l) a hf,abs_zero]
      exact (hm l hl).1
    exact (hm l hl).2 a ha hf
  have hr := Frozen.Reference.single_local h hj hi z v V
    (Frozen.cube (mul_pos (by norm_num) q.setup.pos) q.setup.small) h.frozen_above
    hk he hb hU hZ ht ha hv x y hy hfx hm' hu
  rw [← h.face_sensor (hi.trans hj) ] at hr
  dsimp only
  rw [h.sensorInserted_eq hj]
  exact hr

end Room
end Gauge
end Critical.Shield.Method.Vary
