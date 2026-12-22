import PaperAlignment.PowerMicroClip
import Critical.TransitArcGreenBare
import Critical.TransitArcGreenHidden

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

variable (h : s.Room w)
theorem micro_same_mask (z z' : ℕ → Ω) (hh : ∀ i < k, h.mask i z = h.mask i z') :
    s.potentialAt k w z - s.potentialAt k w z' =
      s.potentialAt 0 w z - s.potentialAt 0 w z' := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [h.evolve,h.evolve,hh i (Nat.lt_succ_self i),add_sub_add_right_eq_sub]
    exact ih fun j hj => hh j (Nat.lt_succ_of_lt hj)

variable [StandardBorelSpace Ω]
theorem micro_stage (hk : k ≤ s.grid.k) (hw : A ≤ -w.1)
    (hd : 8*m.dependency ≤ A) (hφ : 8*m.d.φ.radius ≤ A)
    (hb : ρ + s.buffer ≤ A^2/2*Real.sqrt (s.grid.t k))
    (hτ : s.grid.t k ≤ A^28*s.startTime) (y : UnitTorus) :
    ∀ᵐ z ∂Board.insideRefresh W y ρ, h.Quiet k 28 y z.1 → h.Quiet k 28 y z.2 →
      s.potentialAt k w z.1 - s.potentialAt k w z.2 =
        s.potentialAt 0 w z.1 - s.potentialAt 0 w z.2 := by
  have hr (i : ℕ) (hi : i < k) : coverRadius s ρ i ≤ A^2*Real.sqrt (s.grid.t k) := by
    have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (s.grid.increasing hi hk))
      (show 0 ≤ A^2/2 by positivity)
    unfold coverRadius
    linarith only [hu,hb]
  filter_upwards [h.mask_equal_or_near hk y ρ (coverRadius s ρ)
    (fun i hi => h.hidden_cover hw hd hφ (hi.trans_le hk) ρ) hr 28] with z hz h₁ h₂
  apply h.micro_same_mask
  intro i hi
  refine (hz h₁ h₂ i hi).1 (hτ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact s.grid.start.symm.le.trans (s.grid.increasing (Nat.zero_le _) (hi.trans_le hk))

end Critical.Shield.Method.Vary.Gauge.Room
end
