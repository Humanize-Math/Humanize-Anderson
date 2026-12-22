import PaperAlignment.EarlierRatePeaks

/-! The local insertion comparison as a cost in the true rows, rather than a bound on rate differences. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierRateCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}





variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))



def rateRowPeak (x : UnitTorus) (R : ℝ) (z : ℕ → Ω) (v : Input) (T : ℕ → Op) (j : ℕ) :=
  if hj : j < s.grid.k then ratePeak (s:=s) x R j ((h₀).earlierRow hj z v (T j)) else 0

def rateRowDifference (x : UnitTorus) (R : ℝ) (z z' : ℕ → Ω) (v : Input) (T U : ℕ → Op) (j : ℕ) :=
  if hj : j < s.grid.k then ratePeak (s:=s) x R j (fun f =>
    (h₀).earlierRow hj z v (T j) f - (h₀).earlierRow hj z' v (U j) f) else 0

def chargeRows (x : UnitTorus) (R : ℝ) (z z' : ℕ → Ω) (I : Finset ℕ) (v : Input)
    (T U : ℕ → Op) (G L c ξ : ℝ) :=
  rateAmount s I v T U (d.rateRowDifference x R z z' v T U) (d.rateRowPeak x R z' v U) G L c ξ

variable {F c ξ U₀ : ℝ}
variable {d} in
theorem earlier_charge_rows {e : s.Shot y}
    (h : d.RateGates e x z z' U₀ K F G L c ξ)
    (hU : 4*Real.exp y ≤ U₀) (hR : R ≤ U₀)
    (hi : ∀ j ∈ I, j < s.grid.firstFace y) (v : Input) (T U : ℕ → Op) :
    innerCharge s x R I (fun j => (h₀).maskRate j z v (T j)) (fun j => (h₀).maskRate j z' v (U j)) ≤
      d.chargeRows x R z z' I v T U G L c ξ := by
  refine earlier_charge_terms h hU hR hi v T U (d.rateRowDifference x R z z' v T U)
    (d.rateRowPeak x R z' v U) ?_ ?_ ?_
  · intro j
    unfold rateRowDifference
    split
    · exact le_max_left _ _
    exact le_rfl
  · intro j
    unfold rateRowPeak
    split
    · exact le_max_left _ _
    exact le_rfl
  intro j hj hj' u hu a ha l f V W₀
  have hp := h j hj' x (by rw [dist_self]; linarith only [hU,Real.exp_pos y])
  have he := hj'.trans_le e.bound
  have ha' : dist a x ≤ R/5 + 2*Real.sqrt (s.grid.t (j+1)) := by linarith only [dist_triangle a u x,hu,ha]
  obtain ⟨A₁,h₁⟩ := earlier_rate_finite (d:=d) hp.left hp.probes v (T j)
  obtain ⟨A₂,h₂⟩ := earlier_rate_finite (d:=d) hp.right hp.probes v (U j)
  unfold rateRowDifference rateRowPeak
  rw [dif_pos he,dif_pos he]
  exact ⟨ratePeak_above (s:=s) (j:=j) (Q:=fun f =>
      (h₀).earlierRow he z v (T j) f - (h₀).earlierRow he z' v (U j) f)
      ⟨A₁+A₂,fun a l => (abs_sub _ _).trans (add_le_add (h₁ a l) (h₂ a l))⟩ a ha' l,
    ratePeak_above (s:=s) (j:=j) (Q:=(h₀).earlierRow he z' v (U j)) ⟨A₂,h₂⟩ a ha' l⟩

end Board
end Gauge
end Critical.Shield.Method.Vary