import Critical.JointHighInitialPrice

/-! Payment of every physical delayed comparison, using only
the past arc estimates and the actual microscopic field. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


open Alarm.OffBall.Source.Scan
set_option maxRecDepth 3400

namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (d : RareWeightedProbeFamily)

theorem payments (hm : m.Profiles) (hmv : MovingProbes m)
    {u : TailRange} (hp : Scan.PointEstimates a.visit u.f u.z u.c)
    {price : ℝ} (hr : price < 3) : a.Changes d price := by
  let M := price/((8/3)*(49/50))
  have he : Alarm.rate M = price := by unfold Alarm.rate M; ring
  rw [← he] at hr ⊢
  have hh := (a.valid 0).record.origin.start
  obtain ⟨D,hD,hpaid⟩ := a.centered_price d hm hh.hl hh.hb hmv hp
    (hr.trans (by norm_num : (3:ℝ) < 4))
  refine ⟨D,4,hD.le,Eventually.of_forall fun j R Q i k => ?_⟩
  let t : RareWeightedTestIndex := (j,R,Q,i,k)
  let f := d.asLp R i
  let g := d.asLp Q k
  let X (n) := (v n).comparison P j f g
  let Y (n) := (v n).initialPart W φ j f g
  let Z (n) (z) := X n z + Y n z
  let cost (n) := bill d t D 4 ((v n).relative j)
  have hx : Alarm.Paid a.visit M X cost := hpaid j R Q i k
  have hy : Alarm.Paid a.visit M Y (fun _ => 0) := a.initial_price d hm hmv hr j R Q i k
  have hz : Alarm.Paid a.visit M Z cost :=
    Scan.paid_sum a.large hx hy (Eventually.of_forall fun _ _ => rfl)
  change Alarm.Paid a.visit M (a.delta d t) cost
  apply Scan.mean_shift hz (a.bias_zero hmv j f g)
  filter_upwards [a.breakdown d j R Q i k,a.earlier_index j] with n hn hi
  intro z
  have hh := hn z
  dsimp only at hh
  rw [← telescope _ _ _ _ _ _ hi] at hh
  unfold t Z X Y f g comparison
  rw [hh]
  ring

end Journey
end PointCut.Look
end Critical.Shield.Method
