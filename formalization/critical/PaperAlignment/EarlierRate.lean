import PaperAlignment.EarlierSensitivity
import PaperAlignment.EarlierSlope
import Critical.AnnulusFreeGradientTwinNearby
import Critical.MeterSensorJets

/-! A two-sample comparison of the actual mask derivative through the local tested variations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}


variable {c : ℝ}

def earlierRateFee (G L c U Y H₁ H₂ F : ℝ) :=
  G*L*(1+L)*(U + (H₁+H₂)*F + 1/c*(Y+H₂*F))

theorem SensorPair.earlier_rate (p : h.SensorPair hj z z' x K M C F G L c)
    (v v' : Input) (D D' : Op) (hU : 0 ≤ U) (hY : 0 ≤ Y)
    (hu : ∀ y, dist y x ≤ r₁ → ∀ l, let f := (m.probes (r₁)).p l y
      |h.earlierRow hj z v D f - h.earlierRow hj z' v' D' f| ≤ U ∧
      |h.earlierRow hj z' v' D' f| ≤ Y) :
    ‖h.maskRate j z v D x-h.maskRate j z' v' D' x‖ ≤
      earlierRateFee G L c U Y (earlierFormFee s j v D) (earlierFormFee s j v' D') F := by
  have hc := zero_lt_one.trans_le p.base
  have hf := p.left.nonneg
  have ha := earlierFormFee_nn s j v D
  have hb := earlierFormFee_nn s j v' D'
  rw [h.rate_sensor hj,h.rate_sensor hj]
  unfold earlierRateFee
  refine earlier_drive_response p.cutoff v v' D D' (by positivity) (by positivity)
    (by positivity) x p.drive hj p.probes p.threshold p.vector ?_ ?_
  · intro y hy
    exact (p.left.earlier_pair p.right y v v' D D' hU hY (hu y hy)).1
  intro y hy
  exact (p.left.earlier_pair p.right y v v' D D' hU hY (hu y hy)).2

theorem earlier_rate_pair {k : ℕ} (hk : k ≤ s.grid.k) (hj : j < k)
    (hp : RateProbes s K) (hd : ProbeDifferential m (K^2/(δ₀)) L) (ha : PairDifferential ψ 2 G)
    (hz : z ∈ h.safe k) (hz' : z' ∈ h.safe k)
    (p : h.Panel (hj.trans_le hk) z M C F) (p' : h.Panel (hj.trans_le hk) z' M C F)
    (he : h.ProbeClose (hj.trans_le hk) z z' x T c)
    (hT : 0 ≤ T) (hc : 1 ≤ c) (hK : 2*|K| * T ≤ c) (hf : 4*c*F ≤ τ) :
    h.SensorPair (hj.trans_le hk) z z' x K M C F G L c := by
  rw [← h.frozenSafe_eq hk] at hz hz'
  exact he.pair hp hd ha ((h.frozenSafe_good hz).2 _ hj) ((h.frozenSafe_good hz').2 _ hj)
    p p' hT hc hK hf

end Room
end Gauge
end Critical.Shield.Method.Vary