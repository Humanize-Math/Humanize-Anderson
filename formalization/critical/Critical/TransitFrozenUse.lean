import Critical.TransitFixedCascade
import Critical.AnnulusFrozenGain

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenUseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Shot Shot.Backheat

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

/-- Evolution of the actual bounded part with the decision reference fixed. -/
def FrozenFollows (h : s.Room w) (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
    (i j : ℕ) : Prop :=
  ∀ l ∈ Finset.Ico i j, V (l+1) = V l + s.update l (h.frozenRate l z v (V l))

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "d₀" => h.frozenFace (hi.trans hj)
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

theorem frozen_decision_response (hc : h.FrozenFollows z v V i j) :
    Frozen.Reference.Response h (decisionMatrix) z v V
      (fun l => h.frozenRate l z v (V l)) i j where
  silent l _ := h.frozen_inactive l z v (V l)
  gain l _ _ := h.frozen_local_sensor (j:=l) z v (V l)
  evolve := hc

/-- On a sparse history the contribution of the kinetic velocity is absorbed
in the exponentially small error. The leading cost uses only the locally
heated bilinear form at the earlier physical inverse. -/
theorem frozen_cascade {d n k l : ℕ} {η C ε Z b D κ : ℝ}
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hp : FrozenWindow s d n b K η C ε D κ l)
    (hk : j ≤ k) (ht : A*t₁ ≤ t₀) (hD : t₀ ≤ A^d*t₁)
    (hs : Cloud.CompactPast s.grid (fun l => h.frozenMask l z) k n d A)
    (x : UnitTorus) (hv : h.FrozenVacant z x (A^2*Real.sqrt t₀) (t₁/8) i j)
    (hc : h.FrozenFollows z v V i j)
    (hZ : ∀ l ∈ Finset.Icc i j, ‖V l‖ ≤ Z) :
    let T := sandwich (d₀) z v.2.1 (V i)
    let H := Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1))) T x (24*(A^2*Real.sqrt t₀)))
    ‖h.frozenVectorRate j z v (V j) x‖ ≤
      (A^(d+2))^(6*n+7) * (t₀*H + Real.exp (-η*A)*(‖kinetic v.2.1‖+‖T‖+2*Z)) :=
  Frozen.Reference.local_cascade h hj hi z v V (Frozen.cube (hd₀) q.setup.small)
    h.frozen_above he hb hp hk ht hD hs x hv (h.frozen_decision_response z v V hc) hZ

end Room

end Gauge
end Critical.Shield.Method.Vary
