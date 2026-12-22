import PaperAlignment.EarlierFocusedSingle
import PaperAlignment.EarlierFocusedFees
import PaperAlignment.EarlierProbeGate

/-! Convert normalized probe tests to a step for the active-level recursion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedGateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1700000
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

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}


variable {h : s.Room w} {hj : j < s.grid.k} {v : Input} {V V' : Op}
local notation "t₀" => s.grid.t (j+1)

theorem earlier_focus_single_gate (p : h.Panel hj z A F ξ)
    (hp : RateProbes s K) (ha : PairDifferential ψ 2 G)
    (hd : ProbeDifferential m (K^2/(10*q.setup.δ)) L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hR : Real.sqrt (t₀) ≤ R)
    (hF : earlierFormFee s j v V*ξ ≤ (t₀)*Z)
    (hu : ∀ a : UnitTorus, dist a x ≤ 5*R → ∀ l, let f := (m.probes (r₁)).p l a
      |h.earlierRow hj z v V f| ≤ (t₀)*(C*(Z+D))) :
    earlierWeight s x R j 0 (h.maskRate j z v V) ≤
      focusMultiplier q.setup.M G L C*(Z+D) := by
  have ht := s.grid.pos (j+1)
  have hg := zero_le_one.trans ha.positive
  have hl := hd.nonneg
  have hf := p.nonneg
  have hc₀ := earlierFormFee_nn s j v V
  refine le_trans ?_ (focus_fee q.setup.nonneg hg hl ht hD hF)
  refine mul_le_mul_of_nonneg_left (earlierPeak_le (by positivity) ?_) (div_nonneg q.setup.nonneg ht.le)
  intro u hu'
  rw [sub_zero,← Real.norm_eq_abs]
  exact p.earlier_single hp ha hd v V (by positivity) u (fun a h₁ =>
    hu a (by linarith only [hu',h₁,hR,dist_triangle a u x,Real.sqrt_nonneg (t₀)]))

theorem earlier_focus_pair_gate
    (p : ∀ u, dist u x ≤ 2*R → h.SensorPair hj z z' u K A F ξ G L c)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hc : 1/c ≤ E)
    (hR : Real.sqrt (t₀) ≤ R)
    (hF : earlierFormFee s j v V*ξ ≤ (t₀)*(Z*E))
    (hF' : earlierFormFee s j v V'*ξ ≤ (t₀)*(Z*E))
    (hu : ∀ a : UnitTorus, dist a x ≤ 5*R → ∀ l, let f := (m.probes (r₁)).p l a
      |h.earlierRow hj z v V f - h.earlierRow hj z' v V' f| ≤ (t₀)*(C*(Z*E+D)) ∧
      |h.earlierRow hj z' v V' f| ≤ (t₀)*(C*Z)) :
    earlierWeight s x R j (h.maskRate j z v V) (h.maskRate j z' v V') ≤
      focusPairMultiplier q.setup.M G L C*(Z*E+D) := by
  have ht := s.grid.pos (j+1)
  have hr := Real.sqrt_nonneg (t₀)
  have h₁ := p x (by rw [dist_self]; linarith only [hr,hR])
  have hg := zero_le_one.trans h₁.cutoff.positive
  have hl := h₁.threshold.nonneg
  have hf := h₁.left.nonneg
  have hc₀ := earlierFormFee_nn s j v V
  have hc₀' := earlierFormFee_nn s j v V'
  have hc' := zero_lt_one.trans_le h₁.base
  have he : 0 ≤ E := le_trans (by positivity) hc
  refine le_trans ?_ (focus_pair_fee q.setup.nonneg hg hl h₁.base hC ht hZ hD hc hF hF')
  refine mul_le_mul_of_nonneg_left (earlierPeak_le ?_ ?_) (div_nonneg q.setup.nonneg ht.le)
  · unfold earlierRateFee; positivity
  intro u hu'
  rw [ContinuousMap.sub_apply,abs_sub_comm,←Real.norm_eq_abs]
  exact (p u (by linarith only [hR,hu',hr])).earlier_rate v v V V' (by positivity)
    (by positivity) (fun a h₁ => hu a (by linarith only [hu',h₁,hR,dist_triangle a u x,hr]))

end Board
end Gauge
end Critical.Shield.Method.Vary