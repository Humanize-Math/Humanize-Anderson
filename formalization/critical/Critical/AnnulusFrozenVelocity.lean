import Critical.AnnulusFrozenDerivative
import Critical.MeterPath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularFrozenVelocityInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 170000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

namespace Gauge.Room
variable (h : s.Room w)
open RealAxis.HeatSymbol

local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open scoped ContinuousMap
open Tangent RollingNoise.Six

def frozenVelocity (v : Input) (z : ℕ → Ω) (D : UnitTorusOperator) : ℕ → UnitTorusOperator
  | 0 => D
  | j+1 => let d := frozenVelocity v z D j
           d + s.update j (h.frozenRate j z v d)


theorem frozen_evolve (j : ℕ) (z : ℕ → Ω) :
    h.frozenV (j+1) z = h.frozenV j z + s.update j (h.frozenMask j z) :=
  h.frozen_step j z

theorem frozen_zero (z : ℕ → Ω) :
    h.frozenV 0 z = s.potentialAt 0 w z := by
  rw [h.potential]
  rfl

def frozenJet (v : Input) (Z : (ℕ → Ω) → Scales A)
    (j : ℕ) (z : ℕ → Ω) := h.frozenVelocity v z (h.initialJet v Z z) j

theorem frozenJet_step (v : Input) (Z : (ℕ → Ω) → Scales A)
    (j : ℕ) (z : ℕ → Ω) :
    h.frozenJet v Z (j+1) z = h.frozenJet v Z j z +
      s.update j (h.frozenRate j z v (h.frozenJet v Z j z)) := by
  rw [frozenJet,frozenVelocity]
  rfl

variable {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input} (z : ℕ → Ω)

private theorem add_update {a b : ℕ → UnitTorusOperator} {D V : UnitTorusOperator}
    {f g : ℕ → C(UnitTorus,ℝ)} {x y : C(UnitTorus,ℝ)}
    (hh : Chord θ a b V D) (hc : Chord θ f g x y)
    (T : C(UnitTorus,ℝ) →L[ℝ] UnitTorusOperator) :
    Chord θ (fun n => a n+T (f n)) (fun n => b n+T (g n)) (V+T x) (D+T y) := by
  refine ⟨hh.ne,hh.fst.add ((T.continuous.tendsto _).comp hc.fst),
    hh.snd.add ((T.continuous.tendsto _).comp hc.snd),?_⟩
  apply (hh.vel.add ((T.continuous.tendsto _).comp hc.vel)).congr
  intro n
  rw [Function.comp_apply,map_smul,map_sub,add_sub_add_comm (a n),smul_add]

theorem frozen_velocity_chord (ha : ∀ n, s.Room (a n)) (hb : ∀ n, s.Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => s.potentialAt 0 (a n) z) (fun n => s.potentialAt 0 (b n) z)
      (s.potentialAt 0 w z) D) (hj : j ≤ s.grid.k) (hs : ∀ i < j, h.FrozenClean i z) :
    Chord θ (fun n => (ha n).frozenV j z) (fun n => (hb n).frozenV j z)
      (h.frozenV j z) (h.frozenVelocity v z D j) := by
  induction j with
  | zero => simpa only [frozen_zero,frozenVelocity] using cp
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj) (fun l hl => hs l (Nat.lt_succ_of_lt hl))
    have hm := frozen_mask_chord h hj z ha hb ch hh (hs k (Nat.lt_succ_self _))
    rw [Room.frozenVelocity,h.frozen_evolve]
    simp_rw [fun n => (ha n).frozen_evolve k z,fun n => (hb n).frozen_evolve k z]
    exact add_update hh hm _

end Gauge.Room
end Critical.Shield.Method.Vary

