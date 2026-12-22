import PaperAlignment.CommonPrescribedGate
import Critical.MeterPath

/-! Iteration of the actual increments and switch derivatives. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonPrescribedLevelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open Method Method.Vary Method.MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open VaryMatrix

variable {t δ : ℝ} {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
variable {Gₐ : KineticMatrix} {hₐ : matrixCube Gₐ (1/8)}
local notation "decisionMatrix" => matrixHeat Gₐ hₐ

namespace Plane
open scoped ContinuousMap
variable (h : Plane s hₐ w)

theorem evolve (j : ℕ) (z : Space Ω) : h.phase (j+1) z = h.phase j z + s.update j (h.mask j z) :=
  h.allowed.evolve hₐ z j

def velocity (v : Input) (z : Space Ω) (D : UnitTorusOperator) : ℕ → UnitTorusOperator
  | 0 => D
  | j+1 => let d := velocity v z D j
           d + s.update j (h.maskRate j z v d)


variable (z : Space Ω)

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

theorem velocity_chord (ha : ∀ n, Plane s hₐ (a n)) (hb : ∀ n, Plane s hₐ (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (ha n).phase 0 z) (fun n => (hb n).phase 0 z)
      (h.phase 0 z) D) (hj : j ≤ s.grid.k) (hs : ∀ i < j, h.Clean i z) :
    Chord θ (fun n => (ha n).phase j z) (fun n => (hb n).phase j z)
      (h.phase j z) (h.velocity v z D j) := by
  induction j with
  | zero => exact cp
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj) (fun l hl => hs l (Nat.lt_succ_of_lt hl))
    have hm := mask_chord h hj z ha hb ch hh (hs k (Nat.lt_succ_self _))
    rw [Plane.velocity,h.evolve]
    simp_rw [fun n => (ha n).evolve k z,fun n => (hb n).evolve k z]
    exact add_update hh hm _

#print axioms velocity_chord
end Plane
end Critical.Shield.Prescribed
