import PaperAlignment.ShapeChordSwitch
import PaperAlignment.ShapeChordGauge

/-! Propagate the physical signed insertion through every earlier positive update. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

variable (h : (F.pinned r₀).Room w) (hj : j < F.grid.k) (z : ℕ → Ω)
local notation "τ" => F.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

open scoped ContinuousMap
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

theorem joint_velocity_chord (ha : ∀ n, (F.pinned (rₐ n)).Room (a n)) (hb : ∀ n, (F.pinned (rᵦ n)).Room (b n))
    (ch : Chord θ a b w v) {D : UnitTorusOperator}
    (cp : Chord θ (fun n => (F.pinned (rₐ n)).potentialAt 0 (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt 0 (b n) z)
      ((F.pinned r₀).potentialAt 0 w z) D) (hj : j ≤ F.grid.k) (hs : ∀ i < j, h.Clean i z) :
    Chord θ (fun n => (F.pinned (rₐ n)).potentialAt j (a n) z) (fun n => (F.pinned (rᵦ n)).potentialAt j (b n) z)
      ((F.pinned r₀).potentialAt j w z) (h.velocity v z D j) := by
  induction j with
  | zero => exact cp
  | succ k ih =>
    have hh := ih (Nat.le_of_succ_le hj) (fun l hl => hs l (Nat.lt_succ_of_lt hl))
    have hm := joint_mask_chord h hj z ha hb ch hh (hs k (Nat.lt_succ_self _))
    rw [Room.velocity,h.evolve]
    have ee (r : Shape) (u : Input) (g : (F.pinned r).Room u) :
        (F.pinned r).potentialAt (k+1) u z = (F.pinned r).potentialAt k u z +
          (F.pinned r₀).update k (g.mask k z) := by
      rw [g.evolve]
      rfl
    simp_rw [fun n => ee _ _ (ha n),fun n => ee _ _ (hb n)]
    exact add_update hh hm ((F.pinned r₀).update k)


end ShapeGauges
end Critical.Shield.Method.Vary
end