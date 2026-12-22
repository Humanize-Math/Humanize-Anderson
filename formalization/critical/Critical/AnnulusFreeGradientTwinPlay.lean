import Critical.AnnulusFrozenClipped
import Critical.JointOffForm
import Critical.TangentSlotChords
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeDriftPlayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {x : UnitTorus} {R M γ : ℝ} {f : UnitTorusDomain}

open Alarm.OffBall.Collar
variable {u v : Method.Tape j}
def playAmount (j : ℕ) := m.amount h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j

theorem play_addition (k : ℕ) (u : Method.Tape j) :
    (h.play j (k+1)).V u = (h.play j k).V u + s.update k (h.playAmount j k u) := by
  let g := m.replay s.grid h.symbol j (⌊A⌋₊:ℝ)
  let d := base h.data.i B h.data.c h.data.kinetic j
  let hn := s.rolling_good.2.1.1
  let b := ((g.flow s.grid hn d).layer d k).start
  let T := Screen.CutHeat.operator (div_pos (s.grid.pos (k+1)) (sq_pos_of_pos hn))
    (Seed.χ_measurable (s.grid.t (k+1))) (Seed.χ_range (s.grid.t (k+1)))
  change _ = b.V u + Screen.correction q.setup.M (s.grid.t (k+1)) T
    (Screen.multiplication ((g.paint s.grid hn d).m k u))
  rw [← (g.paint s.grid hn d).full s.grid hn d k u]
  rfl

theorem play_initial (hx : matchOn j u v x R) (hf : Screen.Supported f (testing R x)) :
    (h.play j 0).V u (f:H) = (h.play j 0).V v (f:H) := by
  let V (t : Method.Tape j) := clampedPotential B h.data.i.strength h.data.i.ε (t 0) -
    ContinuousMap.const UnitTorus ((h.data.c-1:ℝ):ℂ)
  have he : torusMultiplication (V u) (f:UnitTorusL2) =
      torusMultiplication (V v) (f:UnitTorusL2) := by
    apply Lp.ext
    filter_upwards [hf,torusMultiplication_coe (V u) (f:UnitTorusL2),
      torusMultiplication_coe (V v) (f:UnitTorusL2)] with z hz hu hv
    rw [hu,hv]
    by_cases h₀ : z ∈ testing R x
    · simp only [V,ContinuousMap.sub_apply,clampedPotential,ContinuousMap.coe_mk,hx 0 z h₀]
    · rw [hz h₀,mul_zero,mul_zero]
  change -torusMultiplication (V u) (f:H) = -torusMultiplication (V v) (f:H)
  rw [he]

/-- At each step we pay only for the change of amplitude in the ball
enlarged by the heat support. -/
theorem play_drift (hx : matchOn j u v x R) (hf : Screen.Supported f (testing R x))
    (e : ℕ → ℝ) (he : ∀ k < j, 0 ≤ e k)
    (hu : ∀ k < j, ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (k+1)) →
      |h.playAmount j k u y - h.playAmount j k v y| ≤ e k)
    {l : ℕ} (hl : l ≤ j) :
    (τ)*‖(h.play j l).V u (f:H)-(h.play j l).V v (f:H)‖ ≤
      (∑ k ∈ Finset.range l, q.setup.M*((τ)/s.grid.t (k+1))*e k)*‖(f:H)‖ := by
  induction l with
  | zero =>
    rw [h.play_initial hx hf,sub_self,norm_zero,mul_zero,
      Finset.range_zero,Finset.sum_empty,zero_mul]
  | succ k ih =>
    have hk : k < j := hl
    have hh := update_near s k (h.playAmount j k u - h.playAmount j k v) hf (he k hk) (hu k hk)
    rw [map_sub,ContinuousLinearMap.sub_apply] at hh
    rw [h.play_addition k u,h.play_addition k v,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.add_apply,add_sub_add_comm,Finset.sum_range_succ,add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (s.grid.pos _).le).trans ?_
    rw [mul_add]
    refine add_le_add (ih hk.le) ((mul_le_mul_of_nonneg_left hh (s.grid.pos _).le).trans_eq ?_)
    unfold priceAt
    ring

end Room
end Gauge
end Critical.Shield.Method.Vary
