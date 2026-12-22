import Critical.SpatialRestartFourthSolve
import Critical.SpatialDynamic
import Critical.SpatialRestartFourthMotion
import Critical.SpatialRestartFourthJacketCost
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}

open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}


open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}

theorem W_back (x : UnitTorus) (s κ : ℝ) (u v : UV) : W x s κ v ≤ W x s κ u + W x s κ (u-v) := by
  rw [W,W,W,map_sub]
  simpa only [sub_sub_cancel] using norm_sub_le
    (Decay.weight (radial x s κ) u) (Decay.weight (radial x s κ) u - Decay.weight (radial x s κ) v)

set_option maxHeartbeats 87000 in
theorem raw_slot (h : Channel a W₀ j w M hG) (hs : Small s)
    (ht : a.τ ≤ s^2) (hu : s^2 ≤ w^2) (hf : 0 < t) (he : s^2 = 3*t)
    (hd : 0 < d) (hd' : d ≤ 1) (hq : Discount o a W₀ j s d z x)
    (f : UnitTorusDomain) :
    ‖value hG hf f x - value hG (by positivity : 0 < 4*t) f x‖ ≤
      cellFee o q*d*(W x s o.η f/s^2) + 6*o.C/β*W x s o.κ (behind a j s z f) := by
  obtain ⟨y,hy⟩ := h.retain hs.pos ht hu le_rfl
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h.plan.one))
  have hg := (o.green hs hG y z (hy.symbol.trans h.symbol) hy.time (hy.ready z)).1
  have hk : 0 ≤ o.D*d := mul_nonneg (zero_le_one.trans o.hd) hd.le
  have hh' : o.η ≤ max o.κ o.ξ :=
    le_trans (by linarith only [o.half,o.hk] : o.η ≤ o.κ) (le_max_left _ _)
  have hβ := q.beta
  have hc := o.hc
  refine (increment_bound hG y z (hy.symbol.trans h.symbol) hf (hy.time.trans he)
    hs.pos hy.time (o.smooth hs o.hk (le_max_left _ _)) (o.smooth hs o.he hh') hg
    f x hk o.hB (o.charge hs hk y z x (hq.2 y hy))).trans ?_
  rw [hy.phase]
  have hi : o.η ≤ o.κ := by linarith only [o.half,o.hk]
  have hx := adjacent h.base h.plan h.bound hs.pos hs.unit ht o.hk.le o.half
    (o.masks hs o.hk le_rfl) (o.masks hs o.he hi) hd hd' hq.1 f
  have hh : W x s o.κ ((a.pre (lastAt a.r j (s^2))).A z f) ≤
      W x s o.κ (behind a j s z f) + localFee q*d*(W x s o.η f/s^2) := by
    exact (W_back x s o.κ (behind a j s z f) ((a.pre (lastAt a.r j (s^2))).A z f)).trans
      (add_le_add le_rfl hx)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 6*o.C/β))).trans_eq ?_
  unfold cellFee
  ring


end Critical.Shield.Spatial.Quartic
