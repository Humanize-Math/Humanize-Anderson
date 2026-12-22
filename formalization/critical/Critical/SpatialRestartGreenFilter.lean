import Critical.SpatialRestartGreenHalf

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenFilterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

open Reading


def pressure (b : Contact Y β) (z : Y) (x : UnitTorus) (r κ : ℝ) :=
  b.S * Real.sqrt (Shot.Thermal.energy (Shot.warm_pos b.positive)
    (b.field z) 0 (Decay.radial x r κ))

theorem filtered {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hb : b.a = matrixHeat G hG) (hr : b.S ≤ r^2) (hs : Spatial.Smooth r κ C)
    (he : a.b.ref.D = b.b.ref.D) (h : a.a = b.a) (hl : b.S ≤ a.S)
    (z : Y) (x : UnitTorus) {P : ℝ} (hP : 0 ≤ P)
    (hf : LocalLeg (Shot.warm_pos b.positive) (earlierColumn a b z x) x r κ L)
    (hg : LocalLeg (Shot.warm_pos b.positive) (bridge a b (Reading.pulse a x)) x r κ L)
    (hins : (1+b.S*‖b.field z‖)*‖Reading.inserted a b z x‖ ≤ P*L)
    (hsm : pressure b z x r κ ≤ P) :
    LocalLeg (Shot.warm_pos b.positive) (earlierColumn a b z x - bridge a b (Reading.pulse a x))
      x r (κ/2) (Real.sqrt (2*(4*a.S/b.S*(3*P)))*L) := by
  obtain ⟨u,hu,hef⟩ := hf
  obtain ⟨v,hv,heg⟩ := hg
  have ha := a.positive
  have hb' := b.positive
  have hL : 0 ≤ L := (norm_nonneg _).trans hu
  refine ⟨u-v,half_difference x (by positivity) hu hv ?_,by rw [map_sub,hef,heg]⟩
  have hτ : 2*(b.S/16) ≤ b.S/8 := by linarith
  have hvar := vapor (Shot.warm_pos b.positive) (b.field z) (b.a.shortGreen b.s u)
    (Decay.radial x r κ)
  have hc : ‖Decay.weight (-Decay.radial x r κ) (b.a.shortGreen b.s u)‖ ≤ 2*b.S * L := by
    rw [Decay.radial,neg_neg]
    exact (short_growth hG hb hr hs x u).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hz : ‖warmed (Shot.warm_pos b.positive) (b.field z) (b.a.shortGreen b.s u)‖ ≤
      2*P*L := by
    refine (hvar.trans (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))).trans ?_
    have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm
      (by norm_num : (0:ℝ) ≤ 2)) hL
    unfold pressure at hi
    exact le_trans (le_of_eq (by ring)) hi
  refine (filtered_defect a b z (Shot.warm_pos b.positive) he h
    (hτ.trans (div_le_div_of_nonneg_right hl (by norm_num))) hτ hl x hef.symm heg.symm).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add hins hz)
    (show 0 ≤ 4*a.S/b.S by positivity)).trans_eq (by ring)

theorem weaker {ht : 0 < τ} (hr : 0 < r) (hu : r ≤ 1)
    {f : UV} {x : UnitTorus} (hf : LocalLeg ht f x r κ L) {δ : ℝ} (hd : δ ≤ κ) :
    LocalLeg ht f x r δ L := by
  obtain ⟨u,hu',rfl⟩ := hf
  refine ⟨u,le_trans ?_ hu',rfl⟩
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [weight_eval (screeningDistanceWeight x r δ) u,
    weight_eval (screeningDistanceWeight x r κ) u] with y hy hh
  rw [hy,hh]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have h₀ : 0 ≤ screeningDistanceWeight x r 1 y := by
    refine le_trans ?_ (screeningDistanceWeight_bounds x y hr hu zero_le_one).1
    positivity
  change δ/r*_ ≤ κ/r*_
  have h₁ {T : ℝ} (hT : 0 ≤ 1/r*T) : δ/r*T ≤ κ/r*T :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd hr.le)
      (nonneg_of_mul_nonneg_right hT (one_div_pos.mpr hr))
  exact h₁ h₀

end Critical.Shield.Method.Vary.Gauge.Board.Green
