import Critical.TangentSlotEntry
import Critical.TangentSlotReach
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotWindowTagInstance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source

local notation "τ₀" => s.grid.logPoint (j+1)


open Shot

theorem frozen_field (hj : j < s.grid.k) (hd : Board.DecisionJets W φ m B) (z : ℕ → Ω) :
    (h.frozenFace hj).b.V z = s.potentialAt j w z := by
  change (h.frozenStage j).V (restore W z) = _
  rw [h.potential,(hd h hj).1 j (Nat.lt_succ_self j)]

/-- Control both tagged ends of the differentiated resolvent by actual
heat sources.  The unbounded kinetic derivative is costed in the graph norm. -/
theorem frozen_slot (q : Plan β) (Ω : Type) [MeasurableSpace Ω] :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k), Board.DecisionJets W φ m B →
      Board.ReadySwitch s → 9*(256*(A^3*Real.sqrt (s.grid.t (j+1)))) ≤ 1 →
      SlotSize (h.frozenFace hj) (A^3*Real.sqrt (s.grid.t (j+1))) (Real.exp A^21)
        (Real.exp (-(γ*A^3))) := by
  obtain ⟨κ,C,hκ,hC,h₀⟩ := slot_weight (ℕ → Ω) q.beta
  refine ⟨κ/672,by positivity,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Reading.pulseCost),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.pulseCost/β)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Rings.ringGain),
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually
      (eventually_ge_atTop (7/(κ/672)))]
    with A ha hb hc hd hg hγ P W φ B m s w h j hj he hr hlim
  let a := h.frozenFace hj
  let b := Real.sqrt (s.grid.t (j+1))
  let r := A^3*b
  have hA : 1 ≤ A := by linarith only [hr.1]
  have hxp : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr s.pos.le
  have hxp' : 12 ≤ Real.exp A^7 :=
    (show 12 ≤ Real.exp A by linarith only [hr.1,Real.add_one_le_exp A]).trans
      (le_self_pow₀ hxp (by decide))
  have hpos : 0 < b := Real.sqrt_pos.mpr (s.grid.pos _)
  have heq : b^2 = s.grid.t (j+1) := Real.sq_sqrt (s.grid.pos _).le
  have hb' : a.S = b^2 := (h.frozen_time hj).trans heq.symm
  have hl : a.S ≤ 1 := (h.frozen_time hj).trans_le (s.grid.unit _ hj)
  have hh : b ≤ r := le_mul_of_one_le_left hpos.le (one_le_pow₀ hA)
  have hr' : 0 < r := hpos.trans_le hh
  have hshort : 9*(256*r) ≤ 1 := hlim
  have hsmall : Spatial.Small b := ⟨hpos,by linarith only [hh,hshort],by
    linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four hpos.le,hh,hshort]⟩
  have hs : a.S⁻¹ ≤ Real.exp A^6 := by
    change (time (-(s.grid.logPoint (j+1))))⁻¹ ≤ _
    rw [time,neg_neg]
    exact (hr.2.2 h hj.le (s.grid.arc_right j)).start
  have ht := hs.trans (pow_le_pow_right₀ hxp (by decide : 6 ≤ 7))
  have hV (z : ℕ → Ω) : ‖a.b.V z‖ ≤ Real.exp A^7 := by
    rw [show a.b.V z = s.potentialAt j w z from h.frozen_field hj he z,h.potential]
    exact (hr.2.2 h hj.le (s.grid.arc_right j)).bare z
  have hp := pow_le_pow_right₀ hxp (by decide : 7 ≤ 21)
  refine ⟨hl,ht.trans hp,hr',hshort,one_le_pow₀ hxp,(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)),?_,
    hg.trans (le_self_pow₀ hxp (by decide)),fun z => (hV z).trans hp,?_,?_⟩
  · have hin : a.S ≤ r^2 := hb'.trans_le (pow_le_pow_left₀ hpos.le hh 2)
    rw [← one_div]
    exact (one_div_le_one_div_of_le a.positive hin).trans (by rw [one_div]; exact ht.trans hp)
  · intro z
    exact (a.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right hl q.beta.le).trans
      (hd.trans (le_self_pow₀ hxp (by decide))))
  intro z x
  have hF : ‖Reading.pulse a x‖ ≤ Real.exp A^7 := by
    refine (Reading.pulse_budget a hl x).trans ?_
    rw [div_eq_mul_inv]
    exact (mul_le_mul hb hs (inv_nonneg.mpr a.positive.le) (Real.exp_pos _).le).trans_eq (by ring)
  have hG := (Reading.response_budget a z hl x).trans (hc.trans (le_self_pow₀ hxp
    (by decide : (7:ℕ) ≠ 0)))
  have hR : Decay.Prepared (a.b.V z) b heatCost :=
    h.frozen_decay hj z hpos ((s.grid.step _ hj).1.trans_eq heq.symm)
  have hw := (h₀ hsmall h.cube a z rfl hb' hR x).trans (ha.trans (le_self_pow₀ hxp
    (by decide : (7:ℕ) ≠ 0)))
  rw [show Real.exp A^21 = (Real.exp A^7)^3 by ring,show A^3*Real.sqrt (s.grid.t (j+1)) =
    14*(r/14) by unfold r b; ring]
  refine slot_side a hsmall hκ (show 0 < r/14 by positivity) (by linarith only [hshort])
    hxp' (hV z) ht hF hG hw ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hl' : 7 ≤ A^2*(κ/672) := (div_le_iff₀ (by positivity)).mp hγ
  rw [show κ/b*(r/14/24) = κ*A^3/336 by unfold r; field_simp; ring]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hl' s.pos.le]

end Room
end Gauge
end Critical.Shield.Method.Vary
