import Critical.TangentSlotRanged

/-! The cutoff radius may be chosen at any physical separation,
uniformly above the quadratic threshold. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeWideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Control both tagged ends of the differentiated resolvent by actual
heat sources.  The unbounded kinetic derivative is costed in the graph norm. -/
theorem wide_aperture (q : Plan β) (Ω : Type) [MeasurableSpace Ω] :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
      Board.ReadySwitch s → ∀ u : ℝ, A^2 ≤ u → 9*(256*(u/32769*Real.exp y)) ≤ 1 →
      SlotSize (h.contact hj hy) (u/32769*Real.exp y) (Real.exp A^21)
        (Real.exp (-(γ*u))) := by
  obtain ⟨κ,C,hκ,hC,h₀⟩ := slot_weight (ℕ → Ω) q.beta
  refine ⟨κ/672/32769,by positivity,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Reading.pulseCost),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.pulseCost/β)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Rings.ringGain),
    eventually_ge_atTop (7/(κ/672/32769)),eventually_ge_atTop (32769:ℝ)]
    with A ha hb hc hd hg hγ ha₀ P W φ B m s w h j hj y hy hr u hu hlim
  let a := h.contact hj hy
  let b := Real.exp y
  let r := u/32769*b
  have ha₁ : 1 ≤ u/32769 := (one_le_div (by norm_num : (0:ℝ) < 32769)).mpr
    ((ha₀.trans (le_self_pow₀ (by linarith only [ha₀]) (by decide : (2:ℕ) ≠ 0))).trans hu)
  have hu0 : 0 ≤ u := (sq_nonneg _).trans hu
  have hxp : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr s.pos.le
  have hxp' : 12 ≤ Real.exp A^7 :=
    (show 12 ≤ Real.exp A by linarith only [hr.1,Real.add_one_le_exp A]).trans
      (le_self_pow₀ hxp (by decide))
  have hpos : 0 < b := Real.exp_pos _
  have hb' : a.S = b^2 := by change time (-y) = _;rw [time,neg_neg]
  have hl : a.S ≤ 1 := by
    refine hb'.trans_le (pow_le_one₀ hpos.le ?_)
    have hlim' : 9*(256*r) ≤ 1 := hlim
    have hh : b ≤ r := le_mul_of_one_le_left hpos.le ha₁
    linarith only [hlim',hh]
  have hh : b ≤ r := le_mul_of_one_le_left hpos.le ha₁
  have hr' : 0 < r := hpos.trans_le hh
  have hshort : 9*(256*r) ≤ 1 := hlim
  have hsmall : Spatial.Small b := ⟨hpos,by linarith only [hh,hshort],by
    linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four hpos.le,hh,hshort]⟩
  have hs : a.S⁻¹ ≤ Real.exp A^6 := by
    change (time (-y))⁻¹ ≤ _
    rw [time,neg_neg]
    exact (hr.2.2 h hj hy).start
  have ht := hs.trans (pow_le_pow_right₀ hxp (by decide : 6 ≤ 7))
  have hV (z : ℕ → Ω) : ‖a.b.V z‖ ≤ Real.exp A^7 := by
    exact (hr.2.2 h hj hy).bare z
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
    h.prior_prepared hj hy hpos hb' z
  have hw := (h₀ hsmall h.cube a z rfl hb' hR x).trans (ha.trans (le_self_pow₀ hxp
    (by decide : (7:ℕ) ≠ 0)))
  rw [show Real.exp A^21 = (Real.exp A^7)^3 by ring,show u/32769*Real.exp y =
    14*(r/14) by unfold r b; ring]
  refine slot_side a hsmall hκ (show 0 < r/14 by positivity) (by linarith only [hshort])
    hxp' (hV z) ht hF hG hw ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hl' : 7 ≤ A*(κ/672/32769) := (div_le_iff₀ (by positivity)).mp hγ
  rw [show κ/b*(r/14/24) = κ*u/32769/336 by unfold r; field_simp; ring]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hl' s.pos.le,mul_le_mul_of_nonneg_left hu hκ.le]

end Room
end Gauge
end Critical.Shield.Method.Vary
end
