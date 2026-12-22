import Critical.TangentFlowPulsePlate
import Critical.TangentFlowPulseOrdinary

/-! The integer endpoint of a plate may have length just above twice N.
The available heat price remains uniform on the whole closed plate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseRoundedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}




open Cubic.Warm

theorem unmarked_strength (hp : w ∈ Plate β J A) (hn : 1 ≤ A) :
    0 < w.2.1.2.1 ∧ 1 ≤ w.2.1.2.1*Real.sqrt A ∧ 1 ≤ w.2.1.2.1*A ∧ -w.1 ≤ 2*A := by
  let g := w.2.1.2.1
  have he : Real.pi ≤ g*Real.sqrt (-w.1) := hp.2.2.strength.1
  have hg : 0 < g := pos_of_mul_pos_left (Real.pi_pos.trans_le he) (Real.sqrt_nonneg _)
  have ha := zero_lt_one.trans_le hn
  have hM : -w.1 ≤ A+1 := hp.2.1.trans (add_le_add (Nat.floor_le ha.le) le_rfl)
  have hl : Real.sqrt (-w.1) ≤ 2*Real.sqrt A := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt ha.le]
    linarith only [hn,hM]
  have h₀ : 1 ≤ g*Real.sqrt A := by
    linarith only [he,mul_le_mul_of_nonneg_left hl hg.le,Real.two_le_pi]
  exact ⟨hg,h₀,h₀.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨ha.le,
    le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0)⟩) hg.le),
    by linarith only [hM,hn]⟩


private theorem rounded_price {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {A M g : ℝ}, N ≤ A → A ≤ 2*N → A ≤ M → M ≤ 2*A →
      0 < g → 1 ≤ g*Real.sqrt A → C*Arc.Scale.price M 4 ≤ Cubic.Warm.reach N*g/2 := by
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (heat_price (by positivity : 0 ≤ 4*C))
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (1:ℝ)] with N hN hn
  intro A M g hl hu hM hM' hg hm
  have hp := zero_lt_one.trans_le hn
  have hv := (hp.trans_le hl).trans_le hM
  have hz : 1 ≤ g*Real.sqrt M :=
    hm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) hg.le)
  have he := h₀ M (hN.trans (hl.trans hM)) le_rfl (by linarith only [hv]) hg hz
  have ht : Cubic.Warm.reach M ≤ 4*Cubic.Warm.reach N := by
    unfold Cubic.Warm.reach
    refine (Real.rpow_le_rpow hv.le (show M ≤ 4*N by linarith only [hM',hu])
      (by norm_num : (0:ℝ) ≤ 1/40000000)).trans ?_
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right ht hg.le]

private theorem rounded_slot {g : ℝ} {M y : ℝ} (hC : 0 ≤ C) (hm : 1 ≤ M)
    (hu : C*Arc.Scale.price M 4 ≤ Cubic.Warm.reach N*g/2) (p : Ends) :
    Arc.weight (Real.exp y) p.1 p.2*(C*Arc.Scale.price M 4/(Real.exp y)^6) ≤
      Cubic.Warm.reach N*g/(radiusTime y)^3/2 := by
  have hw : Arc.weight (Real.exp y) p.1 p.2 ≤ 1 := by
    unfold Arc.weight physicalNonlinearWeight
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hp := Arc.Scale.pos hm 4
  exact ((mul_le_of_le_one_left (by positivity) hw).trans
    (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (Real.exp y)^6))).trans_eq
      (by unfold radiusTime; ring)


def Unmarked (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R D c N : ℝ) : Prop :=
  ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}, N ≤ A → A ≤ 2*N →
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) → w ∈ Plate β J A →
    Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    -A ≤ y → y ≤ -A/100 → ∀ {θ f d : ℝ}, 0 ≤ θ → f ≤ c → D ≤ d →
    ∀ (U : (ℕ → Ω) → Op) (a : ℝ) (v : Input) (p : Ends),
      let g := w.2.1.2.1
      let X := (hw.self_of_nhds.adjustedForm U a hj.le hy v (Cubic.Warm.sample p)).value
      Cubic.Warm.Window W X p N θ f d (radiusTime y) (Cubic.Warm.reach N*g/(radiusTime y)^3) ∧
        SlotLocal W X p N θ f d (radiusTime y)
          ((insertionRate N*g^2*g/(radiusTime y)^3)/2)

theorem unmarked_heat (hm : m.Profiles) (hC : 0 < C)
    (h₁ : ∀ᶠ N in atTop, PlateEntries W φ m B J R C N) :
    ∃ D c : ℝ, 1 ≤ D ∧ 0 < c ∧ ∀ᶠ N in atTop, Unmarked W φ m B J R D c N := by
  obtain ⟨D,E,c,hD,hE,hc,h₂⟩ := ambient W φ m hm B
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp h₂
  refine ⟨max D 7,c,hD.trans (le_max_left _ _),hc,?_⟩
  filter_upwards [h₁,eventually_ge_atTop A₀,rounded_price hC.le,zone_price E]
    with N hp hn hN he
  intro A s w hl hu hw hv hth j hj y hy hyl hyu θ f d hθ hcf hd U a v p g X
  let h := hw.self_of_nhds
  obtain ⟨hg,hM,_,hm⟩ := unmarked_strength hv (he.1.trans hl)
  have hs' := Alarm.Mass.pos y
  have ht : h.data.i.ε^2 ≤ radiusTime y := by
    change (record h.pos w.2.1).i.ε^2 ≤ _
    rw [record_scale]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr ((neg_le_neg hv.1).trans hyl)) _
  have hscale := he.2.2 hu hg hM hs' ((le_max_right _ _).trans hd)
  have hd' := (le_max_left _ _).trans hd
  have hr := zero_lt_one.trans_le he.2.1
  have hn' := zero_lt_one.trans_le he.1
  refine ⟨SlotLocal.window (h₀ A (hn.trans hl) h hj hy ht he.1 hθ hcf hd' (by positivity)
    hscale.1 U a v p) ?_,h₀ A (hn.trans hl) h hj hy ht he.1 hθ hcf hd'
      (by unfold insertionRate; positivity) hscale.2 U a v p⟩
  have hb := hp hl hw hv hth hj hy hyl hyu 4 (by decide) p
  have hh := hb.mono (rounded_slot hC.le ((he.1.trans hl).trans hv.1)
    (hN hl hu hv.1 hm hg hM) p)
  have hEq : X = fun u => physicalHeatSmoothedKernel
      (show 0 < radiusTime y/32 by positivity) ((h.contact hj.le hy).field u) p :=
    funext (h.pulse_read hj.le hy U a v p)
  rw [hEq]
  exact hh

end Room
end Gauge
end Critical.Shield.Method.Vary
