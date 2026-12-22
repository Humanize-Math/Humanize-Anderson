import PaperAlignment.ShapeQuadratic
import Critical.OriginJetTail
import Critical.OriginJetWaveCost
import Critical.OriginJetPlate
import FixedMass.InitialTruncation
import Critical.MeterScaleField

/-! Integrated cutoff tails of the differentiated microscopic field.
The estimate is uniform over all allowed physical strengths. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
open Outer Set Filter
open scoped ENNReal
local notation "μ" => (P : Measure Z)

private theorem paid_tail {f : Z → ℝ} (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    {A : ℝ} (ha : 0 < A)
    (hb : ∀ x : ℝ, 0 < x → (μ) {ω | x < f ω} ≤ ENNReal.ofReal (A*Real.exp (-x))) :
    Paid P f A := by
  refine ⟨f,?_,?_,.of_forall fun z => (abs_of_nonneg (hn z)).le⟩
  all_goals
    have hi : IntegrableOn (fun x : ℝ => A*Real.exp (-x)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul A
    have hh : (∫⁻ ω, ENNReal.ofReal (f ω) ∂(μ)) ≤
        ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal (A*Real.exp (-x)) := by
      rw [lintegral_eq_lintegral_meas_lt (μ) (.of_forall hn) hf.aemeasurable]
      exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => hb x hx))
  · exact ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr
      (hh.trans_lt hi.lintegral_lt_top)⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hn) hf.aestronglyMeasurable]
    refine (ENNReal.toReal_mono hi.lintegral_lt_top.ne hh).trans_eq ?_
    rw [← integral_eq_lintegral_of_nonneg_ae (f := fun x : ℝ => A*Real.exp (-x))
      (.of_forall fun x => mul_nonneg ha.le (Real.exp_pos _).le) hi.aestronglyMeasurable,
      integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

variable (φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Z))

private theorem tail_probability {L x : ℝ} (hL : 1 ≤ L) (hx : 1 ≤ x)
    (he : 16416 ≤ Real.exp L) :
    (2*Real.exp L)^4*(1026*Real.exp (-((32*Real.sqrt L*x)^2))) ≤
      Real.exp (-(1018*L))*Real.exp (-x) := by
  rw [mul_pow,← Real.exp_nat_mul,mul_pow,mul_pow (32:ℝ),
    Real.sq_sqrt (zero_le_one.trans hL)]
  have he' : (2:ℝ)^4*Real.exp ((4:ℕ)*L)*(1026*Real.exp (-(32^2*L*x^2))) =
      16416*(Real.exp (4*L)*Real.exp (-(32^2*L*x^2))) := by norm_num;ring
  rw [he']
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hlx := mul_le_mul_of_nonneg_right hL (zero_le_one.trans hx)
  have hlx' := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=2) hx)
    (zero_le_one.trans hL)
  have hxx := mul_le_mul_of_nonneg_left (show x ≤ x^2 by nlinarith only [hx])
    (zero_le_one.trans hL)
  linarith only [hlx,hlx',hxx]

theorem segment_tail_integrated :
    ∃ D : ℝ, 0 < D ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ {i : Cutoff}, 1 ≤ i.length → 16416 ≤ Real.exp i.length →
    i.ε * (2*(max φ.radius ψ.radius+3)) < 1 → ∀ {g : ℝ}, 0 < g → g*Real.sqrt i.length ≤ 8 →
    Paid P (tailField (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) W i g D) ((D/i.ε^2)*Real.exp (-(1018*i.length))) := by
  obtain ⟨K,hK,hlip⟩ := Shield.Alarm.OffBall.Source.Boot.segment_lip φ ψ
  let b := (Critical.TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)
  let C := physicalNoiseScale b.radius b.bound K
  have hb := (abs_nonneg (b.φ 0)).trans (b.bounded 0)
  have hC : 0 < C := physicalNoiseScale_pos b.radius_nonneg hb hK
  let D := 66*C*32*8
  have hD : 0 < D := by unfold D;positivity
  refine ⟨D,hD,?_⟩
  intro tₛ htₛ i hL he hi g hg hg'
  let φ := (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ)
  let d := D/i.ε^2
  have hi' := i.positive
  have hd : 0 < d := by unfold d;positivity
  let Y := tailField φ W i g D
  have hm : Measurable Y := by
    have ha := (φ.measurable_sample W i.ε).norm.const_mul g
    exact Measurable.ite (measurableSet_le ha measurable_const) measurable_const ha
  have hn (z) : 0 ≤ Y z := by
    unfold Y tailField
    split <;> positivity
  have htail (x : ℝ) (hx : 0 < x) :
      (μ) {z | x < Y z / d} ≤ ENNReal.ofReal (Real.exp (-(1018*i.length))*Real.exp (-x)) := by
    let u := max 1 x
    have hu : 1 ≤ u := le_max_left _ _
    have hl := Real.one_le_sqrt.mpr hL
    let ξ (x : UnitTorus) (z : Z) := (φ.sample W i.ε z x).re
    have hh := microscopicNoise_sup_tail hi' i.small.le φ.radius_nonneg hb hK hi W
      φ.smooth.continuous.measurable φ.support φ.bounded (hlip htₛ) ξ
      (fun z => Complex.continuous_re.comp (φ.sample W i.ε z).continuous)
      (fun x => by
        filter_upwards [φ.sample_ae W hi' x] with z hz
        simp [ξ,hz]) (32*Real.sqrt i.length*u) (by nlinarith only [hu,hl])
    have hn' : 0 ≤ u := zero_le_one.trans hu
    refine (measure_mono ?_).trans (hh.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro z hz
      have hy : x*d < Y z := (lt_div_iff₀ hd).mp hz
      have hy' : u*d < g*‖φ.sample W i.ε z‖ := by
        unfold Y tailField at hy
        split at hy
        · exact ((not_lt_of_ge (mul_nonneg hx.le hd.le)) hy).elim
        · rw [show u = max 1 x from rfl,max_mul_of_nonneg _ _ hd.le,one_mul]
          exact max_lt (lt_of_not_ge ‹_›) hy
      by_contra hneg
      have hbd : ‖φ.sample W i.ε z‖ ≤ 66*(C/i.ε^2)*(32*Real.sqrt i.length*u) := by
        apply (ContinuousMap.norm_le _ (by positivity)).mpr
        intro x
        have hz' : φ.sample W i.ε z x = ((φ.sample W i.ε z x).re:ℂ) :=
          Complex.ext rfl (φ.sample_real W i.ε z x)
        rw [hz',Complex.norm_real,Real.norm_eq_abs]
        exact le_of_not_gt fun h => hneg ⟨x,h⟩
      apply not_lt_of_ge _ hy'
      refine (mul_le_mul_of_nonneg_left hbd hg.le).trans ?_
      calc
        _ = g*Real.sqrt i.length*(66*C*32*u/i.ε^2) := by ring
        _ ≤ 8*(66*C*32*u/i.ε^2) := mul_le_mul_of_nonneg_right hg' (by positivity)
        _ = u*d := by unfold d D;ring
    · rw [show 2/i.ε = 2*Real.exp i.length by
        rw [show Real.exp i.length = 1/i.ε from Real.exp_log (one_div_pos.mpr hi')]
        ring]
      exact (tail_probability hL hu he).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))) (Real.exp_pos _).le)
  have h := (paid_tail (P := P) (hm.div_const d) (fun z => div_nonneg (hn z) hd.le)
    (Real.exp_pos _) htail).mul hd.le
  simpa only [mul_div_cancel₀ _ hd.ne'] using h

end Critical.Shield.Method.Vary.Gauge.Shot
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segFourthTailOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Shot Outer

open TwoLoop.Return.FinitePart
theorem segment_jet_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (η χ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {φ : UnitTorusMollifier} {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w), w ∈ Plate β J A → Fit N A θ →
    Paid (ν₁) (tailField (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) (Seed.copy W 0) h.data.i h.data.g D) (Real.exp (-4*A)) := by
  obtain ⟨D,hD,ht⟩ := segment_tail_integrated η χ (Seed.copy W 0)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop (16416:ℝ),eventually_ge_atTop D,
    eventually_ge_atTop (2*(max η.radius χ.radius+3))] with N hn hd hk
  intro tₛ htₛ φ A θ s w h hw p
  have hl := p.low.trans hw.1
  have he : N ≤ h.data.i.length := hl.trans (record_length h.pos w.2.1).ge
  have hu := he.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hi := Charge.point_clear (Critical.TwoLoop.Return.FinitePart.segment η χ tₛ htₛ) (hk.trans hl) h.data
  have hr := ht htₛ (p.positive.le.trans he) (hn.trans hu) hi h.data.g_positive
    (h.plate_strength hw p).2.2
  refine hr.raise ?_
  rw [← mul_one_div,Seed.inv_sq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd.trans hu)
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have ha : A ≤ h.data.i.length := hw.1.trans (record_length h.pos w.2.1).ge
  linarith only [ha,s.pos]

end Room
end Gauge
end Critical.Shield.Method.Vary
end
