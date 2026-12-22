import Critical.OriginJetPrice
import Critical.TangentFourthNoise

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary.Gauge.Shot (Scale jetCost)
variable {v L T J D s t g c : ℝ} {φ ψ : UnitTorusMollifier} {i : Cutoff}

theorem short_scale (hs : 0 < w) (hc : Scale t (-45) (w^2*C))
    (hd : Scale t 4 (w^2*D)) (ha : Scale t (-45) A) (hb : Scale t (-45) B)
    (ht : Scale t (-91) T) (hj : Scale t (-90) (w^2*J)) (hl : Scale t 4 L)
    (hr : Scale t (-200) (R/w^2)) (hh : Scale t (-200) s) (hu : 256 ≤ t) :
    Scale t (-127) (w^2 * shortFee w C D A B T J L R s) := by
  have h₁ := (hc.mul ht).times 32 (by norm_num) (by linarith only [hu])
  have h₂ := (hd.mul ht.sq).times 256 (by norm_num) hu
  have h₃ := (hj.mul ha).times 32 (by norm_num) (by linarith only [hu])
  have h₄ := (hj.mul hb).times 16 (by norm_num) (by linarith only [hu])
  have h₅ := (hl.sq.mul hr).times 16 (by norm_num) (by linarith only [hu])
  have h₆ := (hj.mul (hh.root (by decide : (-200:ℤ) ≤ -100 + -100))).times 32
    (by norm_num) (by linarith only [hu])
  have hm := (((h₂.add h₃ (l := -133) (by decide) (by decide)).add h₄
    (l := -132) (by decide) (by decide)).add h₅ (l := -131) (by decide) (by decide))
  have hz := (h₁.add hm (l := -130) (by decide) (by decide)).add h₆
    (l := -127) (by decide) (by decide)
  convert hz using 1
  unfold shortFee squareFee
  field_simp
  ring

theorem short_bound (hs : 0 < w) (hu : 256 ≤ t)
    (hA : Scale t 1 A) (hF : Scale t 1 (B+A)) (hB : 0 ≤ B)
    (hd : Scale t 1 D) (hw : Scale t 3 (w^2/i.ε^2)) (hg : Scale t (-49) g)
    (hψ : Real.sqrt (noiseCost ψ) ≤ t) (hψ' : Real.sqrt (energyPrice ψ) ≤ t)
    (hl : Scale t 4 L) (hr : Scale t (-200) (R/w^2)) (hh : Scale t (-200) s) :
    let T := amplitudeSq i (w^2) g
    Scale t (-127) (w^2 * shortFee w (jetCost ψ i g) (D/i.ε^2)
      ((B+A)*Real.sqrt T) (A*Real.sqrt T) (B*T)
      (Real.sqrt (noiseCost ψ)*Real.sqrt T/w^2*(A*Real.sqrt T)) L R s) := by
  intro T
  have ht := hw.amplitude hg
  have hv := ht.root (by decide : (-92:ℤ) ≤ -46 + -46)
  refine short_scale hs (hw.first hg hψ') ?_ (hF.mul hv) (hA.mul hv)
    ((hF.shrink hB (le_add_of_nonneg_right hA.nn)).mul ht) ?_ hl hr hh hu
  · convert hd.mul hw using 1
    ring
  · convert (hv.times _ (Real.sqrt_nonneg _) hψ).mul (hA.mul hv) using 1
    unfold T
    field_simp


end Critical.Trajectory.FirstContact.Outer.Block

