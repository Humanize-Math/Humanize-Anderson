import Critical.TransitBoardJumpAt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpCapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance boardJumpCapSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance boardJumpCapBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)
variable {D ε : ℝ} {n o l₀ : ℕ} {g δ : ℝ}
variable {b} [IsFiniteMeasure μ]


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem end_smaller {Z : Set (ℕ → Ω)} (hZ : MeasurableSet Z)
    {f : (ℕ → Ω) → ℂ} {a : ℝ} (hc : Capped ((ν₀).restrict Z) 8 f a) :
    Capped ((ν₀).restrict Z) 4 f a := by
  obtain ⟨Y,hY,hy⟩ := hc
  refine ⟨Y, ?_, hy⟩
  have hb := ((hY.indicator hZ).limit (by decide : 4 ≤ 8)).mono_measure
    (Measure.restrict_le_self (s:=Z))
  refine hb.major hY.measured ?_
  filter_upwards [ae_restrict_mem hZ] with z hz
  rw [Set.indicator_of_mem hz]


theorem end_caps (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : Collar.normalized m) (hh : 100 ≤ m.H) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {H : ℝ},
      0 ≤ H → ‖x.2.1‖ ≤ 1 → ∀ {X : Column} {v : Input}, ‖v‖ ≤ Real.exp (7*A)*H →
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      |a| ≤ H → ∀ {k l : ℕ} (hl : l ≤ s.grid.k) {y : ℝ} (ht : y ∈ s.grid.arc l), y ≤ -β*A →
      (ν₀).real (h.safe s.grid.k)ᶜ ≤ Real.exp (-(crudePrice m + 2)*A) →
      let U := (b.terminalMotion k X).response l
      ∀ p : Ends, Capped ((ν₀).restrict (h.safe l)) 8 (h.terminalLive hl ht v U a p)
        (Real.exp (β*A/256)*H/(radiusTime y)^3) →
        Capped ν₀ 4 ((h.adjustedForm U a hl ht v) (Cubic.Warm.sample p)).tangent
          (H*Real.exp (β/100*A)/radiusTime y^3) := by
  obtain ⟨γ,_,hx⟩ := Room.open_port q
  have he := Board.terminal_jet W φ m B hp hh
  filter_upwards [Room.RawMotion.travel_all W φ m B,Room.coord_small (W:=W) (B:=B) φ m,
    Board.switch_ready W φ m B,hx,he,annularGain_large 64,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),
    (tendsto_id.const_mul_atTop q.beta).eventually (eventually_ge_atTop (2*Real.pi)),
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (256/β)] with A ht hc hr hport hjet hg hβ hπ hφ hA
  intro s x h θ D₀ b H hH h₁ X v hv a ha k l hl y hy hlate hsafe₀ U p hr₀
  have hsafe := (measureReal_mono (μ:=(ν₀)) (compl_subset_compl.mpr (Shot.later_safe h hl))).trans hsafe₀
  have hroom := b.room
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have hw : Alarm.Thermal.Slender y := by
    refine ⟨Real.exp_le_one_iff.mpr (hlate.trans (by linarith only [mul_pos q.beta s.pos])),?_⟩
    rw [← le_div_iff₀ (Real.exp_pos y),one_div,←Real.exp_neg]
    change 2*Real.pi ≤ β*A at hπ
    linarith only [Real.add_one_le_exp (-y),hlate,hπ]
  obtain ⟨t,hu,_⟩ := ht h heps (b.terminalMotion k X) hl hy
  have hm := h.form_calibrated U a hroom hl hy v (Cubic.Warm.sample p)
  have hy₀ := (hm.correct hu).1.finite.aestronglyMeasurable
  let L := Real.exp ((2*historyExponent m+60)*A)*H
  have hb : ‖v‖ ≤ L :=
    hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [historyExponent_nonneg m]) s.pos.le)) hH)
  have hM := hjet h hroom (by change A/2 ≤ -(-A);linarith only [s.pos]) h₁ v hv l hl
  have hU : Capped (ν₀) 128 (fun z => a • U z) L :=
    b.terminal_scaled k X hl (hc h heps _ _ hl) hg ha
  have hX := h.terminal_field hl hy (hr s) hβ (hport h hl hy (hr s) hw) p hb hM hU
  have hcost : 32*(historyExponent m+512) ≤ crudePrice m + 2 :=
    (crudePrice_history m).trans (le_add_of_nonneg_right (by norm_num))
  have hs := hsafe.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hcost) s.pos.le))
  let T := 32*(historyExponent m+512)*A/128
  have hb' : Bound (ν₀) 128 ((h.adjustedForm U a hl hy v) (Cubic.Warm.sample p)).tangent
      (24*Real.exp A^28*(3*Real.exp ((2*historyExponent m+60)*A)*H)) := by
    simpa only [L,mul_assoc (3:ℝ)] using hX.bound hy₀
  refine (continued_entry (T:=T) (h.safe_meas hl) ?_ hb'
    (end_smaller (h.safe_meas hl) hr₀ |>.major ?_) ?_).capped
  · simpa only [show -128*T = -(32*(historyExponent m+512))*A by unfold T;ring] using hs
  · filter_upwards [ae_restrict_mem (h.safe_meas hl)] with z hz
    exact (congrArg norm (h.terminal_live_eq hl hy v U a p z hz)).le
  have hh₀ : 1 ≤ A := by linarith only [s.large]
  have htc := twin_charge (historyExponent_nonneg m) hh₀ hH
  have hx : H ≤ Real.exp (β*A/256)*H/(radiusTime y)^3 :=
    (le_mul_of_one_le_left hH (Real.one_le_exp_iff.mpr (by have := q.beta;have := s.pos;positivity))).trans
      (le_div_self (by positivity) (pow_pos (Alarm.Mass.pos _) _)
        (pow_le_one₀ (Alarm.Mass.pos _).le (pow_le_one₀ (Real.exp_pos _).le hw.1)))
  have ht' : 2*Real.exp (β*A/256) ≤ Real.exp (β/100*A) := by
    have hu := (div_le_iff₀ q.beta).mp hA
    have h₀ : 2 ≤ Real.exp (β/100*A-β*A/256) := by
      linarith only [hu, Real.add_one_le_exp (β/100*A-β*A/256)]
    exact (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans_eq
      (by rw [←Real.exp_add,sub_add_cancel])
  refine le_trans (b := 2*(Real.exp (β*A/256)*H/(radiusTime y)^3)) ?_ ?_
  · unfold T
    linarith only [htc,hx,hH,mul_le_of_le_one_left hH
      (Real.exp_le_one_iff.mpr (by linarith only [hh₀] : -320*A ≤ 0))]
  rw [← mul_div_assoc,←mul_assoc,mul_comm H]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht' hH)
    (pow_nonneg (Alarm.Mass.pos _).le _)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
