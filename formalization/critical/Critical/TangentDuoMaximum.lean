import Critical.TangentDuoIncrement
import Critical.TangentDuoSimRows

noncomputable section
namespace Critical.Tangent.Match.Readings
open Filter Set
set_option maxHeartbeats 420000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Budget} {r : Readings E} {H : ℝ} {x : Velocity E}

theorem paired_bound {r₁ r₂ : Readings E} {x₁ x₂ : Velocity E} {j k : ℕ}
    {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (Q : ℝ → Prop)
    (hQ : ∀ a ≥ σ,
      (∀ i ≤ j, r₁.D i x₁ ≤ q*a) → (∀ i ≤ k, r₂.D i x₂ ≤ q*a) → Q a)
    (hs : ∀ a > σ, Q a →
      (∀ i ≤ j, r₁.D i x₁ ≤ q*a) → (∀ i ≤ k, r₂.D i x₂ ≤ q*a) →
      (∀ i ≤ j, r₁.D i x₁ ≤ q*a/2) ∧ (∀ i ≤ k, r₂.D i x₂ ≤ q*a/2)) :
    Q σ ∧ (∀ i ≤ j, r₁.D i x₁ ≤ q*σ) ∧ (∀ i ≤ k, r₂.D i x₂ ≤ q*σ) := by
  let L₁ := (r₁.series x₁).largest j
  let L₂ := (r₂.series x₂).largest k
  let L := max L₁ L₂
  let a := max σ (L/q)
  have ha : σ ≤ a := le_max_left _ _
  have hb : L ≤ q*a := (div_le_iff₀' hq).mp (le_max_right _ _)
  have h₁ (i : ℕ) (hi : i ≤ j) : r₁.D i x₁ ≤ q*a :=
    ((r₁.series x₁).le_largest hi).trans ((le_max_left _ _).trans hb)
  have h₂ (i : ℕ) (hi : i ≤ k) : r₂.D i x₂ ≤ q*a :=
    ((r₂.series x₂).le_largest hi).trans ((le_max_right _ _).trans hb)
  have he := hQ a ha h₁ h₂
  suffices a = σ by rw [← this]; exact ⟨he,h₁,h₂⟩
  by_contra hne
  have hgt := lt_of_le_of_ne ha (Ne.symm hne)
  obtain ⟨hc₁,hc₂⟩ := hs a hgt he h₁ h₂
  have hlt : L ≤ q*a/2 := max_le
    ((r₁.series x₁).largest_le hc₁)
    ((r₂.series x₂).largest_le hc₂)
  have hl : a = L/q := max_eq_right (le_of_not_gt fun h => hne (max_eq_left h.le))
  have : q*a = L := by rw [hl,mul_div_cancel₀ _ hq.ne']
  linarith only [mul_pos hq (hσ.trans hgt),hlt,this]

end Critical.Tangent.Match.Readings

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoMeanPeakFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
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



open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


def warmSignal (i : ℕ) (X : Column) :=
  Fourth.Thermal.limit (Fourth.Thermal.cut i (Real.exp (b.grid.atTime i)^2))
    (Real.exp (b.grid.atTime i)^2) (b.terminalSignal i X)

theorem warmSignal_zero (X : Column) : b.warmSignal 0 X = b.terminalRows.F 0 X := by
  rw [warmSignal,b.terminal_signal_fourth,Fourth.Thermal.cut,if_pos rfl,Fourth.Thermal.limit_zero]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem warmSignal_nonneg (i : ℕ) (X : Column) : 0 ≤ b.warmSignal i X :=
  Fourth.Thermal.limit_nonnegative _ (sq_nonneg _) _

theorem warmSignal_estimate (i : ℕ) (X : Column) :
    Fourth.Thermal.Estimate (Fourth.Thermal.cut i (Real.exp (b.grid.atTime i)^2))
      (b.terminalSignal i X) (Real.exp (b.grid.atTime i)^2 * b.warmSignal i X) := by
  rw [warmSignal,Fourth.Thermal.limit,mul_div_cancel₀ _ (sq_pos_of_pos (Real.exp_pos _)).ne']
  exact (Fourth.Thermal.Estimate.heat (b.terminal_signal_valid i X)
    (Fourth.Thermal.cut_bounds i (sq_nonneg _)).1).sharp

def warmCharge (i : ℕ) (X : Column) :=
  |b.terminalRows.m i X|+‖b.terminalRows.z i X‖+b.warmSignal i X

theorem warm_center_price (i : ℕ) (X : Column) (x : UnitTorus × UnitTorus) :
    ‖(s.flat_shot b.grid i).centerValue h (r₀) X x‖ ≤ Reading.charge * b.warmCharge i X := by
  let p := s.flat_shot b.grid i
  have he := (b.grid.interval i).2.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le)
  have hu : (h.contact p.bound p.arc).S ≤ 1 := under he
  have hr : (h.contact p.bound p.arc).S = Real.exp (b.grid.atTime i)^2 := by
    change Real.exp (- -b.grid.atTime i)^2 = _
    rw [neg_neg]
  have hb := Fourth.Thermal.cut_bounds i (sq_nonneg (Real.exp (b.grid.atTime i)))
  have hx := Reading.projected_thermal h.cube (h.contact p.bound p.arc).positive hu
    hb.1 (hb.2.trans hr.ge) (p.paired_released h b.room (r₀) X) x
  rw [warmCharge,b.terminal_signal_mass,b.terminal_signal_matrix,warmSignal]
  unfold Shot.centerValue terminalSignal
  simpa only [hr,p] using hx

theorem warm_charge_residue (i : ℕ) (X : Column) {D : ℝ} (hd : 0 ≤ D)
    (ht : ∀ x, eLpNorm (b.terminalCentered i X x) 128
      ((ν₀).restrict (h.safe ((level) i))) ≤ ENNReal.ofReal D) :
    b.terminalRows.D i X ≤ D + Reading.charge * b.warmCharge i X := by
  have hh : 0 ≤ b.warmCharge i X :=
    add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (b.warmSignal_nonneg i X)
  have hm := mul_nonneg Reading.charge_nn hh
  change b.observedDepth i X (s.flat_shot b.grid i) ≤ _
  refine (ENNReal.toReal_le_of_le_ofReal (add_nonneg hd hm)) ?_
  rw [Shot.blockNorm,ENNReal.ofReal_add hd hm]
  apply iSup_le
  intro x
  let μ := (ν₀).restrict (h.safe ((level) i))
  let f (z : ℕ → Ω) := (s.flat_shot b.grid i).centerValue h (r₀) X x
  have hf : eLpNorm f 128 μ ≤ ENNReal.ofReal (Reading.charge*b.warmCharge i X) := by
    refine (eLpNorm_mono_measure f Measure.restrict_le_self).trans ?_
    have hb : ∀ᵐ z ∂ν₀, ‖f z‖ ≤ Reading.charge * b.warmCharge i X :=
      .of_forall fun _ => b.warm_center_price i X x
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using
      (eLpNorm_le_of_ae_bound (p:=128) hb)
  change eLpNorm (b.terminalEntry i X x) 128 μ ≤ _
  rw [show b.terminalEntry i X x = b.terminalCentered i X x + f from (sub_add_cancel _ _).symm]
  exact (eLpNorm_add_le (b.terminal_centered_meas i X x) (show AEStronglyMeasurable f μ
    from aestronglyMeasurable_const) (by norm_num : (1:ℝ≥0∞) ≤ 128)).trans (add_le_add (ht x) hf)


end FlatBoard

end Gauge
end Critical.Shield.Method.Vary

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPeakFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData


namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}


open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0


variable {C₀ K₀ : ℝ}


open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal

/-- Only the centered terms are charged in degree 128. For the deterministic
part we need the increments with the zero and quadratic terms removed. -/
structure CenterSteps (d : Board g (-M,x,0) N θ M₀)
    (p : FlatBoard d.room.self_of_nhds θ D₀) (e : State) (C σ : ℝ) : Prop where
  old : let X := readingVelocity (r₀) x.2.1 e
        ∀ i, ∀ h : i+1 ≤ (endIndex), ∀ z, eLpNorm (d.residue h X z) 128 (d.pointLaw (i+1)) ≤
          ENNReal.ofReal (N^(1/50:ℝ)*σ/4)
  recent : let Y := readingVelocity (s₀) x.2.1 e
           ∀ i < p.grid.part.count, ∀ z, eLpNorm (p.terminalCentered (i+1) Y z) 128
             ((law₀).restrict (d.room.self_of_nhds.safe (g.grid.firstFace (p.grid.atTime (i+1))))) ≤
             ENNReal.ofReal (N^(1/50:ℝ)*σ/4)
  thermal : let X := readingVelocity (r₀) x.2.1 e
            ∀ i < (endIndex), Fourth.Thermal.Estimate ((rtime) (i+1)^2) (d.difference X i)
              ((rtime) (i+1)^2 * (N^(1/50:ℝ)*σ/(100*C)))
  last : let Y := readingVelocity (s₀) x.2.1 e
         ∀ i < p.grid.part.count, Fourth.Thermal.Estimate (Real.exp (p.grid.atTime (i+1))^2) (p.terminalIncrement i Y)
           (Real.exp (p.grid.atTime (i+1))^2 * (N^(1/50:ℝ)*σ/(100*C)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem recover_price {p : Tangent.Budget} (hc : 1 ≤ p.C) (h₀ : Reading.charge ≤ p.C)
    {T U V : ℝ} (hT : 0 ≤ T) (h : U ≤ T/4 + Reading.charge*V)
    (hv : V ≤ 6*p.slack T) : U ≤ T/2 := by
  have hh := zero_lt_one.trans_le hc
  have hd : 0 ≤ p.slack T := div_nonneg hT (by linarith only [hh])
  have he := (mul_le_mul_of_nonneg_left hv Reading.charge_nn).trans
    (mul_le_mul_of_nonneg_right h₀ (by positivity))
  rw [show p.C*(6*p.slack T) = 6*T/100 by unfold Budget.slack; field_simp; ring] at he
  linarith only [h,he,hT]

variable {d : Board g (-M,x,0) N θ M₀} {p : FlatBoard d.room.self_of_nhds θ D₀}

theorem CenterSteps.contract (h : d.CenterSteps p e C σ) (v : d.ActualRows p e σ C₀ K₀ H)
    (t : PairThresholds C C₀ K₀ H J R β N M θ)
    (hc : 1 ≤ C) (h₀ : Reading.charge ≤ C)
    (hg : 0 < x.2.1) (hq : x.2.1^2 * N ≤ 64) (hu : x.2.1^2 * M ≤ 64)
    (hm : 100*C*(4*(1+C₀)) ≤ N^(1/50:ℝ)) (hσ : 0 < σ) :
    let X := readingVelocity (r₀) x.2.1 e
    let Y := readingVelocity (s₀) x.2.1 e
    let S := N^(1/50:ℝ)*σ
    d.physicalReadings.D 0 X ≤ S/2 →
    d.physicalReadings.F 0 X ≤ 2*(S/(100*C)) →
    p.terminalRows.D 0 Y ≤ S/2 →
    p.terminalRows.F 0 Y ≤ 2*(S/(100*C)) →
    (∀ i ≤ (endIndex), d.physicalReadings.D i X ≤ S/2) ∧
    (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ S/2) := by
  intro X Y S hD hF hD' hF'
  let p₁ := (t.first.geometry d.fit hg hq).budget t.first.ready
  let p₂ := (p.grid.geometry t.last hg hu).budget t.last.ready
  have hn := zero_le_one.trans d.fit.positive.le
  have hS : 0 ≤ S := by unfold S; positivity
  have hfx : ∀ i ≤ (endIndex), d.physicalReadings.F i X ≤ 2*p₁.slack S := by
    intro i hi
    induction i with
    | zero => exact hF
    | succ i ih =>
      have hi' : i < (endIndex) := hi
      have hb : d.physicalReadings.F (i+1) X ≤ p₁.d i*d.physicalReadings.F i X + p₁.slack S := by
        have hv := d.valid_mean X i hi'.le
        unfold validMean at hv
        have ht := hv.transport (sq_pos_of_pos (d.fit.pos hi'.le)) (sq_pos_of_pos (d.fit.pos hi))
          (d.thermal_step t.first hi') (h.thermal i hi')
        rw [← div_pow,← inv_div,inv_pow] at ht
        rw [d.reading_fourth,d.reading_fourth,Fourth.Thermal.cut_succ]
        exact ht
      have hscale := (p₁.flat_scale hc hi').1
      linarith only [hb,ih hi'.le,mul_le_mul_of_nonneg_right hscale
        (d.reading_nonnegative X i hi'.le).2.2]
  have hfy : ∀ i ≤ p.grid.part.count, p.warmSignal i Y ≤ 2*p₂.slack S := by
    intro i hi
    induction i with
    | zero => rw [p.warmSignal_zero]; exact hF'
    | succ i ih =>
      have hi' : i < p.grid.part.count := hi
      have hb : p.warmSignal (i+1) Y ≤ p₂.d i*p.warmSignal i Y + p₂.slack S := by
        have ht := (p.warmSignal_estimate i Y).transport (g:=p.terminalSignal (i+1) Y)
          (sq_pos_of_pos (Real.exp_pos (p.grid.atTime i)))
          (sq_pos_of_pos (Real.exp_pos (p.grid.atTime (i+1))))
          ((Fourth.Thermal.cut_bounds i (sq_nonneg _)).2.trans
            (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
              (p.grid.ordered (Nat.le_succ i))) 2)) (h.last i hi')
        rw [← div_pow,← inv_div,inv_pow] at ht
        rw [FlatBoard.warmSignal,FlatBoard.warmSignal,Fourth.Thermal.cut_succ]
        exact ht
      have hscale := (p₂.flat_scale hc hi').1
      linarith only [hb,ih hi'.le,mul_le_mul_of_nonneg_right hscale (p.warmSignal_nonneg i Y)]
  constructor
  · rintro (_|i) hi
    · exact hD
    have hu₁ := d.charge_residue hi X (show 0 ≤ S/4 by positivity) (h.old i hi)
    have h₁ := (v.mass₁ _ hi).trans (axis_slack p₁ hc hn hm hσ.le)
    have h₂ := (v.matrix₁ _ hi).trans
      (show 2*σ ≤ 2*p₁.slack S by
        have hs₀ : 0 < 100*C := by linarith only [hc]
        unfold Budget.slack
        change 2*σ ≤ 2*(S/(100*C))
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hs₀).mpr (by
          unfold S; linarith only [mul_le_mul_of_nonneg_right t.cap hσ.le])) zero_le_two)
    apply recover_price (p:=p₁) hc h₀ hS hu₁
    change |d.physicalReadings.m (i+1) X|+‖d.physicalReadings.z (i+1) X‖+
      d.physicalReadings.F (i+1) X ≤ _
    exact (add_le_add (add_le_add h₁ h₂) (hfx _ hi)).trans_eq (by ring)
  rintro (_|i) hi
  · exact hD'
  have hu' := p.warm_charge_residue (i+1) Y (show 0 ≤ S/4 by positivity) (h.recent i hi)
  have h₁ := (v.mass₂ _ hi).trans (axis_slack p₂ hc hn hm hσ.le)
  have h₂ := (v.matrix₂ _ hi).trans (axis_slack p₂ hc hn t.drift hσ.le)
  apply recover_price (p:=p₂) hc h₀ hS hu'
  unfold FlatBoard.warmCharge
  exact (add_le_add (add_le_add h₁ h₂) (hfy _ hi)).trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
