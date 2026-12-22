import Critical.TangentDuoProgram
import Critical.TransitEndMoment

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoDepthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoDepthSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoDepthBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)


local notation "η₁" => (1/100000000 : ℝ)
open Tangent.Match

/-- Count the heat observations of the earlier rotation on the actual safe
prefix, with neither conditioning the rotation nor replacing the observation
time by a mesh endpoint. -/
def observedDepth (k : ℕ) (X : Column) (r : s.Shot y) :=
  (r.blockNorm h (r₀) X (b.terminalValue k X (b.terminalWalk X k) (head₁))).toReal

theorem observedDepth_finite (k : ℕ) (X : Column) (r : s.Shot y) :
    r.blockNorm h (r₀) X (b.terminalValue k X (b.terminalWalk X k) (head₁)) ≠ ⊤ := by
  let e := EndBlock.ofMotion r h b.room (r₀)
    (fun Y => b.terminalValue k Y (b.terminalWalk Y k) (head₁))
    (fun Y => b.terminalValue_mem k Y (b.terminalWalk Y k) r.bound)
  exact r.blockNorm_finite h (e.moment X)

theorem observedDepth_row (k : ℕ) (X : Column) (r : s.Shot y)
    (hv : forward (r₀) w.2.1.2.1 X = v) :
    r.blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) (head₁)) =ᵐ[((ν₀).restrict (h.safe (head₁)))]
      b.earlierMark k X v (Shot.factor A (r₀) w.2.1.2.1 X) r := by
  subst v
  let v := forward (r₀) w.2.1.2.1 X
  let U := b.terminalValue k X (b.terminalWalk X k) (head₁)
  filter_upwards [r.tangentMap_eq h b.room v,h.tangentJet_eq b.room r.bound v] with z hz ht
  change r.tangentMap h z v + r.noiseRow h U z = sandwich (h.contact r.bound r.arc) z v.2.1
    (h.tangentJet (head₁) z v - ((Shot.factor A (r₀) w.2.1.2.1 X:ℝ):ℂ) • (b.terminalMotion k X).response (head₁) z)
  have hc (a : ℝ) (T : UnitTorusOperator) : (a:ℂ) • T = a • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  rw [ht,hc]
  change _ = sandwich (h.contact r.bound r.arc) z v.2.1 (h.jet v s.surface (head₁) z - U z)
  rw [hz,Shot.noiseRow,Shot.terminal,Shot.sandwich,Shot.sandwich,sub_mul,← add_sub_assoc,
    mul_sub,smul_sub,Complex.ofReal_neg,neg_smul,neg_smul]
  abel

theorem observedDepth_iff (k : ℕ) (X : Column) (r : s.Shot y)
    (hv : forward (r₀) w.2.1.2.1 X = v) {Y : ℝ} (hY : 0 ≤ Y) :
    b.observedDepth k X r ≤ Y ↔ ∀ p : Ends, Capped ((ν₀).restrict (h.safe (head₁))) 128
      (fun z => Reading.report (h.contact r.bound r.arc).positive
        (b.earlierMark k X v (Shot.factor A (r₀) w.2.1.2.1 X) r z) p) Y := by
  let U := b.terminalValue k X (b.terminalWalk X k) (head₁)
  let L := fun p : Ends => fun z => Reading.report (h.contact r.bound r.arc).positive
    (b.earlierMark k X v (Shot.factor A (r₀) w.2.1.2.1 X) r z) p
  have he (p : Ends) : eLpNorm (r.blockEntry h (r₀) X U p) 128 ((ν₀).restrict (h.safe (head₁))) =
      eLpNorm (L p) 128 ((ν₀).restrict (h.safe (head₁))) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [b.observedDepth_row k X r hv] with z hz
    exact congrArg (fun T => Reading.report (h.contact r.bound r.arc).positive T p) hz
  have hm (p : Ends) : AEStronglyMeasurable (L p) ((ν₀).restrict (h.safe (head₁))) := by
    have hc : Continuous (fun T : UnitTorusOperator =>
        Reading.report (h.contact r.bound r.arc).positive T p) := by
      unfold Reading.report physicalHeatSmoothedKernel
      fun_prop
    exact hc.comp_aestronglyMeasurable (b.earlier_measured k X v (Shot.factor A (r₀) w.2.1.2.1 X) r)
  constructor
  · intro hn p
    have hu := ENNReal.ofReal_le_ofReal hn
    rw [observedDepth,ENNReal.ofReal_toReal (b.observedDepth_finite k X r)] at hu
    apply Bound.capped
    refine ⟨hY,hm p,?_⟩
    change eLpNorm (L p) ((128:ℕ):ℝ≥0∞) _ ≤ _
    rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num,← he p]
    exact (le_iSup (fun t => eLpNorm (r.blockEntry h (r₀) X U t) 128 ((ν₀).restrict (h.safe (head₁)))) p).trans hu
  · intro hn
    unfold observedDepth
    rw [← ENNReal.ofReal_le_ofReal_iff hY,ENNReal.ofReal_toReal (b.observedDepth_finite k X r)]
    refine iSup_le fun p => ?_
    have hl := ((hn p).bound (hm p)).upper
    rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num] at hl
    exact (he p).le.trans hl


theorem depth_power_small {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    ∀ᶠ N : ℝ in atTop, N^k ≤ Real.exp (ε*N^((η₁)/2)) := by
  have ht := ((isLittleO_log_rpow_atTop
    (by norm_num : (0:ℝ) < (η₁)/2)).tendsto_div_nhds_zero.const_mul k)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds hε),eventually_gt_atTop (0:ℝ)]
    with N he hN
  change k*(Real.log N/N^((η₁)/2)) ≤ ε at he
  rw [← mul_div_assoc] at he
  rw [Real.rpow_def_of_pos hN,Real.exp_le_exp,mul_comm (Real.log N)]
  exact (div_le_iff₀ (by positivity)).mp he

/-- At each time use a single prefix for every observation, including the
two limits when the physical time belongs to adjacent mesh intervals. -/
def Depths (X : Column) (N H d k₀ : ℝ) : Prop :=
  ∀ k < endIndex, ∀ t ∈ Set.Icc (b.grid.atTime k) (b.grid.atTime (k+1)),
    t ∈ Set.Ico (-A/100) (-β*A) →
    ∃ i ≤ k, (i = 0 ∨ (level) i ≤ s.grid.firstFace (t-d*Real.log A)) ∧
      (∀ y ∈ Set.Icc (t-d*Real.log A) t, ∀ r : s.Shot y, b.observedDepth i X r ≤ N^k₀*H) ∧
      ∀ r : s.Shot (t-1), b.observedDepth i X r ≤ Real.sqrt (Cubic.Warm.reach N)*H

variable {b} {d k₀ ε : ℝ}

theorem Depths.at_time (hn : b.Depths X N H d k₀) (hH : 0 ≤ H)
    (hv : forward (r₀) w.2.1.2.1 X = v) (hp : N^k₀ ≤ Real.exp (ε*N^((η₁)/2)))
    (hk : k < endIndex) (ht : t ∈ Set.Icc (b.grid.atTime k) (b.grid.atTime (k+1)))
    (ht' : t ∈ Set.Ico (-A/100) (-β*A)) :
    ∃ i ≤ k, (i = 0 ∨ (level) i ≤ s.grid.firstFace (t-d*Real.log A)) ∧
      b.PastReadings i X v (Shot.factor A (r₀) w.2.1.2.1 X) N H ε t d ∧
      b.PulseOne i X v (Shot.factor A (r₀) w.2.1.2.1 X) N H t := by
  obtain ⟨i,hi,hu,hm,hq⟩ := hn k hk t ht ht'
  refine ⟨i,hi,hu,fun y hy r => ?_,fun r => ?_⟩
  · exact (b.observedDepth_iff i X r hv (by positivity)).mp
      ((hm y hy r).trans (mul_le_mul_of_nonneg_right hp hH))
  · exact (b.observedDepth_iff i X r hv (by positivity)).mp (hq r)

theorem PastReadings.observed (hr : b.PastReadings k X v a N H ε t d) (hd : 32 ≤ d)
    (hA : 1 ≤ A) : b.ObservedAt k X v a N H ε t := by
  have hL := Real.log_nonneg hA
  exact hr _ ⟨sub_le_sub_left (mul_le_mul_of_nonneg_right hd hL) _,
    sub_le_self _ (by positivity)⟩

variable (b)

/-- Use the last macro reading before the time at which past readings
are requested. This choice depends only on the mesh and the time. -/
def cutIndex (t : ℝ) (k : ℕ) :=
  Nat.findGreatest (fun i => b.grid.atTime i ≤ t) k

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cutIndex_le (t : ℝ) (k : ℕ) : b.cutIndex t k ≤ k :=
  Nat.findGreatest_le _

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cutIndex_bounds (hk : k < endIndex)
    (ht : t ∈ Icc (firstTime A θ) (b.grid.atTime k)) :
    t - (θ*Real.log A+1) ≤ b.grid.atTime (b.cutIndex t k) ∧
    b.grid.atTime (b.cutIndex t k) ≤ t := by
  let i := b.cutIndex t k
  have hi : i ≤ k := b.cutIndex_le t k
  have hc : b.grid.atTime i ≤ t := by
    exact Nat.findGreatest_spec (P:=fun j => b.grid.atTime j ≤ t)
      (Nat.zero_le k) (b.grid.first.le.trans ht.1)
  have he : t ≤ b.grid.atTime (i+1) := by
    obtain (h|h) := lt_or_eq_of_le hi
    · apply le_of_not_gt
      intro hin
      have hl : i+1 ≤ i := Nat.le_findGreatest (P:=fun j => b.grid.atTime j ≤ t)
        (show i+1 ≤ k from h) hin.le
      omega
    · exact ht.2.trans (b.grid.ordered (h.ge.trans (Nat.le_succ i)))
  have hb : b.grid.atTime (i+1)-b.grid.atTime i ≤ θ*Real.log A+1 := by
    rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left (show i+1 ≤ endIndex from hi.trans_lt hk),
      min_eq_left (hi.trans hk.le)]
    exact (b.grid.part.widths i (hi.trans_lt hk)).2
  exact ⟨by change _ ≤ b.grid.atTime i; linarith only [hb,he],hc⟩


/-- Only readings made up to a logarithmic interval after an actual
rotation are needed. The tighter bound is confined to the far end of
that short interval. -/
def DepthWindow (X : Column) (N H d k₀ : ℝ) : Prop :=
  ∀ i < endIndex, -A/100-(d+1)*Real.log A ≤ b.grid.atTime i →
    ∀ {y : ℝ}, b.grid.atTime i ≤ y →
    y ≤ b.grid.atTime i + (d+1)*Real.log A → ∀ r : s.Shot y,
    b.observedDepth i X r ≤ N^k₀*H ∧
    (b.grid.atTime i+d*Real.log A-1 ≤ y →
      b.observedDepth i X r ≤ Real.sqrt (Cubic.Warm.reach N)*H)

variable {b}

theorem DepthWindow.depths (h₀ : b.DepthWindow X N H d k₀) (hθ : θ ≤ 1/2)
    (hd : 32 ≤ d) (hg : 2 ≤ Real.log A) (hl : (d+1)*Real.log A ≤ A/2) :
    b.Depths X N H d k₀ := by
  intro k hk t ht ht'
  let u := t-d*Real.log A
  have ha : Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos s.pos]
  have hu : u ∈ Icc (firstTime A θ) (b.grid.atTime k) := by
    obtain ⟨_,hu'⟩ := b.grid.part.widths k hk
    have hh : b.grid.atTime (k+1) - b.grid.atTime k ≤ θ*Real.log A+1 := by
      rw [FlatGrid.atTime, FlatGrid.atTime, min_eq_left (show k+1 ≤ endIndex from hk),
        min_eq_left hk.le]
      exact hu'
    constructor
    · exact b.grid.fit.first_interval.2.trans (by
        unfold u
        linarith only [ht'.1,hl,ha,hg])
    · unfold u
      linarith only [hh,ht.2,hg,
        mul_le_mul_of_nonneg_right (show θ ≤ d-1 by linarith only [hθ,hd])
          (show 0 ≤ Real.log A by linarith only [hg])]
  let i := b.cutIndex u k
  have hi : i ≤ k := b.cutIndex_le u k
  obtain ⟨h₁,h₂⟩ := b.cutIndex_bounds hk hu
  have h₃ : t ≤ b.grid.atTime i + (d+1)*Real.log A := by
    change u - _ ≤ b.grid.atTime i at h₁
    unfold u at h₁
    linarith only [hg,h₁,mul_le_mul_of_nonneg_right hθ
      (show 0 ≤ Real.log A by linarith only [hg])]
  have hm : b.grid.atTime i ≤ t-d*Real.log A := h₂
  have hc : -A/100-(d+1)*Real.log A ≤ b.grid.atTime i := by
    linarith only [ht'.1,h₃]
  refine ⟨i,hi,Or.inr ?_,fun y hy r => ?_,fun r => ?_⟩
  · have hshot := s.flat_shot b.grid i
    have hv : s.grid.logPoint 0 ≤ u :=
      (s.grid.logPoint_mono (Nat.zero_le _)).trans (hshot.arc.1.trans h₂)
    have hw : u ≤ s.grid.logPoint s.grid.k :=
      hu.2.trans ((b.grid.interval k).2.trans_eq (final_radius (s.sample 0)).symm)
    exact s.grid.first_le (h₂.trans (s.grid.first_spec hv hw).2.2)
  · exact (h₀ i (hi.trans_lt hk) hc (hm.trans hy.1) (hy.2.trans h₃) r).1
  · have hb : 1 ≤ d*Real.log A := by
      linarith only [hg,mul_le_mul_of_nonneg_right hd
        (show 0 ≤ Real.log A by linarith only [hg])]
    exact (h₀ i (hi.trans_lt hk) hc (show b.grid.atTime i ≤ t-1 by linarith only [hm,hb])
      ((sub_le_self t zero_le_one).trans h₃) r).2 (by linarith only [hm])


theorem ready_depths (d k₀ : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → 2 ≤ Real.log A ∧
    (d+1)*Real.log A ≤ A/2 ∧ N^k₀ ≤ Real.exp (ε*N^((η₁)/2)) := by
  have ht := ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.const_mul (d+1))
  rw [mul_zero] at ht
  obtain ⟨A₀,h₀⟩ := eventually_atTop.1 ((ht.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)))
  filter_upwards [eventually_ge_atTop A₀,eventually_gt_atTop (0:ℝ),depth_power_small hε k₀]
    with N hn hn' hm A hNA
  obtain ⟨he,hg⟩ := h₀ A (hn.trans hNA)
  refine ⟨hg,?_,hm⟩
  change (d+1)*(Real.log A/A^(1:ℝ)) ≤ 1/2 at he
  rw [Real.rpow_one,← mul_div_assoc,div_le_iff₀ (hn'.trans_le hNA)] at he
  linarith only [he]

end FlatBoard

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room

variable {b}

/-- The window is fixed before sampling. The last logarithmic unit is
used for the tighter observation estimate, while the longer part only
needs polynomial growth. -/
theorem DepthWindow.pulsed {H ε d k₀ : ℝ} {v : Input}
    (hprice : b.DepthWindow X N H d k₀)
    (hθ : θ ≤ 1/2) (hd : 32 ≤ d) (hg : 2 ≤ Real.log A) (hl : (d+1)*Real.log A ≤ A/2)
    (hH : 0 ≤ H) (hv : forward (r₀) x.2.1 X = v)
    (hp : N^k₀ ≤ Real.exp (ε*N^((η₁)/2)))
    (h₈ : let a := Shot.factor A (r₀) x.2.1 X
          ∀ {i : ℕ} {t : ℝ}, t ∈ Ico (-A/100) (-β*A) →
          (i = 0 ∨ (level) i ≤ s.grid.firstFace (t-d*Real.log A)) →
          b.PastReadings i X v a N H ε t d →
          ∀ {l : ℕ}, l ≤ s.grid.firstFace (-β*A) → ∀ (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends),
            dist p.1 p.2 ≤ 163850*focusRatio m*A*Real.exp t →
            Capped ((ν₀).restrict (h₀.safe l)) 8
              (h₀.terminalLive hl.le ht v ((b.terminalMotion i X).response l) a p)
              (Real.exp (β*A/128)*H/(radiusTime t)^3)) :
    b.Pulsed X v (Shot.factor A (r₀) x.2.1 X) N H ε := by
  intro k hk t ht ht'
  obtain ⟨i,hi,hu,hr,hq⟩ :=
    (hprice.depths hθ hd hg hl).at_time hH hv hp hk ht ht'
  refine ⟨i,hi,hr.observed hd b.grid.fit.positive.le,hq,?_⟩
  intro l hb hl' ht'' p hdist
  have he := b.terminal_levels (show k+1 ≤ b.grid.part.count from hk)
  change s.grid.firstFace (b.grid.atTime (k+1)) ≤
    s.grid.firstFace (b.grid.atTime b.grid.part.count) at he
  rw [b.grid.last] at he
  exact h₈ ht' hu hr (hb.2.trans he) hl' ht'' p hdist

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
