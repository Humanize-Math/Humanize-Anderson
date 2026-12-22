import PaperAlignment.ShapeMovedSlice
import PaperAlignment.ShapeMovedFull
import PaperAlignment.ShapeDriftReceive
import Critical.TransitArcGreenCharges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftPulseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeDriftPulseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeDriftPulseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
local notation "Dᵣ" => UnitTorusDomain
local notation "Z₀" => (ℕ → Ω)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
open Shot.Thermal Shot Cubic.Warm
open scoped ComplexConjugate
variable {t : ℝ} {e r : ℕ}

theorem driftPoint_delta (hj : j ≤ endIndex) (hk : k ≤ endIndex) (hi : i ≤ k)
    (X : TangentV) (p : PT) (z : ℕ → Ω) :
    let a := d.site hj
    let V := Move.changeResponse d X (hi.trans hk) hk (ind j)
    Reading.report a.positive (Move.current d hj hk X z) p =
      Reading.report a.positive (Move.current d hj (hi.trans hk) X z) p +
      ((a.S^3:ℝ):ℂ)*pulseChange a 0 V p z := by
  intro a V
  have he (r : ℕ) (hr : r ≤ endIndex) :
      Reading.report a.positive (Move.current d hj hr X z) p =
        Reading.report a.positive (Reading.carry a a (Move.current d hj (hi.trans hk) X z)) p +
        Reading.drift a a z (Move.current d hj (hi.trans hk) X z) p -
        Reading.jump a z (ShapeGauges.totalMotion d hr X (ind j) z-ShapeGauges.totalMotion d (hi.trans hk) X (ind j) z) p := by
    rw [Move.current_eq d hj hr,Move.current_eq d hj (hi.trans hk)]
    exact Reading.entry_restart a a z rfl rfl _ _ _ p
  have hv : ShapeGauges.totalMotion d hk X (ind j) z-ShapeGauges.totalMotion d (hi.trans hk) X (ind j) z = -V z := by
    simp only [ShapeGauges.totalMotion,add_sub_add_left_eq_sub]
    change normalization A (r₀) w.2.1.2.1 X • (shapeMotion d hk X).response (ind j) z -
      normalization A (r₀) w.2.1.2.1 X • (shapeMotion d (hi.trans hk) X).response (ind j) z = _
    rw [d.shapeFactor_eq,← smul_sub]
    unfold V Move.changeResponse
    rw [Complex.coe_smul,← smul_neg,neg_sub]
  have hneg : Reading.jump a z (-V z) p = -Reading.jump a z (V z) p := by simp [Reading.jump]
  rw [he k hk,he i (hi.trans hk),hv,hneg,sub_neg_eq_add,sub_self,←pulse_jump]
  simp only [Pi.zero_apply,sub_zero]
  have hz : Reading.jump a z 0 p = 0 := by simp [Reading.jump]
  rw [hz,sub_zero]



def driftBatchSize (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) (z : ℕ → Ω) : ℝ :=
  ∫ t, ∑ e ∈ d.batch hk i, ‖(shapeMotion d hk X).perturb.term t e z‖

theorem driftChange_batch (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (l : ℕ) :
    ∀ᵐ z ∂ν₀, ‖Move.changeResponse d X (hi.trans hk) hk l z‖ ≤
      scaling w A (r₀) X * (‖(h₀).jointRate (π₀) l z‖ * ‖d.driftBatchSize hk X i z‖) := by
  filter_upwards [Move.prefix_average d hi hk X,Move.term_integrable d hk X] with z hz ht
  let U := (h₀).jointRate (π₀) l z
  let σ := scaling w A (r₀) X
  have hσ : 0 < σ := Shot.factor_pos _ _ _ _
  let Y := (shapeMotion d hk X).perturb
  let Z := (shapeMotion d (hi.trans hk) X).perturb
  change ‖(σ:ℂ) • (U (Z.average volume z) - U (Y.average volume z))‖ ≤ _
  refine (_root_.norm_smul_le (σ:ℂ) (U (Z.average volume z) - U (Y.average volume z))).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg hσ.le,norm_sub_rev,←map_sub]
  refine mul_le_mul_of_nonneg_left ((U.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) hσ.le
  rw [show Y.average volume z - Z.average volume z =
      ∫ t, ∑ e ∈ d.batch hk i, Y.term t e z from hz]
  have hu : Integrable (fun t => ∑ e ∈ d.batch hk i, ‖Y.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht e (Finset.mem_filter.mp h).1).norm)
  exact (norm_integral_le_of_norm_le hu (.of_forall fun _ => norm_sum_le _ _)).trans
    (Real.le_norm_self _)


theorem driftBatchTotal (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) {p : ℕ}
    (hp : p ≠ 0) (ha : annularGain A p ≤ Real.exp (13*A)) :
    Bound ν₀ (2*p) (d.driftBatchSize hk X i) (Real.exp (23*A)) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  let u := shapeMotion d hk X
  let b := scan (motionRows d X k) N θ k
  have hh : ∀ a t, Bound ν₀ (2*p) (b.G a t) (Real.exp (10*A)) := by
    intro a t
    have hm : Measurable (b.G a t) := (b.measured a).comp measurable_prodMk_left
    refine (Bound.constant (μ:=ν₀) (p:=2*p)
      (Real.norm_of_nonneg (Real.exp_pos (10*A)).le).le).major hm.aestronglyMeasurable ?_
    exact .of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact b.bound a t z
  have he := b.absolute_batch W ((h₀).channels (endLevel))
    (ρ:=(volume : Measure UnitTorus)) (u.pairs.stencil (endLevel)) hp
    (Real.exp_pos _).le hh (d.batch hk i) (Finset.filter_subset _ _)
  refine he.mono ((mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  ring_nf

local notation "crude" => Real.exp ((historyExponent m+21)*A)
local notation "small" => Real.exp (-42*A)

def driftHiddenBatch (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) (E : Set (ℕ → Ω)) (z : ℕ → Ω) :=
  (small)*‖d.driftBatchSize hk X i z‖ + (crude)*‖E.indicator (d.driftBatchSize hk X i) z‖

theorem driftHiddenBatchBound (hk : k ≤ endIndex) (X : TangentV) (i : ℕ)
    (hn : annularGain A 128 ≤ Real.exp (13*A)) (hm : MeasurableSet E)
    (he : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+61)*A))) :
    Bound ν₀ 128 (d.driftHiddenBatch hk X i E) (Real.exp (-16*A)/2) := by
  have ha : Bound ν₀ 256 (d.driftBatchSize hk X i) (Real.exp (23*A)) :=
    d.driftBatchTotal hk X i (by decide : (128:ℕ) ≠ 0) hn
  have hh := ((ha.limit (by decide : 128 ≤ 256)).norm.scale (small)).add
    (((ha.short E he).indicator hm).norm.scale (crude)) (by decide)
  refine hh.mono ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
    ←Real.exp_add,←Real.exp_add,←Real.exp_add,
    show -42*A+23*A = -19*A by ring,
    show (historyExponent m+21)*A+(23*A+-((historyExponent m+61)*A)) = -17*A by ring,
    show -16*A = -17*A+A by ring,Real.exp_add]
  have hu : 4 ≤ Real.exp A := by
    have hh : 2 ≤ Real.exp (A/2) := by linarith only [(F₀.pinned rₛ).large,Real.add_one_le_exp (A/2)]
    nth_rw 1 [show A = A/2 + A/2 by ring]
    rw [Real.exp_add]
    nlinarith only [hh]
  have hv : Real.exp (-19*A) ≤ Real.exp (-17*A) :=
    Real.exp_le_exp.mpr (by linarith only [(F₀.pinned rₛ).pos])
  linarith only [hv,mul_le_mul_of_nonneg_left hu (Real.exp_pos (-17*A)).le]

theorem driftBatch_mono (hk : k ≤ endIndex) (X : TangentV) (lo D : ℕ)
    (x : UnitTorus) (E : Set (ℕ → Ω)) :
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo,
      d.driftHiddenBatch hk X i E z ≤ d.driftHiddenBatch hk X lo E z ∧
      ‖Move.hitSum d hk X i D x z‖ ≤ ‖Move.hitSum d hk X lo D x z‖ := by
  filter_upwards [Move.term_integrable d hk X,Move.hits_integrable d hk X D x] with z ht hh
  intro i hi
  have hb (i : ℕ) : Integrable (fun t => ∑ e ∈ d.batch hk i,
      ‖(shapeMotion d hk X).perturb.term t e z‖) volume :=
    integrable_finset_sum _ (fun e h => (ht e (Finset.mem_filter.mp h).1).norm)
  have hc : ‖d.driftBatchSize hk X i z‖ ≤ ‖d.driftBatchSize hk X lo z‖ := by
    refine le_trans ?_ (Real.le_norm_self _)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d.driftBatchSize hk X i z from
      integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _))]
    exact integral_mono (hb i) (hb lo) fun _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (d.batch_subset hk hi) (fun _ _ _ => norm_nonneg _)
  have he : ‖E.indicator (d.driftBatchSize hk X i) z‖ ≤ ‖E.indicator (d.driftBatchSize hk X lo) z‖ := by
    by_cases hz : z ∈ E
    · simpa only [indicator_of_mem hz] using hc
    simp only [indicator_of_not_mem hz,le_refl]
  refine ⟨add_le_add (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le),?_⟩
  have hn (t : UnitTorus) (p : Links N A θ k) : 0 ≤ hits D x t p := by
    unfold hits;split <;> norm_num
  refine le_trans ?_ (Real.le_norm_self _)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Move.hitSum d hk X i D x z from
    integral_nonneg fun t => Finset.sum_nonneg fun p _ => mul_nonneg (hn t p) (norm_nonneg _))]
  exact integral_mono (hh i) (hh lo) fun t =>
    Finset.sum_le_sum_of_subset_of_nonneg (d.batch_subset hk hi)
      (fun p _ _ => mul_nonneg (hn t p) (norm_nonneg _))

theorem driftPoint_visible (hj : j ≤ endIndex) (hk : k ≤ endIndex) (hi : i ≤ k)
    (X : TangentV) (p : PT)
    (hg : d.ThermalRadii hk i (ind j) D (pulseRadius (F₀.pinned rₛ) (ind j) (d.site hj).S))
    (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg (d.site hj) z x A L γ)
    (hd : PulsePrice m A L γ) (hm : d.Channels) (ha : d.NoiseAgrees j) (he : e+1 ≤ D)
    (hE : ∀ᵐ z ∂ν₀, z ∉ E → (h₀).frozenGood (ind j) z ∧
      ∀ (u : D₀) (p : PT), ‖d.cellSource hj z u p‖ ≤ A^e*‖u‖) :
    ∀ᵐ z ∂ν₀, ‖Reading.report (d.site hj).positive (Move.current d hj hk X z) p‖ ≤
      ‖Reading.report (d.site hj).positive (Move.current d hj (hi.trans hk) X z) p‖ +
      (scaling w A (r₀) X)*(d.driftHiddenBatch hk X i E z + A^D * ‖Move.hitSum d hk X i D p.2 z‖) := by
  let a := d.site hj
  let V := Move.changeResponse d X (hi.trans hk) hk (ind j)
  let t := (F₀.pinned rₛ).scheduled d.fit d.small hj
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  have ht := a.positive
  have hr := d.fit.pos hj
  have ht₁ : a.S ≤ 1 := by
    rw [show a.S = (rad j)^2 from d.site_time hj]
    have hb : rad j ≤ 1 := (Real.log_le_iff_le_exp hr).mp (d.radius_upper hj) |>.trans
      (Real.exp_le_one_iff.mpr (by linarith only [(F₀.pinned rₛ).pos]))
    exact pow_le_one₀ hr.le hb
  have hσ : 0 ≤ (scaling w A (r₀) X) := (Shot.factor_pos _ _ _ _).le
  have hv : (β/2)^2 * Shot.speed m A ≤ Real.exp ((historyExponent m+16)*A) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (by nlinarith only [q.setup.short,q.beta])
  have hs := Move.pulse_silent d hk X hi t.bound t.arc hn p hg hγ hL hp
  filter_upwards [hs,d.driftChange_batch hk hi X (ind j),hE] with z hz hz' hz₀
  let U := (h₀).jointRate (π₀) (ind j) z
  have hu : ‖U‖ ≤ Real.exp ((historyExponent m+16)*A) :=
    ((h₀).jointRate_bound _ t.bound z).trans ((hm _ t.bound).trans hv)
  obtain ⟨hl,hh⟩ := hd (norm_nonneg U) hu
  rw [d.driftPoint_delta hj hk hi]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg ht.le _)]
  by_cases hb : z ∈ E
  · have hc := point_crude_fee ht ht₁ hσ (norm_nonneg (d.driftBatchSize hk X i z)) (norm_nonneg U) hz' hh
    refine (mul_le_mul_of_nonneg_left (point_rough a V z p (hp z))
      (pow_nonneg ht.le 3)).trans (hc.trans (mul_le_mul_of_nonneg_left ?_ hσ))
    rw [driftHiddenBatch,indicator_of_mem hb]
    have hA := (F₀.pinned rₛ).pos
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨h₀',h₁⟩ := hz₀ hb
  have hc := d.pulseLine_small hj z p (fun u => h₁ u p) (pow_nonneg (F₀.pinned rₛ).pos.le e)
  have hA := (F₀.pinned rₛ).pos
  have hf := point_fee ht ht₁ hL.le hσ (norm_nonneg (d.driftBatchSize hk X i z)) (norm_nonneg (Move.hitSum d hk X i D p.2 z))
    (norm_nonneg U) (Real.exp_pos (-(γ*A^2))).le (show Real.exp (-42*A) ≤ 1 from Real.exp_le_one_iff.mpr (by linarith only [(F₀.pinned rₛ).pos]))
    (by linarith only [(F₀.pinned rₛ).large]) he hz' hc hl
  rw [driftHiddenBatch,indicator_of_not_mem hb,norm_zero,mul_zero,add_zero]
  refine le_trans ?_ hf
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le 3)
  refine (hz h₀' (ha z)).trans ?_
  have hhit := mul_le_mul_of_nonneg_left (Real.le_norm_self (Move.hitSum d hk X i D p.2 z)) hσ
  exact add_le_add (mul_le_mul_of_nonneg_left hhit (norm_nonneg (d.pulseLine a (ind j) z p)))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hhit (norm_nonneg U))) (by positivity))

local notation "ε₀" => Real.exp (-16*A)
local notation "u₀" => (historyExponent m+61)
local notation "hop" => (4*(r+2)+3)

def driftOldMajor (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (lo : ℕ)
    (p : PT) (ρ a₁ a₂ : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∃ (F : Pieces.Tape → ℝ) (Q : (ℕ → Ω) → ℝ),
    RawMajor W ρ 128 F a₁ a₂ (ε₀) ∧ Bound ν₀ 128 Q ((ε₀)/2) ∧
    ∀ᵐ z ∂d.pointLaw k, z ∉ E → ∃ i, lo ≤ i ∧ ∃ hi : i ≤ k,
      ‖Reading.report (d.site hj).positive (Move.current d hj (hi.trans hk) X z) p‖ ≤
        scaling w A (r₀) X*(‖F (Pieces.project W z)‖+‖Q z‖)

theorem driftPoint_alternatives (hj : j ≤ endIndex) (hk : k ≤ endIndex)
    (hjk : j ≤ k) (hr : Regime C N θ) (hw : w ∈ Plate β J A) (hn : (k:ℝ) ≤ A)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.val rₛ.property).radius ≤ A) (hm : m.d.φ.radius ≤ A) (hdep : m.dependency ≤ A)
    (hA : 12 ≤ A) (hγ : 0 < γ) (hL : 0 < L)
    (hp : ∀ z x, WarmLeg (d.site hj) z x A L γ)
    (hd : PulsePrice m A L γ) (hc : d.Channels) (ha : d.NoiseAgrees j)
    (he : e+1 ≤ hop) (hr' : k-lo ≤ r+2) (h : d.RowSource hj e)
    (X : TangentV) (p : PT) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*((u₀)*A)) ∧
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo, ∀ hi : i ≤ k,
      ‖Reading.report (d.site hj).positive (Move.current d hj hk X z) p‖ ≤
      ‖Reading.report (d.site hj).positive (Move.current d hj (hi.trans hk) X z) p‖ +
      (scaling w A (r₀) X)*(d.driftHiddenBatch hk X lo E z + A^hop * ‖Move.hitSum d hk X lo hop p.2 z‖) := by
  obtain ⟨E,hE,he',hh⟩ := h
  refine ⟨E,hE,he',ae_all_iff.mpr fun i => ?_⟩
  by_cases hv : lo ≤ i ∧ i ≤ k
  · let t := (F₀.pinned rₛ).scheduled d.fit d.small hj
    have hu := d.fit.positive.le.trans d.fit.low
    have hS : (F₀.pinned rₛ).grid.t (ind j) ≤ (d.site hj).S := ((F₀.pinned rₛ).grid.onArc t.bound t.arc).before
    have hv' : (d.site hj).S ≤ A^(4*(r+2))*(rad i)^2 := by
      rw [d.site_time]
      exact (pow_le_pow_left₀ (d.fit.pos hj).le (d.fit.site_le hr hjk hk) 2).trans
        ((d.fit.site_ratio hr hv.2 hk).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hu (by omega)) (sq_nonneg _)))
    have hg := d.pulse_radii hr hk hv.2 hw hn t.bound hφ hm hdep hA hS hv'
    have hσ : 0 ≤ (scaling w A (r₀) X) := (Shot.factor_pos _ _ _ _).le
    filter_upwards [d.driftPoint_visible hj hk hv.2 X p hg hγ hL hp hd hc ha he hh,
      d.driftBatch_mono hk X lo hop p.2 E] with z hz hz'
    exact fun _ _ => hz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (hz' i hv.1).1 (mul_le_mul_of_nonneg_left (hz' i hv.1).2
        (pow_nonneg (F₀.pinned rₛ).pos.le _))) hσ))
  exact .of_forall fun _ h h' => (hv ⟨h,h'⟩).elim

theorem driftPoint_major (hj : j ≤ endIndex) (hk : k ≤ endIndex)
    (hn : annularGain A 128 ≤ Real.exp (13*A))
    (p : PT) (h : d.driftOldMajor hj hk X lo p (R₀) a₁ a₂ E)
    (hb : ∃ T, MeasurableSet T ∧ (ν₀).real T ≤ Real.exp (-256*((u₀)*A)) ∧
    ∀ᵐ z ∂ν₀, ∀ i ≥ lo, ∀ hi : i ≤ k,
      ‖Reading.report (d.site hj).positive (Move.current d hj hk X z) p‖ ≤
      ‖Reading.report (d.site hj).positive (Move.current d hj (hi.trans hk) X z) p‖ +
      (scaling w A (r₀) X)*(d.driftHiddenBatch hk X lo T z + A^D * ‖Move.hitSum d hk X lo D p.2 z‖)) :
    ∃ Z : (ℕ → Ω) → ℝ, d.shapeNextCost hk X l lo D a₁ a₂ 15 Z ∧
      ∀ᵐ z ∂d.pointLaw k, z ∉ E →
        ‖Reading.report (d.site hj).positive (Move.current d hj hk X z) p‖ ≤ (scaling w A (r₀) X)*‖Z z‖ := by
  obtain ⟨F,Q,hF,hQ,hh⟩ := h
  obtain ⟨T,hm,he,ht⟩ := hb
  let U z := ‖F (Pieces.project W z)‖ + ‖Q z‖ + d.driftHiddenBatch hk X lo T z
  let Z z := U z + A^D*‖Move.hitSum d hk X lo D p.2 z‖
  have hA := (F₀.pinned rₛ).pos
  have hu : Bill W (R₀) a₁ a₂ (Real.exp (-16*A)) 1 U := by
    have hb := hQ.norm.add (d.driftHiddenBatchBound hk X lo hn hm he) (by decide)
    rw [add_halves] at hb
    unfold Bill
    simp only [one_mul]
    refine ⟨F,_,hF,hb,.of_forall fun z => ?_⟩
    unfold U
    rw [add_assoc]
    exact (norm_add_le _ _).trans (add_le_add (norm_norm _).le le_rfl)
  refine ⟨Z,⟨U,_,?_,⟨Move.hit_list d hk X (le_refl lo) D p.2⟩,?_⟩,?_⟩
  · have hs : Real.exp (-16*A) ≤ Real.exp (-15*A) := Real.exp_le_exp.mpr (by linarith only [(F₀.pinned rₛ).pos])
    unfold Bill at hu ⊢
    simp only [one_mul] at hu ⊢
    exact Allowance.mono hu le_rfl le_rfl hs hs
  · exact .of_forall fun z => (norm_add_le _ _).trans
      (add_le_add le_rfl (Real.norm_of_nonneg (by positivity)).le)
  have ht' := ae_restrict_of_ae (s:=((h₀).safe (ind k))) ht
  filter_upwards [hh,ht'] with z hz hz'
  intro hz₀
  obtain ⟨i,hi,hi',hv⟩ := hz hz₀
  refine (hz' i hi hi').trans ((add_le_add hv le_rfl).trans ?_)
  rw [←mul_add,←add_assoc]
  exact mul_le_mul_of_nonneg_left (Real.le_norm_self (Z z)) (Shot.factor_pos _ _ _ _).le

end Board
end Gauge
end Critical.Shield.Method.Vary
end
