import Critical.TangentDuoPanelOrigin
import Critical.TangentDuoCell
import Critical.TangentDuoSensor

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance routePanelReadingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelReadingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

variable {p' r : ℕ}
local notation "σ₀" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "τ" => s.startTime

def panelMark (j : ℕ) (X : Column) :=
  (s.flat_shot b.grid j).blockRow h (r₀) X (b.terminalValue j X (b.terminalWalk X j) ((level) j))

include b in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_tangent (hl : l ≤ s.grid.k) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hp : RateProbes s K) (hy : Even.Bound ν₀ p' h.width (A^5/s.startTime))
    (v : Input) {D : ℝ} (hd : shortSize s v ≤ D)
    (he : 4*basisCharge*‖v‖ ≤ Real.exp (24*A)*D)
    (hr : (1+allGain m K)^l ≤ A^o) :
    let T := fun z => h.tangentJet l z v
    Even.Capped ((ν₀).restrict (h.safe l)) p' T ((A^(o+5)*D)/s.startTime) ∧
    Even.Capped ν₀ p' T ((Real.exp (24*A)*(A^(o+5)*D))/s.startTime) := by
  intro T
  have hn := (shortSize_nn s v).trans hd
  have hA := s.pos
  have ht := s.startTime_pos
  constructor
  · have hh : ∀ᵐ z ∂(ν₀).restrict (h.safe l), ‖T z‖ ≤ A^o*D*‖h.width z‖ := by
      filter_upwards [h.tangentJet_eq b.room hl v] with z hz
      exact (congrArg norm hz).trans_le ((early_vector h hl hg hp z v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hr hd (shortSize_nn s v) (by positivity))
          (norm_nonneg _)))
    refine ((hy.capped.mono_measure Measure.restrict_le_self).weighted (by positivity) hh).mono ?_
    rw [pow_add]; exact le_of_eq (by ring)
  · have hh : ∀ᵐ z ∂ν₀, ‖T z‖ ≤ A^o*(Real.exp (24*A)*D)*‖h.width z‖ := by
      refine .of_forall fun z => (early_global h hl hg hp z v).trans ?_
      have hc := basisCharge_nn
      exact mul_le_mul_of_nonneg_right (mul_le_mul hr he (by positivity) (by positivity))
          (norm_nonneg _)
    refine (hy.capped.weighted (by positivity) hh).mono ?_
    rw [pow_add]; exact le_of_eq (by ring)


theorem panel_current {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (X : Column) (hp : p' ≠ 0)
    (hS : (b.corner j).S ≤ A^o*s.startTime) {D : ℝ} (hd : 0 ≤ D)
    (hb : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ D)
    (hT : Even.Capped μ p' (fun z => h.tangentJet (((level) j)) z
      (forward (r₀) w.2.1.2.1 X)) (D/s.startTime))
    (hU : Even.Capped μ p' (b.terminalValue j X (b.terminalWalk X j) (((level) j))) (D/s.startTime)) :
    Even.Capped μ p' (b.panelMark j X) ((4/β^2 / (b.corner j).S)*(orbital s o *D)) := by
  let a := b.corner j
  let V := forward (r₀) w.2.1.2.1 X
  have hu : a.S ≤ 1 := b.corner_small j
  have hi := a.positive
  have h₁ := s.pos
  have h₂ := q.beta
  have h₃ := q.setup.bound
  have h₄ := s.startTime_pos
  let E := 8*(β+q.setup.potential*A^o+1)
  have he : 0 ≤ E*D := by unfold E; positivity
  have h₅ : 8*(β+q.setup.potential/s.startTime*a.S+1)*‖kinetic V.2.1‖ ≤ E*D := by
    refine mul_le_mul ?_ hb (norm_nonneg _) (by unfold E; positivity)
    have hh : q.setup.potential/s.startTime*a.S ≤ q.setup.potential*A^o :=
      (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ q.setup.potential/s.startTime)).trans_eq
        (by field_simp;ring)
    unfold E
    linarith only [hh]
  obtain ⟨Y,hY,hy⟩ := hT.sub hU hp
  have h₆ := (((Even.Bound.constant (le_of_eq (Real.norm_of_nonneg he))
    (μ:=ν₀)).mono_measure hμ).add (hY.scale a.S) hp).scale (4/β^2/a.S)
  rw [Real.norm_of_nonneg hi.le,Real.norm_of_nonneg (by positivity : 0 ≤ 4/β^2/a.S)] at h₆
  have h₇ : a.S*(D/s.startTime + D/s.startTime) ≤ 2*A^o*D := by
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    field_simp
    ring
  refine ⟨_,h₆.mono (mul_le_mul_of_nonneg_left (le_trans (add_le_add_left h₇ _)
    (le_of_eq ?_)) (by positivity)),?_⟩
  · unfold E orbital;ring
  filter_upwards [hy] with z hz
  change ‖b.panelMark j X z‖ ≤ (4/β^2/a.S)*(E*D+a.S*Y z)
  rw [panelMark,b.full_row]
  let r := s.flat_shot b.grid j
  refine (Reading.short_sandwich a z hu (h.bounded r.bound (restore W z))
    V.2.1 (b.earlierJet j X V (Shot.factor A (r₀) w.2.1.2.1 X) ((level) j) z)).trans ?_
  have hs₀ (α : ℝ) (T : Op) : (α:ℂ) • T = α • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  unfold earlierJet Room.correctedJet
  rw [hs₀]
  exact mul_le_mul_of_nonneg_left (add_le_add h₅ (mul_le_mul_of_nonneg_left hz hi.le))
    (by positivity)


theorem panel_row (hs : (ν₀).real (h.safe ((level) j))ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) (X : Column) (hj : j < k)
    {D : ℝ} (hP : 128 ≤ p')
    (hu' : Even.Capped ((ν₀).restrict (h.safe ((level) j))) p' (b.panelMark j X) D)
    (hv' : Even.Capped ν₀ p' (b.panelMark j X)
      (Real.exp (24*A)*D)) (u : UnitTorus) :
    Even.Bound ν₀ p' ((b.terminalWalk X k j).read u)
      (Shot.readingCost (D₀*Real.log A) * (b.corner j).S *
        (3*D) / Shot.factor A (r₀) w.2.1.2.1 X) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  let q₁ := s.flat_shot b.grid j
  let T := b.panelMark j X
  let ℓ := D₀*Real.log A
  let a := b.corner j
  have hu : a.S ≤ 1 := b.corner_small j
  have hn := a.positive
  have hd := Shot.readingCost_pos ℓ
  have hp : p' ≠ 0 := by omega
  let S := h.safe (((level) j))
  have hS : MeasurableSet S := h.safe_meas q₁.bound
  have ha : AEStronglyMeasurable T ((ν₀).restrict S) := by
    unfold T panelMark
    rw [funext (b.full_row j X q₁)]
    exact b.earlier_measured _ _ _ _ _
  have hhi : Even.Bound ν₀ p' (S.indicator T) D := (hu'.bound ha).indicator hS
  have he : ‖∫ b, T b ∂ν₀‖ ≤ 2*D := by
    obtain ⟨Y,hY,hy⟩ := hv'
    have h₁ : Even.Bound ((ν₀).restrict (h.safe ((level) j))) 128 T D :=
      ((hhi.limit hP).mono_measure (Measure.restrict_le_self (s:=S))).major ha (by
        filter_upwards [ae_restrict_mem hS] with z hz
        rw [indicator_of_mem hz])
    have h₂ : Even.Capped ν₀ 128 T (Real.exp (24*A)*D) := ⟨Y,hY.limit hP,hy⟩
    refine (h₂.safe_mean hS h₁).trans ?_
    have h₃ : Real.sqrt ((ν₀).real Sᶜ) ≤ Real.exp (-(24*A)) := by
      refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hs.trans ?_⟩
      rw [sq,←Real.exp_add,Real.exp_le_exp]
      have h₄ : 108+2*historyExponent m ≤ crudePrice m := le_max_right _ _
      nlinarith only [mul_le_mul_of_nonneg_right h₄ s.pos.le,
        mul_nonneg (historyExponent_nonneg m) s.pos.le,s.pos]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₃
      (mul_nonneg (Real.exp_pos _).le hu'.pos))).trans_eq ?_
    rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,two_mul]
  have hh : ∀ᵐ z ∂ν₀, ‖(b.terminalWalk X k j).read u z‖ ≤
      (Shot.readingCost ℓ*a.S/c) * ‖S.indicator T z - ∫ b, T b ∂ν₀‖ := by
    filter_upwards [b.terminal_row_formula X hj] with z hz
    rw [hz u,Real.norm_eq_abs]
    by_cases hz₀ : z ∈ b.good
    · rw [indicator_of_mem hz₀, indicator_of_mem (show z ∈ S from b.safe _ hz₀)]
      refine (Shot.trim_self _ _).trans ?_
      rw [abs_div,abs_of_pos (Shot.factor_pos _ _ _ _),div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (q₁.cube_cost h hu (show 0 < b.grid.scale j from Real.exp_pos _) ℓ (T z - ∫ b, T b ∂ν₀) u) hc.le
    rw [indicator_of_not_mem hz₀,abs_zero]
    positivity
  have hme : Measurable ((b.terminalWalk X k j).read u) :=
    (b.terminalWalk X k j).measured.comp (measurable_const.prodMk measurable_id)
  refine ((hhi.sub (Even.Bound.constant he) hp).weighted (by positivity)
    hme.aestronglyMeasurable hh).mono (le_of_eq ?_)
  rw [div_mul_eq_mul_div]
  ring


theorem panel_reading (hi : i < k)
    (hs : (ν₀).real (h.safe ((level) i))ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) (hg : ‖w.2.1.2.1‖ ≤ 1) (hK : RateProbes s K)
    (hp : 128 ≤ p') (hy : Even.Bound ν₀ p' h.width (A^5/τ))
    (hD : shortSize s (forward (r₀) w.2.1.2.1 X) ≤ D) (he : 4*basisCharge*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (24*A)*D)
    (hr : (1+allGain m K)^(((level) i)) ≤ A^r)
    (hS : (b.corner i).S ≤ A^o*τ)
    (hL : A^(r+5)*D ≤ L)
    (hU : Even.Capped ν₀ p' (b.terminalValue i X (b.terminalWalk X i) (((level) i))) (L/τ))
    (x : UnitTorus) :
    Even.Bound ν₀ p' ((b.terminalWalk X k i).read x) (rowPrice s D₀ A o*L/σ₀) := by
  let a := b.corner i
  let G := Real.exp (24*A)
  let c := 4/β^2 / a.S
  have h₁ := s.pos
  have h₂ := s.startTime_pos
  have hv := (shortSize_nn s (forward (r₀) w.2.1.2.1 X)).trans hD
  have hE := one_le_pow₀ (n:=r+5) (show 1 ≤ A by linarith only [s.large])
  have hd := (le_mul_of_one_le_left hv hE).trans hL
  have hℓ := hv.trans hd
  have hh : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ L := by
    refine le_trans ?_ (hD.trans hd)
    exact le_add_of_nonneg_left (by positivity)
  have hG : 1 ≤ G := Real.one_le_exp_iff.mpr (by positivity)
  have hgp := zero_lt_one.trans_le hG
  have ha : L ≤ G*L := le_mul_of_one_le_left hℓ hG
  have hp' : p' ≠ 0 := by omega
  have hl := (s.flat_shot b.grid i).bound
  obtain ⟨hb,hf⟩ := b.panel_tangent hl hg hK hy (forward (r₀) w.2.1.2.1 X) hD he hr
  have hs₁ : Even.Capped ((ν₀).restrict (h.safe ((level) i))) p' (b.panelMark i X) (c*(orbital s o*L)) :=
    b.panel_current Measure.restrict_le_self X hp' hS hℓ hh
      (hb.mono (div_le_div_of_nonneg_right hL h₂.le)) (hU.mono_measure Measure.restrict_le_self)
  have hs₂ : Even.Capped ν₀ p' (b.panelMark i X) (G*(c*(orbital s o*L))) := by
    refine (b.panel_current le_rfl X hp' hS (hℓ.trans ha) (hh.trans ha)
      (hf.mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hgp.le) h₂.le))
      (hU.mono (div_le_div_of_nonneg_right ha h₂.le))).mono ?_
    unfold c a
    exact le_of_eq (by ring)
  refine (b.panel_row hs X hi hp hs₁ hs₂ x).mono ?_
  have h₃ := a.positive
  change Shot.readingCost _ * a.S * (3*(c*(orbital s o*L))) / σ₀ ≤ _
  unfold rowPrice c
  apply le_of_eq
  congr 1
  field_simp [h₃.ne',q.beta.ne']
  ring


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

