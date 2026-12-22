import Critical.AnnulusFreeGapForms
import Critical.AnnulusFreeRareDouble

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeGapBandInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000
set_option maxRecDepth 3500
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

open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}

open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h

open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical

local notation "L₁" => annulus A θ
local instance freeGapBandSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance freeGapBandBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even
local notation "rad" => b.grid.scale i
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance freeGapBandVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

private def middleBand (r ℓ : ℝ) (x : UnitTorus) := View.stripe r x \ FreeSum.patch r ℓ x

private theorem middleBand_meas (r ℓ : ℝ) (x : UnitTorus) : MeasurableSet (middleBand r ℓ x) :=
  (measurableSet_ball.prod MeasurableSet.univ).diff (FreeSum.patch_meas _ _ _)

private theorem integral_piece {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b c : ℝ} (hb : 0 ≤ b) {V : Set (Atom)} (hV : MeasurableSet V)
    (F : Atom → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hu : ∀ v ∈ V, Bound ν 2 (F v) b) (hv : (π₀).real V ≤ c) :
    Bound ν 2 (fun z => ∫ v in V, F v z ∂π₀) (c*b) := by
  have h := second_scaled (ν:=π₀) (Y:=F) (B:=(π₀).real V*b) hV hF
    (mul_nonneg measureReal_nonneg hb)
    (fun v hv => by simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,smul_eq_mul] using
      (hu v hv).scale ((π₀).real V))
  exact h.mono (mul_le_mul_of_nonneg_right hv hb)

private theorem belt_integral {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b c r ℓ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 < r)
    (x : UnitTorus) (F : Atom → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hi : ∀ z, Integrable (fun p => F p z) (π₀))
    (hu : ∀ p : Atom, ℓ*r < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*r → Bound ν 2 (F p) b)
    (hv : ∀ p : Atom, A^2*r < dist p.1 p.2 → Bound ν 2 (F p) c) :
    Bound ν 2 (fun z => ∫ v in middleBand r ℓ x, F v z ∂π₀)
      (r^8*(2*(|A^2|+1))^4*b + c) := by
  let U := middleBand r ℓ x
  let V := U ∩ FreeSum.patch r (A^2) x
  have hU := middleBand_meas r ℓ x
  have hV : MeasurableSet V := hU.inter (FreeSum.patch_meas _ _ _)
  have he : ∀ z, (∫ p in U, F p z ∂π₀) =
      (∫ p in V, F p z ∂π₀) + (∫ p in U \ V, F p z ∂π₀) := by
    intro z
    rw [integral_diff hV (hi z).integrableOn inter_subset_left]
    ring
  have h₁ := integral_piece hb hV F hF (fun p hp => hu p
    (lt_of_not_ge (fun h => hp.1.2 ⟨hp.1.1.1,h⟩)) hp.2.2)
    ((measureReal_mono (show V ⊆ Shot.cube r (A^2) x from inter_subset_right)).trans
      (Shot.cube_volume hr (A^2) x))
  have h₂ := integral_piece hc (hU.diff hV) F hF (fun p hp => hv p
    (lt_of_not_ge (fun h => hp.2 ⟨hp.1,hp.1.1.1,h⟩)))
    ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)
  change Bound ν 2 (fun z => ∫ v in U, F v z ∂π₀) _
  simp_rw [he]
  rw [one_mul] at h₂
  exact h₁.add h₂ (by decide)

theorem gap_centered_fee {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} {Y : α → ℝ} {a D T u b : ℝ}
    (hi : Integrable Y μ) (hc : (∫ z, Y z ∂μ) = 0)
    (hy : Bound μ 256 (fun z => Y z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : D*Real.exp (-127*T) ≤ u)
    (h : Capped (μ.restrict S) 2 (fun z => Y z + a) b) :
    Bound μ 2 Y (b+u+(b+u)) := by
  let Z := fun z => Y z + a
  have hn : Bound μ 2 (Sᶜ.indicator Z) (D * Real.exp (-127*T)) := by
    refine ((hy.shorten (by decide : 2 ≤ 256) (by decide) _).indicator hs.compl).mono ?_
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
      measureReal_nonneg hp (by norm_num : (0:ℝ) ≤ 1/(2:ℕ)-1/(256:ℕ))).trans_eq ?_) hy.pos
    rw [←Real.exp_mul]
    norm_num
    ring_nf
  have hl := (h.bound (hy.measured.mono_measure Measure.restrict_le_self)).indicator hs
  have hu : Bound μ 2 Z (b+u) := by
    have hh := hl.add (hn.mono hcost) (by decide)
    have he : (fun z => (S.indicator Z) z + (Sᶜ.indicator Z) z) = Z := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    simpa only [he,Z] using hh
  have hm := hu.mean (by decide)
  dsimp only [Z] at hm
  rw [integral_add hi (integrable_const a),hc,zero_add,integral_const,
    measureReal_univ_eq_one,one_smul] at hm
  simpa only [Z,add_sub_cancel_right] using hu.sub (.constant hm) (by decide)


theorem gap_band_read (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000)
    (t : UnitTorus) (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) (hh : 0 ≤ H)
    (hm : let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
          ∀ p : Atom, (ℓ₀)*r < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*r →
            Capped ((ν₀).restrict (h.safe ((level) i))) 2
              (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p) (A^(-80:ℝ)*H))
    (hf : let r := 1/(b.grid.cells ⟨i,hi⟩:ℝ)
          ∀ p : Atom, A^2*r < dist p.1 p.2 →
            Capped ((ν₀).restrict (h.safe ((level) i))) 2
              (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p) (Real.exp (-31*A)*H)) :
    let S := h.safe ((level) i)
    let L := b.gapBelt hi hl hu t j
    Capped ((ν₀).restrict S) 2 (fun z => L (b.spinDirection i X z) +
      L ((s.flat_shot b.grid i).expected h (r₀) X))
      ((1/(b.grid.cells ⟨i,hi⟩:ℝ))^8*(2*(|A^2|+1))^4*(A^(-80:ℝ)*H) + Real.exp (-31*A)*H) := by
  intro S L
  let ν := (ν₀).restrict S
  let σ := s.flat_shot b.grid i
  let Z := b.spinEarlier i X
  have hZ : AEStronglyMeasurable Z ν := b.earlier_measured i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) σ
  let T := hZ.mk Z
  let F (v : Atom) z := (σ.cubeEntry h (T z) v).re
  have hme (v : Atom) : Measurable (F v) := by
    have hc : Continuous (fun V => (σ.cubeEntry h V v).re) := by
      unfold Shot.cubeEntry physicalHeatSmoothedKernel; fun_prop
    exact (hc.comp_stronglyMeasurable hZ.stronglyMeasurable_mk).measurable
  have hF : Measurable (Function.uncurry F) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ ?_
    · intro z
      exact Complex.continuous_re.comp (continuous_const.mul
        (continuous_physicalHeatSmoothedKernel (Shot.warm_pos (b.front i).positive) (T z)))
    · exact hme

  have hint (z) : Integrable (fun p => F p z) (π₀) :=
    (Complex.continuous_re.comp (continuous_const.mul
      (continuous_physicalHeatSmoothedKernel (Shot.warm_pos (b.front i).positive) (T z)))).integrable_of_hasCompactSupport
      (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  have he (v : Atom) {r : ℝ} (hv : Capped ν 2 (fun z =>
      Reading.report (b.front i).positive (Z z) v) r) : Bound ν 2 (F v) r := by
    refine Capped.bound (hv.major ?_) (hme v).aestronglyMeasurable
    filter_upwards [hZ.ae_eq_mk] with z hz
    change ‖(Reading.report (b.front i).positive (hZ.mk Z z) v).re‖ ≤ _
    rw [←hz,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hn := s.pos
  have hn' : 0 < (b.grid.cells ⟨i,hi⟩:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
  have hs := belt_integral (A:=A) (ℓ:=ℓ₀) (show 0 ≤ A^(-80:ℝ)*H by positivity)
    (show 0 ≤ Real.exp (-31*A)*H by positivity) (one_div_pos.mpr hn') (tile t j)
    F hF hint (fun p h₁ h₂ => he p (hm p h₁ h₂))
    (fun p h₁ => he p (hf p h₁))
  refine hs.capped.major ?_
  have hS : MeasurableSet S := h.safe_meas σ.bound
  filter_upwards [hZ.ae_eq_mk,ae_restrict_mem hS] with z hz ht
  rw [b.spin_direction_on i X z ht,map_sub,sub_add_cancel]
  change ‖L (Z z)‖ ≤ ‖∫ p in middleBand (1/(b.grid.cells ⟨i,hi⟩:ℝ)) (ℓ₀) (tile t j), F p z ∂π₀‖
  rw [hz,b.gapBelt_apply]
  exact le_rfl


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
