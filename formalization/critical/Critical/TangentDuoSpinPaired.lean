import Critical.TangentDuoSpinClips
import Critical.AnnulusFreeScaleLaw
import Critical.TangentSlotNearAmount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinPairedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance duoSpinPairedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinPairedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even


private theorem spin_meas_delta {α : Type} [MeasurableSpace α] {μ : Measure α}
    {ν : Measure (α × α)} {S : Set α} (hs : MeasurableSet S)
    (h₁ : MeasurePreserving Prod.fst ν μ) (h₂ : MeasurePreserving Prod.snd ν μ)
    {Y : α → Op} (hy : AEStronglyMeasurable Y (μ.restrict S)) :
    AEStronglyMeasurable (fun z => Y z.1 - Y z.2) (ν.restrict (S ×ˢ S)) := by
  refine ⟨fun z => hy.mk Y z.1-hy.mk Y z.2,
    ((hy.stronglyMeasurable_mk.comp_measurable measurable_fst).sub
      (hy.stronglyMeasurable_mk.comp_measurable measurable_snd)),?_⟩
  have he := (ae_restrict_iff' hs).mp hy.ae_eq_mk
  apply (ae_restrict_iff' (hs.prod hs)).mpr
  filter_upwards [h₁.quasiMeasurePreserving.ae he,h₂.quasiMeasurePreserving.ae he] with z hz hz' hu
  exact congrArg₂ (·-·) (hz hu.1) (hz' hu.2)


private theorem spin_cube_cost {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b r ℓ : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (x : UnitTorus) (F : Atom → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hu : ∀ v ∈ Shot.cube r ℓ x, Bill ν (F v) b) :
    Capped ν 128 (fun z => (r^8)⁻¹ * ∫ v in Shot.cube r ℓ x, F v z)
      ((2*(|ℓ|+1))^4*b) := by
  let U := Shot.cube r ℓ x
  have hU : MeasurableSet U :=
    (measurableSet_lt (measurable_fst.dist (measurable_const (a:=x))) measurable_const).inter
      (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
  have ha := average_scaled (ν:=(volume : Measure Atom)) (Y:=F)
    (B:=(volume : Measure Atom).real U*b) hU hF
    (mul_nonneg measureReal_nonneg hb)
    (fun v hv => by simpa only [abs_of_nonneg measureReal_nonneg] using
      (hu v hv).scale ((volume : Measure Atom).real U))
  have hg := (ha.scale (r^8)⁻¹).mono (b:=(2*(|ℓ|+1))^4*b) (by
    rw [abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Shot.cube_volume hr (ℓ) (x)) hb) (by positivity : 0 ≤ (r^8)⁻¹)).trans_eq ?_
    rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul])
  apply Bound.capped
  exact ⟨hg.nn,hg.meas.aestronglyMeasurable,by simpa only [Nat.cast_ofNat] using hg.bound⟩

/-- A bound for the actual kernel at every pair in a cell yields a bound
for the saved scalar observable on the same pair of tapes. -/
theorem spin_average (hi : i < endIndex) (X : Column) (t : UnitTorus) (u : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    {ρ : ℝ} (hb : 0 ≤ ρ) (hm : 1 ≤ ℓ₀)
    (hs : let S := h.safe ((level) i)
          let ν := (Twin.law (ν₀) (b.spin_local_le hi t u)).restrict (S ×ˢ S)
          ∀ p : Atom, dist p.1 (tile t u) ≤ 3/2*((ℓ₀)*(b.grid.scale i)) →
            dist p.2 (tile t u) ≤ 3/2*((ℓ₀)*(b.grid.scale i)) →
            Capped ν 128 (fun z =>
              Reading.report (b.front i).positive (b.spinEarlier i X z.1) p -
                Reading.report (b.front i).positive (b.spinEarlier i X z.2) p) ρ) :
    b.spinSaved hi X t u ((2*(|ℓ₀|+1))^4*ρ) := by
  let S := h.safe ((level) i)
  let ν := (Twin.law (ν₀) (b.spin_local_le hi t u)).restrict (S ×ˢ S)
  let Y := b.spinEarlier i X
  let U := Shot.cube ((b.grid.scale i)) (ℓ₀) (tile t u)
  let σ := s.flat_shot b.grid i
  let Z := fun z : (ℕ → Ω) × (ℕ → Ω) => Y z.1-Y z.2
  have hZ : AEStronglyMeasurable Z ν := spin_meas_delta
    (h.safe_meas σ.bound) (Twin.first _ _) (Twin.second _ _) (b.earlier_measured i X (forward (r₀) w.2.1.2.1 X) (Shot.factor A (r₀) w.2.1.2.1 X) σ)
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
  have hr : 0 < b.grid.scale i := Real.exp_pos _
  have hu : ∀ v ∈ U, Bill ν (F v) ρ := by
    intro v hv
    have hc : (b.grid.scale i) ≤ (ℓ₀)*(b.grid.scale i) := le_mul_of_one_le_left hr.le hm
    have hv₁ : dist v.1 (tile t u) < (b.grid.scale i) / 2 := hv.1
    have hv₂ : dist v.2 (tile t u) ≤ (ℓ₀)*(b.grid.scale i) + (b.grid.scale i)/2 := by
      refine (dist_triangle v.2 v.1 _).trans (add_le_add ?_ hv₁.le)
      rw [dist_comm]; exact hv.2
    have he : Capped ν 128 (F v) ρ := by
      refine (hs v (by linarith only [hr,hv₁,hc]) (by linarith only [hr,hv₂,hc])).major ?_
      filter_upwards [hZ.ae_eq_mk] with z hz
      have hx : σ.cubeEntry h (T z) v =
          Reading.report (b.front i).positive (Y z.1) v -
            Reading.report (b.front i).positive (Y z.2) v := by
        change σ.cubeEntry h (hZ.mk Z z) v = _
        rw [← hz]
        change σ.cubeEntry h (Y z.1-Y z.2) v = σ.cubeEntry h (Y z.1) v -
          σ.cubeEntry h (Y z.2) v
        simp only [Shot.cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
          inner_sub_right,mul_sub]
      unfold F
      rw [hx,Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    have hf := hme v
    have hc' := (he.bound hf.aestronglyMeasurable).upper
    simp only [Nat.cast_ofNat] at hc'
    exact ⟨hb,hf,hc'⟩
  have hx := spin_cube_cost hb hr (ℓ:=ℓ₀) (tile t u) F hF hu
  refine hx.major ?_
  filter_upwards [hZ.ae_eq_mk] with z hz
  change ‖b.spinForm i (tile t u) (Z z)‖ ≤ ‖b.spinForm i (tile t u) (hZ.mk Z z)‖
  rw [hz]


def SpinNear (hi : i < endIndex) (X : Column) (H : ℝ) : Prop :=
  let S := h.safe ((level) i)
  ∀ (t : UnitTorus) (u : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))),
    let ν := (Twin.law (ν₀) (b.spin_local_le hi t u)).restrict (S ×ˢ S)
    ∀ p : Atom, dist p.1 (tile t u) ≤ 3/2*((ℓ₀)*(b.grid.scale i)) →
      dist p.2 (tile t u) ≤ 3/2*((ℓ₀)*(b.grid.scale i)) →
      Capped ν 128 (fun z =>
        Reading.report (b.front i).positive (b.spinEarlier i X z.1) p -
          Reading.report (b.front i).positive (b.spinEarlier i X z.2) p) (A^(-1/6:ℝ)*H)

theorem spin_near_saved (hi : i < endIndex) (ht : θ ≤ 1/100000000)
    (hq : Shortage A θ D₀) (hM : 1 ≤ D₀) (hh : 0 ≤ H) (hσ : b.SpinNear hi X H) :
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ j, b.spinSaved hi X t j (A^(-1/7:ℝ)*H) := by
  have hn := zero_lt_one.trans_le hq.large
  have hsmall : cellPrice A D₀ ≤ FreeSum.allowance A θ :=
    by linarith only [hq.cash,show 0 ≤ cellPrice A D₀ by unfold cellPrice; positivity]
  have hc : cellPrice A D₀ * (A^(-1/6:ℝ)*H) ≤ A^(-1/7:ℝ)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hsmall
      (by positivity : 0 ≤ A^(-1/6:ℝ))).trans ?_) hh
    rw [FreeSum.allowance,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hq.large (by linarith only [ht])
  exact .of_forall fun t u => Capped.mono
    (b.spin_average hi X t u (by positivity : 0 ≤ A^(-1/6:ℝ)*H)
      (one_le_mul_of_one_le_of_one_le hM hq.scale) (hσ t u)) hc

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
