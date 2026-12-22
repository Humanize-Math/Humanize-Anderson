import Critical.TangentDuoSpinPattern
import Critical.AnnulusFreeGradientDimensions
import Critical.AnnulusFreeGradientRaw
import Critical.AnnulusFreeGradientBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinColumnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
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
local instance duoSpinColumnsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinColumnsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows

open Spatial.Fourth Room
local notation "ε₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "V₁" => Board.gradientSize A θ

private theorem scale_eighth {u : UnitTorusL2} {x : UnitTorus} {κ' r Z : ℝ}
    (hu : Room.ScaledEighth u x κ r Z) (hr : 0 < r) (hk : κ' ≤ κ) :
    Room.ScaledEighth u x κ' r Z := by
  obtain ⟨hm,hc⟩ := hu
  have he : ∀ᵐ y ∂(volume : Measure UnitTorus),
      ‖weightedColumn (2*κ') r x u y‖^8 ≤ ‖weightedColumn (2*κ) r x u y‖^8 := by
    filter_upwards [torusMultiplication_coe (Spatial.Fourth.radial (2*κ') r x) u,
      torusMultiplication_coe (Spatial.Fourth.radial (2*κ) r x) u] with y hy hy'
    rw [weightedColumn,weightedColumn,hy,hy',norm_mul,norm_mul]
    simp only [Spatial.Fourth.radial,ContinuousMap.coe_mk,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hk])
        (div_nonneg dist_nonneg hr.le))) (norm_nonneg _)) _
  have hi := hm.mono' (f:=fun y => ‖weightedColumn (2*κ') r x u y‖^8)
    ((Lp.stronglyMeasurable _).norm.pow 8).aestronglyMeasurable (he.mono fun y hy => by
      rwa [Real.norm_of_nonneg (by positivity)])
  exact ⟨hi,(integral_mono_ae hi hm he).trans hc⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_radii (hw : A ≤ -w.1) (hA : 1 ≤ β*A)
    (hφ : 2*φ.radius ≤ Real.exp (Real.log A / 100)) (i : ℕ) :
    b.grid.scale i ≤ 1/2 ∧ Real.sqrt (s.grid.t ((level) i)) ≤ 2*b.grid.scale i ∧
       h.data.i.ε * φ.radius ≤ b.grid.scale i := by
  have hr : 0 < b.grid.scale i := Real.exp_pos _
  refine ⟨?_,?_,?_⟩
  · rw [Radii.FlatGrid.scale,← inv_eq_one_div,← inv_le_inv₀ (by positivity)
      (by positivity),inv_inv,← Real.exp_neg]
    exact le_trans (by linarith only [hA,(b.grid.interval i).2])
      (Real.add_one_le_exp _)
  · have hs := (s.flat_shot b.grid i).arc.1
    have hk := (s.flat_shot b.grid i).bound
    rw [Mesh.logPoint,min_eq_left hk] at hs
    have he := Real.exp_le_exp.mpr hs
    rw [Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))] at he
    exact he.trans (by change b.grid.scale i ≤ _; linarith only [hr])
  have hh : h.data.i.ε * φ.radius ≤ b.grid.scale 0 := by
    rw [Radii.FlatGrid.scale,b.grid.first,Radii.firstTime,
      Real.exp_log (b.grid.fit.pos (Nat.zero_le _))]
    rw [show h.data.i.ε = Real.exp (-(-w.1)) from record_scale h.pos w.2.1]
    refine le_trans ?_ (b.grid.fit.brackets (Nat.zero_le _)).1
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_assoc,mul_comm φ.radius]
    refine (mul_le_mul_of_nonneg_left hφ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp,b.grid.fit.time_zero]
    linarith only [hw]
  exact hh.trans (Real.exp_le_exp.mpr (b.grid.ordered (Nat.zero_le _)))

def SpinColumnsBound (i : ℕ) (κ C δ : ℝ) : Prop :=
  ∀ hi : i < endIndex,
    let r := b.grid.scale i
    let L := (c₁)*Real.log A/(b.grid.cells ⟨i,hi⟩:ℝ)
    let k := (level) i
    let P₀ := w.2.1.2.1*(V₁)
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ δ ∧
      ∀ᵐ z ∂ν₀, z ∉ S → z ∈ h.safe k ∧
        (∃ d : ℝ, 1 ≤ d ∧ (k:ℝ) ≤ d ∧ ThinPrefix s.grid (fun l => h.frozenMask l z) k (d+2) C) ∧
        h.EnergyBound (π₁) k P₀ z ∧ h.beamLedger ((last)+1) k z (κ/8) r P₀ (L/8) ∧
        ∀ x, ScaledEighth (column (b.front i) z
          (show 0 < (b.front i).S/16 by linarith only [(b.front i).positive]) x)
            x (4*κ) r (V₁)

def SpinColumns (i : ℕ) (κ C : ℝ) : Prop :=
  b.SpinColumnsBound i κ C (ε₁)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_gradient_bound {δ : ℝ} (hw : A ≤ -w.1) (hA : 1 ≤ β*A)
    (hφ : 2*φ.radius ≤ Real.exp (Real.log A / 100))
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C)
    (hY : 0 ≤ V₁)
    (hp : Room.columnAllowance q.setup (by positivity : 0 < κ/8) C (V₁) (V₁) ≤ (V₁)^3)
    (hsrc : b.SpinColumnsBound i κ C δ) :
    b.SpinGradientBound i w.2.1.2.1 (κ/16) ((V₁)^3) δ := by
  intro hi r L
  obtain ⟨S,hS,hμ,hz⟩ := hsrc hi
  refine ⟨S,hS,hμ,?_⟩
  filter_upwards [hz] with z hzc he
  obtain ⟨hs,⟨d,hd,hd',ha⟩,hE,hL,hcol⟩ := hzc he
  have hr : 0 < r := Real.exp_pos _
  have ht := (s.flat_shot b.grid i).bound
  have hk' : 0 < κ/8 := by positivity
  obtain ⟨hu,hs₀,hε⟩ := b.spin_radii hw hA hφ i
  have h₁ := h.package_ready ht hk' hr hε (mul_nonneg hg hY) hE hL
  have hs' : (b.front i).S = r^2 := by rw [b.front_time,two_mul,Real.exp_add]; exact (sq _).symm
  have h₂ := Room.dimension_fee q.setup hk' hr hu hs' hY hg hC (pow_nonneg hY 3) hp
  have h₃ := h.heated_gradient (π₁) ht hr hu hd hd' hC hs₀ ha hk'
    (mul_nonneg q.setup.nonneg (mul_nonneg hg hY))
    (fun x => (scale_eighth (hcol x) hr
      (show 4*(κ/8) ≤ 4*κ by linarith only [hk])).heat ht hr hs₀ (by positivity)) h₁ h₂
  rw [show L/8/2 = L/16 by ring] at h₃
  rw [show 2*(κ/16) = κ/8 by ring]
  exact ⟨hs,h₃⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_gradient_of_columns (hw : A ≤ -w.1) (hA : 1 ≤ β*A)
    (hφ : 2*φ.radius ≤ Real.exp (Real.log A / 100))
    (hk : 0 < κ) (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C)
    (hY : 0 ≤ V₁)
    (hp : Room.columnAllowance q.setup (by positivity : 0 < κ/8) C (V₁) (V₁) ≤ (V₁)^3)
    (hsrc : b.SpinColumns i κ C) :
    b.SpinGradient i w.2.1.2.1 (κ/16) ((V₁)^3) := by
  exact b.spin_gradient_bound hw hA hφ hk hg hC hY hp hsrc

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
