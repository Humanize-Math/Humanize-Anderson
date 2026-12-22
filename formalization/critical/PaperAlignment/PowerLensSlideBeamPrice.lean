import PaperAlignment.PowerLensSlideBeamSignal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slideBeamPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3900000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance slideBeamPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slideBeamPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

set_option Elab.async false
open Shot Even
variable {dP : ℝ}
theorem beam_extreme (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {π : ℝ} (h : Even.MomentBound ν₀ dP ((d.walk X (j+1) j).read (FreeSum.tile t i)) (π/Shot.factor A (r₀) w.2.1.2.1 X)) :
    FreeSum.RealOrder.Bill dP ν₀ (fun z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) (π+π) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  let b := scan (d.walk X (j+1)) N θ (j+1)
  have he := b.conditional_real_moment W ((h₀).channels (endLevel)) S (d.rowTag hj i) t
    h
  have hm : Measurable (d.rowValue hj X t i) :=
    ((a.realize W S).tested (d.rowTag hj i)).comp (measurable_const.prodMk measurable_id)
  have hh : FreeSum.RealOrder.Bill dP ν₀ (d.rowValue hj X t i) (π/Shot.factor A (r₀) w.2.1.2.1 X + π/Shot.factor A (r₀) w.2.1.2.1 X) :=
    ⟨he.pos,hm,he.upper⟩
  have hc : 0 < Shot.factor A (r₀) w.2.1.2.1 X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine (hh.scale (Shot.factor A (r₀) w.2.1.2.1 X)).mono ?_
  rw [abs_of_pos hc,← add_div,mul_div_cancel₀ _ hc.ne']

theorem beam_primitive (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {π : ℝ} (hy : FreeSum.RealOrder.Bill dP ν₀ (fun z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) π) :
    FreeSum.RealOrder.Bill dP ν₀ (fun z => ‖Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z‖) (Turn.stop*π) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  let u : FreeSum.Step (L₁) := fun _ => (false,⟨0,(d.grids (k:=j+1) hj).annulus⟩)
  let p := FreeSum.finalLink (lag) i u
  have hp : p ∈ S.active := by
    change p ∈ edges (lag) (L₁)
    rw [edges,Finset.mem_image]
    exact ⟨⟨Fin.last j,i,u⟩, Finset.mem_univ _,rfl⟩
  exact a.realPower_primitive_bound W S p hp t (c:=Shot.factor A (r₀) w.2.1.2.1 X) (B:=π) hy


theorem beam_envelope (hj : j < endIndex) [NeZero (ord)]
    (hD : 0 ≤ L) (hsig : ∀ p : PT, eLpNorm (d.sourceEntry hj X p) (RealOrder.order dP) ν₀ ≤ ENNReal.ofReal L)
    (hl : 1 ≤ Real.log N) (hc : Clearance N θ (c₁) (ord) (L₁))
    (hg : 0 < g) (hd : g/4 ≤ |d.rowDen hj|) (t : UnitTorus)
    (I : Finset (FreeSum.Cell (ord)))
    (hI : (I.card:ℝ) ≤ colours (FreeSum.depth N (c₁))^2) :
    FreeSum.RealOrder.Bill dP (ν₀) (localEnvelope (d.slice_order hj)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) * d.rowValue hj X t i z) (d.rowNoise hj t)
      (fun i z => (Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t i z) I (d.rowDen hj))
      (realPowerLog dP N M*((N^θ)⁻¹*(L)/g)) := by
  have ha := d.fit.positive
  have hp : (0:ℝ) < (ord) := by exact_mod_cast NeZero.pos _
  have hR : 0 ≤ L := hD
  have hP : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have hs₀ (i₁ : FreeSum.Cell ((ord))) : FreeSum.RealOrder.Bill dP ν₀
      (fun z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i₁ z)
      (4*cellPrice N M * L) := by
    refine (d.beam_extreme hj X t i₁ (d.beam_walk hj hD hsig _)).mono ?_
    exact le_of_eq (by ring)
  have hsys : 16*(M*Real.log N)/((ord):ℝ) ≤ ((c₁)*Real.log N/((ord):ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ hp.le
    have hlog := hl
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self M)
      (zero_le_one.trans hlog),mul_nonneg (abs_nonneg M) (zero_le_one.trans hlog),hlog]
  refine Response.realPower_envelope_price (r:=(OffBall.regions W).completed) (x:=t)
    (d.slice_order hj) hc hR ?_ hd hI hg ?_ ?_ (fun i₁ => d.beam_primitive hj X t i₁ (hs₀ i₁)) ?_
  · intro i₁ k
    exact hc.separation.trans
      (move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (d.slice_order hj) k (tile t i₁))
  · refine ⟨by positivity,⟨fun i₁ => (hs₀ i₁).meas, d.row_zero hj X t, ?_, ?_⟩,
      fun i₁ => measurable_const.mul (d.row_window hj X t i₁ hsys)⟩
    · exact fun i₁ => ⟨(hs₀ i₁).meas.aestronglyMeasurable,
        (hs₀ i₁).bound.trans_lt ENNReal.ofReal_lt_top⟩
    intro i₁
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs₀ i₁).bound).trans_eq
      (ENNReal.toReal_ofReal (hs₀ i₁).nn)
  · refine FreeSum.RealOrder.scalar_row W (endLevel) t ?_ le_rfl
    rw [← one_div,div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hp.le
    nlinarith only [hl,abs_nonneg M]
  intro i₁ _
  have hw := beams_radius (A:=A) (θ:=θ) (j:=j) (M:=M) hl
  exact ((d.primitive_inside hj X t i₁ (hw.trans
    (by linarith only [hc.width] : (((c₁)*Real.log N/((ord):ℝ)))/16 ≤
      ((c₁)*Real.log N/((ord):ℝ))))).const_smul
        (Shot.factor A (r₀) w.2.1.2.1 X)).norm.measurable
end Board
end Gauge
end Critical.Shield.Method.Vary
end
