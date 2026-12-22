import PaperAlignment.ShapeDriftRows
import PaperAlignment.ShapeMovedReal
import PaperAlignment.ShapeMovedView
import PaperAlignment.ShapeMovedDepth
import Critical.TransitArcGreenAverage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instDriftAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)
local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)
open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
variable {σ g H M R : ℝ} {X : Bloc}
open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X
open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds
variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual
open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)
namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance instDriftAverageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance instDriftAverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum
open Metric


local instance instDriftJointAverage :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

omit [Nonempty Ω] [StandardBorelSpace Ω] in
private theorem real_row {U T : Op} (h : PreservesReal (U+T)) (h' : PreservesReal U) :
    PreservesReal T := by
  intro f
  have hh := h f
  rw [ContinuousLinearMap.add_apply,map_add,h' f,ContinuousLinearMap.add_apply] at hh
  exact add_left_cancel hh

omit [Nonempty Ω] [StandardBorelSpace Ω] in
private theorem real_green {n : ℕ} (v : View n N τ)
    (hv : v.old = (1/(n:ℝ))^2) {t : ℝ} (ht : 0 < t) (he : v.old = t)
    (p : PT) (T : Op) (hT : PreservesReal T) :
    (v.greenForm p T : ℂ) = Reading.report ht T p := by
  subst t
  have hf : ((v.kernel T p).re:ℂ) = v.kernel T p :=
    physicalHeatSmoothedKernel_real_of_conjugation _ T hT p.1 p.2
  rw [View.greenForm_apply,Complex.ofReal_mul,hf,Reading.report,
    show v.old^3 = (1/(n:ℝ))^6 by rw [hv];ring]
  rfl


theorem drift_integral (hj : j < endIndex) (hr : Regime C N τ) (X : Bloc)
    {v : View (ord) N τ} (hv : v.old = (board.site hj.le).S) (p : PT) :
    ∀ᵐ z ∂μ₀, driftReport board hj X p z - (d₀).sample j X p z =
      ((∫ t, v.greenForm p (board.rowTest hj.le z (stepDirection board hj X z t)) : ℝ) : ℂ) := by
  have hold : v.old = (1/(ord:ℝ))^2 := by rw [hv,board.site_time,one_div,inv_order hj]
  rw [law_next board hj]
  filter_upwards [row_real board hj hr X,ae_restrict_of_ae (current_integral board hj X),
    ae_restrict_of_ae (direction_integrable board hj X)] with z hz hi he
  let V := ∫ t, stepDirection board hj X z t
  have hh := hz 0
  rw [map_zero,add_zero] at hh
  have hT := real_row (hz V) hh
  have hh' : board.rowTest hj.le z V =
      physicalRow board (oldValue board) j X z - physicalRow board (upperValue board) j X z := by
    rw [(board.rowTest hj.le z).integral_comp_comm he] at hi
    unfold remainingKernel rowRoot at hi
    change _ = _ + board.rowTest hj.le z V at hi
    have hz' := eq_sub_of_add_eq' hi.symm
    rw [hz']
    abel
  have hu : (∫ t, v.greenForm p (board.rowTest hj.le z (stepDirection board hj X z t))) =
      v.greenForm p (board.rowTest hj.le z V) :=
    ((v.greenForm p).comp (board.rowTest hj.le z)).integral_comp_comm he
  change Reading.report (site j).positive (physicalRow board (oldValue board) j X z) p -
      Reading.report (site j).positive (physicalRow board (upperValue board) j X z) p = _
  rw [hu,real_green v hold _ hv _ _ hT,hh',Reading.report_sub,moved_site board hj.le]

theorem drift_average [NeZero (ord)] (hj : j < endIndex) (hr : Regime C N τ)
    {v : View (ord) N τ} (hv : v.old = (board.site hj.le).S) (p : PT) (hH : 0 ≤ H)
    (hy : ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ i : C₁, dist p.1 (tile t i) < (1/(ord:ℝ))/2 →
      Bound (ν₀) 128 (fun z => v.greenForm p (board.rowTest hj.le z (stepDirection board hj X z t))) H) :
    Bound (μ₀) 128 (driftReport board hj X p) ((d₀).rows.D j X + H) := by
  let L := v.greenForm p
  let F := fun t z => L (board.rowTest hj.le z (stepDirection board hj X z t))
  have hs := direction_meas board hj X
  have hm : Measurable (Function.uncurry F) := by
    have hu : StronglyMeasurable (fun u : UnitTorus × (ℕ → Ω) =>
        board.rowTest hj.le u.2 (stepDirection board hj X u.2 u.1)) :=
      (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
        (((board.rowTest_regular hj.le).1.comp_measurable measurable_snd).prodMk hs)
    exact (L.continuous.comp_stronglyMeasurable hu).measurable
  have ha : ∀ᵐ t ∂(volume : Measure UnitTorus), eLpNorm (F t) 128 (ν₀) ≤ ENNReal.ofReal H := by
    filter_upwards [cells_at (n:=ord) p.1,hy] with t ht hy'
    obtain ⟨i,hi⟩ := ht
    simpa only [Nat.cast_ofNat] using (hy' i hi).upper
  have hh := average_bill_ae hm hH ha
  have he : Bound (ν₀) 128 (fun z => ∫ t, F t z) H :=
    ⟨hh.nn,hh.meas.aestronglyMeasurable,by simpa only [Nat.cast_ofNat] using hh.bound⟩
  let Z := (d₀).sample j X p
  have hz : Bound (μ₀) 128 Z ((d₀).rows.D j X) := by
    refine Bound.mono_measure ?_ (physical_law_le board hj hr)
    refine ⟨((d₀).nonnegative X j hj.le).1, physical_sample_meas board hj.le X p,?_⟩
    change eLpNorm Z ((128:ℕ):ℝ≥0∞) _ ≤ ENNReal.ofReal ((d₀).depth j X).toReal
    rw [Nat.cast_ofNat,ENNReal.ofReal_toReal (old_depth board hj.le X)]
    exact le_iSup (fun t => eLpNorm ((d₀).sample j X t) 128 ((d₀).law j)) p
  have ht : Capped (μ₀) 128 (driftReport board hj X p - Z) H := by
    refine ⟨_,(he.mono_measure ((d₀).le (j+1))).norm,?_⟩
    filter_upwards [drift_integral board hj hr X hv p] with z h
    change ‖driftReport board hj X p z - (d₀).sample j X p z‖ ≤ _
    rw [h,Complex.norm_real]
  have h' : Bound (μ₀) 128 (Z + (driftReport board hj X p - Z)) ((d₀).rows.D j X + H) := hz.add (ht.bound ((driftReport_meas board hj hr X p).sub hz.measured)) (by decide)
  rwa [add_comm Z,sub_add_cancel] at h'

end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end
