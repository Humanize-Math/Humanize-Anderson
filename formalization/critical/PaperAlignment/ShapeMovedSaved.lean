import PaperAlignment.ShapeMovedClip
import Critical.AnnulusFreeSaved

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedSavedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedSavedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedSavedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Metric
private theorem lifted_saved_delta {α : Type} [MeasurableSpace α] {μ : Measure α}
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


private theorem cube_from_cells {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b r ℓ : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (x : UnitTorus) (F : PT → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hu : ∀ v ∈ Shot.cube r ℓ x, Bill ν (F v) b) :
    Capped ν 128 (fun z => (r^8)⁻¹ * ∫ v in Shot.cube r ℓ x, F v z)
      ((2*(|ℓ|+1))^4*b) := by
  let U := Shot.cube r ℓ x
  have hU : MeasurableSet U :=
    (measurableSet_lt (measurable_fst.dist (measurable_const (a:=x))) measurable_const).inter
      (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
  have ha := average_scaled (ν:=(volume : Measure PT)) (Y:=F)
    (B:=(volume : Measure PT).real U*b) hU hF
    (mul_nonneg measureReal_nonneg hb)
    (fun v hv => by simpa only [abs_of_nonneg measureReal_nonneg] using
      (hu v hv).scale ((volume : Measure PT).real U))
  have hg := (ha.scale (r^8)⁻¹).mono (b:=(2*(|ℓ|+1))^4*b) (by
    rw [abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Shot.cube_volume hr (ℓ) (x)) hb) (by positivity : 0 ≤ (r^8)⁻¹)).trans_eq ?_
    rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul])
  apply Bound.capped
  exact ⟨hg.nn,hg.meas.aestronglyMeasurable,by simpa only [Nat.cast_ofNat] using hg.bound⟩

/-- A bound for the actual kernel at every pair in a cell yields a bound
for the saved scalar observable on the same pair of tapes. -/
theorem saved_average (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    {b : ℝ} (hb : 0 ≤ b) (hm : 1 ≤ ℓ₀)
    (hs : let S := (stageRoom).safe (level (stage) N τ j)
          let ν := (Twin.law (ν₀) (board.localRead_le hj t i)).restrict (S ×ˢ S)
          ∀ p : PT, dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            Capped ν 128 (fun z =>
              Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.1) p -
                Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.2) p) b) :
    SavedPair board hj X t i ((2*(|ℓ₀|+1))^4*b) := by
  let S := (stageRoom).safe (level (stage) N τ j)
  let ν := (Twin.law (ν₀) (board.localRead_le hj t i)).restrict (S ×ˢ S)
  let Y := Move.current board hj.le hj.le X
  let U := Shot.cube (rad j) (ℓ₀) (tile t i)
  let σ := (stage).scheduled board.fit board.small hj.le
  let Z := fun z : (ℕ → Ω) × (ℕ → Ω) => Y z.1-Y z.2
  have hZ : AEStronglyMeasurable Z ν := lifted_saved_delta
    ((stageRoom).safe_meas σ.bound) (Twin.first _ _) (Twin.second _ _) (live_mem board hj.le hj.le X).aestronglyMeasurable
  let T := hZ.mk Z
  let F (v : PT) z := (σ.cubeEntry (stageRoom) (T z) v).re
  have hme (v : PT) : Measurable (F v) := by
    have hc : Continuous (fun V => (σ.cubeEntry (stageRoom) V v).re) := by
      unfold Shot.cubeEntry physicalHeatSmoothedKernel; fun_prop
    exact (hc.comp_stronglyMeasurable hZ.stronglyMeasurable_mk).measurable
  have hF : Measurable (Function.uncurry F) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ ?_
    · intro z
      exact Complex.continuous_re.comp (continuous_const.mul
        (continuous_physicalHeatSmoothedKernel (Shot.warm_pos (board.site hj.le).positive) (T z)))
    · exact hme
  have hr := board.fit.pos hj.le
  have hu : ∀ v ∈ U, Bill ν (F v) b := by
    intro v hv
    have hc : rad j ≤ (ℓ₀)*rad j := le_mul_of_one_le_left hr.le hm
    have hv₁ : dist v.1 (tile t i) < rad j / 2 := hv.1
    have hv₂ : dist v.2 (tile t i) ≤ (ℓ₀)*rad j + rad j/2 := by
      refine (dist_triangle v.2 v.1 _).trans (add_le_add ?_ hv₁.le)
      rw [dist_comm]; exact hv.2
    have he : Capped ν 128 (F v) b := by
      refine (hs v (by linarith only [hr,hv₁,hc]) (by linarith only [hr,hv₂,hc])).major ?_
      filter_upwards [hZ.ae_eq_mk] with z hz
      have hx : σ.cubeEntry (stageRoom) (T z) v =
          Reading.report (board.site hj.le).positive (Y z.1) v -
            Reading.report (board.site hj.le).positive (Y z.2) v := by
        change σ.cubeEntry (stageRoom) (hZ.mk Z z) v = _
        rw [← hz]
        change σ.cubeEntry (stageRoom) (Y z.1-Y z.2) v = σ.cubeEntry (stageRoom) (Y z.1) v -
          σ.cubeEntry (stageRoom) (Y z.2) v
        simp only [Shot.cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
          inner_sub_right,mul_sub]
      unfold F
      rw [hx,Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    have hf := hme v
    have hc' := (he.bound hf.aestronglyMeasurable).upper
    simp only [Nat.cast_ofNat] at hc'
    exact ⟨hb,hf,hc'⟩
  have hx := cube_from_cells hb hr (ℓ:=ℓ₀) (tile t i) F hF hu
  refine hx.major ?_
  filter_upwards [hZ.ae_eq_mk] with z hz
  change ‖board.cellProbe hj t i (Z z)‖ ≤ ‖board.cellProbe hj t i (hZ.mk Z z)‖
  rw [hz]

def SavedWindows (X : Bloc) (j : ℕ) (H : ℝ) : Prop :=
  ∀ hj : j < endIndex, ∀ t : UnitTorus, ∀ i : FreeSum.Cell (Tangent.Radii.order N A τ j),
    SavedPair board hj X t i (N^(-1/7:ℝ)*H)

private theorem cell_small (hshort : Shortage N τ M) :
    cellPrice N M ≤ FreeSum.allowance N τ := by
  linarith only [hshort.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]

theorem save_pairs (hj : j < endIndex) (X : Bloc) (ht : τ ≤ 1/100000000)
    (hshort : Shortage N τ M) (hM : 1 ≤ M) (hh : 0 ≤ H)
    (hs : 
          let S := (stageRoom).safe (level (stage) N τ j)
          ∀ (t : UnitTorus) (i : C₁) (p : PT), dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            Capped ((board.savedLaw hj t i).restrict (S ×ˢ S)) 128 (fun z =>
              Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.1) p -
                Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.2) p)
              (N^(-1/6:ℝ)*H)) : SavedWindows board X j H := by
  intro _ t i
  have hn := zero_lt_one.trans_le hshort.large
  have hc : cellPrice N M * (N^(-1/6:ℝ)*H) ≤ N^(-1/7:ℝ)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (cell_small hshort)
      (by positivity : 0 ≤ N^(-1/6:ℝ))).trans ?_) hh
    rw [FreeSum.allowance,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hshort.large (by linarith only [ht])
  have he := saved_average board hj X t i (by positivity : 0 ≤ N^(-1/6:ℝ)*H)
    (one_le_mul_of_one_le_of_one_le hM hshort.scale) (hs t i)
  exact Capped.mono he hc


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end