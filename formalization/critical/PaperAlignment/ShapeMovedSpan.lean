import PaperAlignment.ShapeMovedGap
import Critical.AnnulusFreeRareOutside

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedSpanOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedSpanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedSpanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Metric
local instance movedSpanVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

private theorem span_delta {α : Type} [MeasurableSpace α] {μ : Measure α}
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



theorem span_refresh (hj : j < endIndex) (hp : GreenSum.Room N τ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) {b : ℝ} (hb : 0 ≤ b)
    (U₀ : Set UnitTorus)
    (hs : let S := (stageRoom).safe (level (stage) N τ j)
          let ν := (Twin.law (ν₀) (OffBall.rawInfo W U₀).le).restrict (S ×ˢ S)
          ∀ p : PT, dist p.1 (tile t i) < rad j/2 →
            Capped ν 2 (fun z =>
              Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.1) p -
                Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.2) p) b) :
    let S := (stageRoom).safe (level (stage) N τ j)
    let L := board.spanForm hj hp t i
    Capped ((Twin.law (ν₀) (OffBall.rawInfo W U₀).le).restrict (S ×ˢ S)) 2 (fun z =>
      L (Move.rowDirection board hj.le X z.1) - L (Move.rowDirection board hj.le X z.2)) b := by
  intro S L
  let ν := (Twin.law (ν₀) (OffBall.rawInfo W U₀).le).restrict (S ×ˢ S)
  let Y := Move.current board hj.le hj.le X
  let U := View.stripe (rad j) (tile t i)
  let σ := (stage).scheduled board.fit board.small hj.le
  let Z := fun z : (ℕ → Ω) × (ℕ → Ω) => Y z.1-Y z.2
  have hZ : AEStronglyMeasurable Z ν := span_delta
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
  have hu : ∀ v ∈ U, Bound ν 2 (F v) b := by
    intro v hv
    have he : Capped ν 2 (F v) b := by
      refine (hs v hv.1).major ?_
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
    exact he.bound (hme v).aestronglyMeasurable

  have hU : MeasurableSet U := measurableSet_ball.prod MeasurableSet.univ
  have hg := second_scaled (ν:=π₀) (Y:=F) (B:=b) hU hF hb (by
    intro v hv
    refine ((hu v hv).scale ((π₀).real U)).mono ?_
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left hb ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one))
  refine hg.capped.major ?_
  have hS : MeasurableSet S := (stageRoom).safe_meas σ.bound
  filter_upwards [hZ.ae_eq_mk,ae_restrict_mem (hS.prod hS)] with z hz hm
  rw [row_direction_at board hj.le X _ hm.1,row_direction_at board hj.le X _ hm.2,← map_sub,
    sub_sub_sub_cancel_right]
  change ‖L (Z z)‖ ≤ ‖∫ p in U, F p z ∂π₀‖
  rw [hz,board.span_apply]
  exact le_rfl

theorem row_fixed (hj : j < endIndex) (X : Bloc) (t : UnitTorus) (i : C₁)
    {r R : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) (hr : r < R) :
    let a := (OffBall.rawInfo W (ball (tile t i) R)).le
    ∀ᵐ z ∂Twin.law (ν₀) a, Move.rowValue board hj X t i z.1 = Move.rowValue board hj X t i z.2 := by
  intro a
  let G := (motionRows board X (j+1) j).read (tile t i)
  let Y := (ν₀)[G|board.localRead hj t i]
  have hY : Measurable[board.localRead hj t i] Y := stronglyMeasurable_condExp.measurable
  have hu := (board.localRead_inside hj t i hw).trans ((OffBall.regions W).completed.mono
    (closedBall_subset_ball hr))
  have he := Twin.completed_same (r:=OffBall.regions W) (U:=ball (tile t i) R) a
    (hY.mono hu le_rfl)
  have hf := Move.row_conditional board hj X t i
  filter_upwards [he,(Twin.first (ν₀) a).quasiMeasurePreserving.ae hf,
    (Twin.second (ν₀) a).quasiMeasurePreserving.ae hf] with z hz h₁ h₂
  rw [h₁,h₂]
  exact congrArg (· - ∫ b, G b ∂ν₀) hz


theorem span_window (hj : j < endIndex) (hp : GreenSum.Room N τ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁)
    {r R : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) (hr : r < R)
    (hb : board.RowBudget) (hm : Payment board)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hc : cellPrice N M ≤ N)
    (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (hμ : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hs : let S := (stageRoom).safe (level (stage) N τ j)
          let a := (OffBall.rawInfo W (closedBall (tile t i) r)).le
          let ν := (Twin.law (ν₀) a).restrict (S ×ˢ S)
          ∀ p : PT, dist p.1 (tile t i) < rad j/2 →
            Capped ν 2 (fun z =>
              Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.1) p -
                Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.2) p) (Real.exp (-31*A)*H)) :
    let a := (OffBall.rawInfo W (ball (tile t i) R)).le
    let V := gapSource board hj X (board.exactView hj hp) t i
    Bound (Twin.law (ν₀) a) 2 (fun z => V z.1 - V z.2) (Real.exp (-14*A)*H) := by
  intro a V
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hA := hn.trans board.fit.low
  let L := board.spanForm hj hp t i
  have hi := row_direction_zero board hj.le X hb L
  obtain ⟨D,hY,hD⟩ := point_price board hj L (board.span_size hj hp t i) hb hm hh hf hn hc
  have he := span_refresh board hj hp t i (by positivity : 0 ≤ Real.exp (-31*A)*H)
    (closedBall (tile t i) r) hs
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (board.safe j hj))).trans hμ
  have hz := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  have hu := (OffBall.regions W).mono (closedBall_subset_ball (x:=tile t i) hr)
  have ht := Twin.projected_change hu a hi.1 hY hz hw'
    (outer_charge hA (by linarith only [hn]) hh' hD) he
  have hx := (ht.scale (-((ord:ℝ)^8))).mono (outer_scale hA hh' hord)
  let F z := L (Move.rowDirection board hj.le X z)
  have hk (z) : (ord:ℝ)^8*F z = (board.exactView hj hp).raw t (Move.rowDirection board hj.le X z) i := by
    unfold F L
    rw [spanForm,ContinuousLinearMap.smul_apply,smul_eq_mul,View.rawForm_apply,
      ←mul_assoc, ←mul_pow]
    have h₀' : (0:ℝ) < ord := by
      letI := board.slice_pos hj
      exact_mod_cast NeZero.pos (ord)
    rw [←inv_order hj,mul_inv_cancel₀ h₀'.ne',one_pow,one_mul]
  have hV : (fun z : (ℕ → Ω) × (ℕ → Ω) => -((ord:ℝ)^8) * (F z.1-F z.2)) =ᵐ[Twin.law (ν₀) a]
      fun z => V z.1 - V z.2 := by
    filter_upwards [row_fixed board hj X t i hw hr] with z h
    unfold V gapSource
    rw [h,sub_sub_sub_cancel_left,neg_mul,mul_sub,hk,hk,neg_sub]
  exact ⟨hx.pos,hx.measured.congr hV,(eLpNorm_congr_ae hV.symm).trans_le hx.upper⟩


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end