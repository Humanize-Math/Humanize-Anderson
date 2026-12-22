import PaperAlignment.ShapeMovedOrthogonal
import PaperAlignment.ShapeMovedProjected
import PaperAlignment.ShapeMovedTight
import Critical.AnnulusFreePointPractice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedCellOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedCellSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedCellBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
open scoped ProbabilityTheory
def NearReports (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
          let S := (stageRoom).safe (level (stage) N τ j)
          ∀ (t : UnitTorus) (i : C₁) (p : PT), dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            Capped ((Twin.law (ν₀) (board.localRead_le hj t i)).restrict (S ×ˢ S)) 128 (fun z =>
              Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.1) p -
                Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.2) p)
              (N^(-1/6:ℝ)*H)

theorem ordinary_near (hj : j < endIndex) (t : UnitTorus) (i : C₁) (p : PT)
    (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ cellPrice N M * ‖Reading.report (board.site hj.le).positive T p‖)
    (ht : τ ≤ 1/100000000) (hq : Shortage N τ M) (hh : 0 ≤ H)
    (hr : NearReports board hj X H)
    (h₁ : dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j))
    (h₂ : dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j)) :
    let S := (stageRoom).safe (level (stage) N τ j)
    Capped ((Twin.law (ν₀) (board.localRead_le hj t i)).restrict (S ×ˢ S)) 128 (fun z =>
      L (Move.rowDirection board hj.le X z.1) - L (Move.rowDirection board hj.le X z.2)) (N^(-1/7:ℝ)*H) := by
  intro S
  let V := Move.current board hj.le hj.le X
  have hn := zero_lt_one.trans_le hq.large
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have hS : MeasurableSet S := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  suffices hh' : Capped ((Twin.law (ν₀) (board.localRead_le hj t i)).restrict (S ×ˢ S)) 128
      (fun z => L (V z.1 - V z.2)) (N^(-1/7:ℝ)*H) by
    refine hh'.major ?_
    filter_upwards [ae_restrict_mem (hS.prod hS)] with z hz
    rw [row_direction_at board hj.le X _ hz.1,row_direction_at board hj.le X _ hz.2,
      ← map_sub,sub_sub_sub_cancel_right]
  have hcash : cellPrice N M ≤ FreeSum.allowance N τ := by linarith only [hq.cash,hc]
  have hprice : cellPrice N M * (N^(-1/6:ℝ)*H) ≤ N^(-1/7:ℝ)*H := by
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hcash
      (by positivity : 0 ≤ N^(-1/6:ℝ))).trans ?_) hh
    rw [FreeSum.allowance,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hq.large (by linarith only [ht])
  refine ((hr t i p h₁ h₂).weighted hc ?_).mono hprice
  refine .of_forall fun z => (hL _).trans_eq ?_
  have he : Reading.report (board.site hj.le).positive (V z.1 - V z.2) p =
      Reading.report (board.site hj.le).positive (V z.1) p -
      Reading.report (board.site hj.le).positive (V z.2) p := by
    simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right,mul_sub]
  rw [he]

theorem point_extent (hj : j < endIndex) (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(board.site hj.le).S*‖T‖)
    (hb : board.RowBudget) {c : ℝ} (hh : Full board X 256 H c)
    (hz : kineticCost (stage)*‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (c*A)*H) :
    Bound ν₀ 256 (fun z => L (Move.rowDirection board hj.le X z) + L (seedEntry board hj.le X))
      (9*(Shot.readingCost (ℓ₀)*(4/β^2))*(Real.exp (c*A)*H)) := by
  let Y := Real.exp (c*A)*H
  let a := board.site hj.le
  let D := 4/β^2 / a.S
  let p := (stage).scheduled board.fit board.small hj.le
  let Z := fun z => physicalMap p (stageRoom) (rₓ) z X
  let F := Move.current board hj.le hj.le X
  let G := (stageRoom).safe (level (stage) N τ j)
  have hy : 0 ≤ Y := (norm_nonneg _).trans hh.1
  have ha := a.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hw := hh.2.1 _ p.bound
  have hF : Capped ν₀ 256 F (D*(3*Y)) :=
    (current_256 board hj.le hj.le X hw (hh.2.2 hj.le _ p.bound)).mono
      (mul_le_mul_of_nonneg_left (by change _ + (Y+Y) ≤ _; unfold Y; linarith only [hz]) hd)
  have hZ : Capped ν₀ 256 (Gᶜ.indicator Z) (D*(3*Y)) := by
    refine ((forward_256 board hj.le X hw).mono (mul_le_mul_of_nonneg_left ?_ hd)).major ?_
    · change _ + Y ≤ _
      unfold Y at hy ⊢
      linarith only [hy,hz]
    refine .of_forall fun z => ?_
    change ‖Gᶜ.indicator Z z‖ ≤ ‖Z z‖
    by_cases hz' : z ∈ Gᶜ
    · rw [Set.indicator_of_mem hz']
    rw [Set.indicator_of_not_mem hz',norm_zero]
    exact norm_nonneg _
  have hX := hF.sub hZ (by decide)
  have hr := Shot.readingCost_pos (ℓ₀)
  have hme : AEStronglyMeasurable (fun z => L (Move.rowDirection board hj.le X z) + L (seedEntry board hj.le X)) (ν₀) :=
    (row_direction_zero board hj.le X hb L).1.1.add aestronglyMeasurable_const
  refine ((hX.weighted (mul_nonneg hr ha.le) ?_).bound hme).mono ?_
  · refine .of_forall fun z => ?_
    have he : Move.rowDirection board hj.le X z + seedEntry board hj.le X =
        F z - Gᶜ.indicator Z z := by
      let U := rowArm a z (-fedValue board hj.le X (level (stage) N τ j) z)
      have hf : F z = Z z + U := current_resolved board hj.le X z
      rw [hf]
      change (G.indicator Z z - seedEntry board hj.le X + U) + seedEntry board hj.le X = _
      by_cases hg : z ∈ G
      · rw [Set.indicator_of_mem hg,Set.indicator_of_not_mem (show z ∉ Gᶜ from fun h => h hg)]
        abel
      rw [Set.indicator_of_not_mem hg,Set.indicator_of_mem (show z ∈ Gᶜ from hg)]
      abel
    rw [← map_add,he]
    exact hL _
  have he : a.S * D = 4/β^2 := mul_div_cancel₀ _ ha.ne'
  have hD₁ : 0 ≤ Shot.readingCost (ℓ₀)*(a.S*D)*Y := by positivity
  change _ ≤ 9 * (_ * (4/β^2)) * Y
  rw [←he]
  linarith only [hD₁]

theorem point_price (hj : j < endIndex) (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(board.site hj.le).S*‖T‖)
    (hb : board.RowBudget) (hm : Payment board)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hw : (2*(|M * Real.log N| + 1))^4 ≤ N) :
    ∃ D : ℝ, Bound ν₀ 256 (fun z => L (Move.rowDirection board hj.le X z) + L (seedEntry board hj.le X)) D ∧
      (D+D)*Real.exp (-((historyExponent m+62)*A)) ≤ N^(-1/6:ℝ)*H := by
  have hp := (stage).pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost (stage) ≤ Real.exp ((historyExponent m + 11)*A) :=
    hm.first
  have hz : kineticCost (stage)*‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hy
  refine ⟨_,point_extent board hj L hL hb hh hz,tail_integral_exponent hn board.fit.low
    (mul_nonneg (Shot.readingCost_pos _) (by positivity)) ?_ hy⟩
  have hm' : (2*(|M * Real.log N| + 1))^4 ≤ Real.exp A :=
    by linarith only [hw,board.fit.low,Real.add_one_le_exp A]
  rw [Shot.readingCost,mul_right_comm]
  exact mul_le_mul hm.report hm' (by positivity) (Real.exp_pos _).le

theorem point_clamp (hj : j < endIndex) (t : UnitTorus) (i : C₁) (p : PT)
    (L : Op →L[ℝ] ℝ)
    (hL : ∀ T, ‖L T‖ ≤ cellPrice N M * ‖Reading.report (board.site hj.le).positive T p‖)
    (hL' : ∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(board.site hj.le).S*‖T‖)
    (ht : τ ≤ 1/100000000) (hq : Shortage N τ M) (hh : 0 ≤ H)
    (hr : NearReports board hj X H)
    (h₁ : dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j))
    (h₂ : dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j))
    (hb : board.RowBudget) (hm : Payment board)
    (hhi : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N)
    (hp : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A))) :
    let F := fun z => L (Move.rowDirection board hj.le X z)
    let G := (ν₀)[F | board.localRead hj t i]
    Bound ν₀ 128 G (2*(cellPrice N M * (d₀).rows.D j X + N^(-1/7:ℝ)*H)) ∧
      Bound ν₀ 128 (fun z => F z - G z) (3*(N^(-1/7:ℝ)*H)) := by
  intro F G
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have hw : cellPrice N M ≤ N := by
    refine le_trans (b:=FreeSum.allowance N τ) (by linarith only [hq.cash,hc]) ?_
    unfold FreeSum.allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [ht] : τ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  let S := (stageRoom).safe (level (stage) N τ j)
  have hz : MeasurableSet S := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (board.safe j hj))).trans hp
  obtain ⟨D,hY,hD⟩ := point_price board hj L hL' hb hm hhi hf hn hw
  have hD' := hD.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num : (-1/6:ℝ) ≤ -1/7)) hh)
  have hi := row_direction_zero board hj.le X hb L
  refine Twin.conditional_row (board.localRead_le hj t i) hi.1 hi.2 hY hz hw' hD' ?_
    (ordinary_near board hj t i p L hL ht hq hh hr h₁ h₂)
  refine (board.shapeEntry hj.le X p).capped.weighted hc ?_
  filter_upwards [ae_restrict_mem hz] with z h
  unfold F
  rw [row_direction_at board hj.le X z h,map_sub,sub_add_cancel]
  exact hL _

private theorem field_transfer (hj : j < endIndex) (hr : Regime C N τ)
    (X : Bloc) (hshift : Move.projectedShift board hj.le X = 0)
    (L : Op →L[ℝ] ℝ) (G : (ℕ → Ω) → ℝ) (hg : Measurable G)
    {r : ℝ} (hh : Bound ν₀ 128 (fun z => L (Move.rowDirection board hj.le X z) - G z) r) :
    Bill (board.pointLaw (j+1)) (fun z => L (Move.readRoot board hj.le X z) - G z) r := by
  have ha := hh.mono_measure (Measure.restrict_le_self (s:=(stageRoom).safe (level (stage) N τ (j+1))))
  have he := ha.upper
  simp only [Nat.cast_ofNat] at he
  refine ⟨hh.pos,(L.continuous.measurable.comp (readRoot_strong board hj.le X).measurable).sub hg,
    le_trans ?_ he⟩
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem ((stageRoom).safe_meas
    ((stage).scheduled board.fit board.small (show j+1 ≤ endIndex from hj)).bound),read_next board hj hr X] with z hz hy
  have hz' := Shot.later_safe (stageRoom) (board.level_le hj (Nat.le_succ j) hr) hz
  have heq : seedEntry board hj.le X = Reading.projected (seedEntry board hj.le X) := sub_eq_zero.mp hshift
  have hz₀ := row_state board hj.le X z
  rw [hy,hz₀,row_direction_at board hj.le X z hz',← heq]

theorem point_fields [NeZero (ord)] (hj : j < endIndex)
    (hp : GreenSum.Room N τ (GreenSum.roomCost β))
    (hr : Regime C N τ) (hmv : MovingProbes m)
    (hn : 64 ≤ N) (hh : 0 ≤ H) (hM : 1 ≤ M)
    (ht : τ ≤ 1/100000000) (hq : Shortage N τ M) (hQ : 4096 ≤ FreeSum.allowance N τ)
    (hb : board.RowBudget) (hm : Payment board)
    (hhi : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (he : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hs : NearReports board hj X H)
    (hu : (board.exactView hj hp).envelope ≤ 8*N^(1/1000:ℝ)) (t : UnitTorus) :
    let v := board.exactView hj hp
    Fields (OffBall.regions W) t (256*(1+|M|)*Real.log N/(ord:ℝ))
      (FreeSum.allowance N τ*((d₀).rows.D j X + Sensor.reserve N H/2)/8)
      ((stageRoom).safe (level (stage) N τ (j+1))) v (ℓ₀)
      ((Sensor.reserve N H/2)/(2+4*v.envelope)) (Move.readRoot board hj.le X) := by
  intro v p hp'
  have hold : v.old = (1/(ord:ℝ))^2 := by
    change (board.site hj.le).S = _
    rw [board.site_time,one_div,inv_order hj]
  let L (i : C₁) := v.pointForm (ℓ₀) t i p
  let F (i : C₁) := fun z => L i (Move.rowDirection board hj.le X z)
  let G (i : C₁) := (ν₀)[F i | board.localRead hj t i]
  let b := N^(-1/7:ℝ)*H
  let D := (d₀).rows.D j X
  have hb₁ : 0 ≤ b := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hq.large) _) hh
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have hd : 0 ≤ D := ((d₀).nonnegative X j hj.le).1
  have hB := point_room hq hQ hd hh
  have hG (i) : Measurable[board.localRead hj t i] (G i) := stronglyMeasurable_condExp.measurable
  have hG' (i) : Measurable (G i) := (hG i).mono (board.localRead_le hj t i) le_rfl
  have hi (i : C₁) : Bound ν₀ 128 (G i) (2*(cellPrice N M*D+b)) ∧
      Bound ν₀ 128 (fun z => F i z - G i z) (3*b) := by
    have hpt := View.point_near (n:=ord)
      (by exact_mod_cast NeZero.pos (ord)) (one_le_mul_of_one_le_of_one_le hM hq.scale)
      t i p hp'
    rw [one_div,inv_order hj] at hpt
    refine point_clamp board hj t i (View.baseAt t i p) (L i) ?_ ?_ ht hq hh hs
      hpt.1 hpt.2 hb hm hhi hf hn he
    · exact v.point_report hold (ℓ₀) t i p
    · exact v.point_size hold (ℓ₀) t i p
  refine ⟨G,⟨(by positivity : 0 ≤ 2*(cellPrice N M*D+b)).trans hB,
    ⟨hG',?_,?_,?_⟩,?_⟩,?_⟩
  · intro i
    exact (integral_condExp (board.localRead_le hj t i)).trans
      (row_direction_zero board hj.le X hb (L i)).2
  · intro i
    simpa only [Nat.cast_ofNat] using (hi i).1.mem
  · intro i
    refine le_trans ?_ hB
    simpa only [cost,Nat.cast_ofNat] using ENNReal.toReal_le_of_le_ofReal (hi i).1.pos (hi i).1.upper
  · intro i
    refine (hG i).mono (board.localRead_inside hj t i ?_) le_rfl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlog := zero_le_one.trans hq.scale
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hM,le_abs_self M]) hlog
  · intro i
    exact (field_transfer board hj hr X (projectedShift_eq board hmv hj.le X) (L i) (G i) (hG' i)
      (hi i).2).mono (point_receiver hn hh ht hQ v.envelope_nn hu)


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end