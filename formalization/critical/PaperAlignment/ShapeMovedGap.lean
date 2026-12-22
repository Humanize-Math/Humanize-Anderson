import PaperAlignment.ShapeMovedCell
import PaperAlignment.ShapeMovedClip
import PaperAlignment.ShapeMovedDouble
import Critical.AnnulusFreeRareReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedGapOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance movedGapSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedGapBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
private theorem twice_clipped_price {a V : ℝ}
    (hn : 64 ≤ N) (hh : 0 ≤ H) (hV : 0 ≤ V) (hv : V ≤ H)
    (_ha : 0 ≤ a) (hu : a ≤ N) :
    let B := 2*a*(V+Sensor.reserve N H/2)
    B*((N^256)⁻¹)^(1/(2:ℝ)-1/128) ≤ N^(-63:ℝ)*H := by
  intro B
  have hN : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hN
  have hr : Sensor.reserve N H ≤ H := by
    unfold Sensor.reserve
    rw [←Real.rpow_add hp]
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num : (1/5000:ℝ)+ -1/8 ≤ 0)
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ hh]
  have hb : B ≤ N^(2:ℝ)*H := by
    have hc : 0 ≤ Sensor.reserve N H := by unfold Sensor.reserve; positivity
    unfold B
    calc
      _ ≤ 2*N*(H+H/2) := by gcongr
      _ ≤ N^(2:ℝ)*H := by
        rw [Real.rpow_two]
        have h₁ := mul_le_mul_of_nonneg_right hn (mul_nonneg hp.le hh)
        linarith only [h₁,mul_nonneg hp.le hh]
  have hx : ((N^256)⁻¹)^(1/(2:ℝ)-1/128) = N^(-126:ℝ) := by
    rw [←Real.rpow_natCast (x:=N) 256,←Real.rpow_neg hp.le,←Real.rpow_mul hp.le]
    norm_num
  rw [hx]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ N^(-126:ℝ))).trans ?_
  rw [mul_right_comm,←Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) hh

private theorem terminal_tight_cost (hn : 64 ≤ N) (hh : 0 ≤ H) :
    3*(N^(-63:ℝ)*H)+((N^(-63:ℝ)*H+N^(-63:ℝ)*H)+(N^(-63:ℝ)*H+N^(-63:ℝ)*H)) ≤
      N^(-62:ℝ)*H := by
  have hN : 0 < N := by linarith
  rw [show (-62:ℝ) = 1+(-63:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one]
  have hu : 0 ≤ N^(-63:ℝ)*H := by positivity
  linarith only [hu,mul_le_mul_of_nonneg_right hn hu]

theorem near_projection (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : board.RowBudget) (hm : Payment board) (hs : board.SafeCost)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hq : Shortage N τ M)
    (ht : τ ≤ 1/100000000) (hlarge : 4*N^260 ≤ Real.exp N)
    (hp : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hw : TightPair board hj X t i (N^(-63:ℝ)*H))
    (hv : tight_test board hj X t i) (hD₀ : (d₀).rows.D j X ≤ H) :
    Bound ν₀ 2 (fun z => centeredMeasurement board hj X t i z -
      (-normalization A (rₓ) w.2.1.2.1 X) * Move.rowValue board hj X t i z) (N^(-62:ℝ)*H) := by
  let G := uncutRead board hj X t i
  let c := Shot.factor A (rₓ) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos _ _ _ _
  let Y := fullRead board hj X t i
  let b := motionRows board X (j+1) j
  let L := b.read (tile t i)
  let F := -L
  have hF : Measurable F :=
    (b.measured.comp (measurable_const.prodMk measurable_id)).neg
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hsmall : cellPrice N M ≤ N := by
    refine le_trans (b:=FreeSum.allowance N τ)
      (by linarith only [hq.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]) ?_
    unfold FreeSum.allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [ht] : τ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨D,hY,hD⟩ := fullRead_tight board hj t i hb hm hh hf hn hlarge hsmall
  have hD' := hD.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num : (-64:ℝ) ≤ -63)) hh')
  have hX := live_uncut board hj t i hm hs hh hf hn hh'
  let S := (stageRoom).safe (level (stage) N τ j)
  have hS : MeasurableSet S := (stageRoom).safe_meas ((stage).scheduled board.fit board.small hj.le).bound
  have hS' := (measureReal_mono (Set.compl_subset_compl.mpr (board.safe j hj))).trans hp
  have hi := row_direction_zero board hj.le X hb (board.cellProbe hj t i)
  have h₁ : Bound ν₀ 2 (fun z => centeredMeasurement board hj X t i z - G z)
      (3*(N^(-63:ℝ)*H)) := by
    refine Twin.projection_second (a:=-board.cellProbe hj t i (centeringShift board hj X))
      (board.localRead_le hj t i) hi.1 ?_ hS hS' hD' ?_
    · simpa only [fullRead,sub_eq_add_neg,centeredMeasurement] using hY
    refine Capped.major hw ?_
    filter_upwards [ae_restrict_mem (hS.prod hS)] with z hz
    unfold centeredMeasurement
    rw [row_direction_at board hj.le X z.1 hz.1,
      row_direction_at board hj.le X z.2 hz.2,←map_sub,sub_sub_sub_cancel_right]
  have hF' : F =ᵐ[ν₀] board.good.indicator (fun z => Shot.trim A (Y z/c)) := by
    filter_upwards [motionRows_eq board (k:=j+1) hj X (Nat.lt_succ_self j)] with z hz
    change -(b.read _ z) = _
    rw [show b.read (tile t i) z = _ from hz (tile t i)]
    by_cases hz' : z ∈ board.good
    · rw [Set.indicator_of_mem hz',Set.indicator_of_mem hz']
      simp only [Y,c,fullRead_good board hj X t i hz',opposite_read board hj X t i z,
        board.shapeFactor_eq X,neg_div]
      exact trim_opposite _ _
    rw [Set.indicator_of_not_mem hz',Set.indicator_of_not_mem hz',neg_zero]
  obtain ⟨U,hU,hτ,hu⟩ := hv
  have hclip := Shot.clipped_second hY board.measured hp
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans hD') hF hF' hc
      (hX.mono_measure (Measure.restrict_mono (board.safe j hj) le_rfl)) hU hτ
      (fun z hz => by rw [fullRead_good board hj X t i hz]; exact hu z hz)
  have hfi : Integrable F (ν₀) :=
    (integrable_const (Real.exp (10*A))).mono' hF.aestronglyMeasurable
      (.of_forall fun z => by simpa only [F,L,b,Pi.neg_apply,norm_neg,Real.norm_eq_abs] using
        (motionRows board X (j+1) j).bound (tile t i) z)
  have hwF : -Move.rowValue board hj X t i =ᵐ[ν₀] fun z => ((ν₀)[F|board.localRead hj t i]) z - ∫ b, F b ∂ν₀ := by
    filter_upwards [Move.row_conditional board hj X t i, condExp_neg (μ:=ν₀) L (board.localRead hj t i)] with z hz hz'
    change -(Move.rowValue board hj X t i z) = _
    rw [hz]
    change -(_-_) = ((ν₀)[-L|board.localRead hj t i]) z - ∫ b, -(L b) ∂ν₀
    rw [hz',Pi.neg_apply,integral_neg]
    abel
  have htight := twice_clipped_price hn hh' ((d₀).nonnegative X j hj.le).1 hD₀
    (show 0 ≤ cellPrice N M by unfold cellPrice; positivity) hsmall
  have h₂ : Bound ν₀ 2 (fun z => G z - c*(-Move.rowValue board hj X t i) z)
      ((N^(-63:ℝ)*H+N^(-63:ℝ)*H)+(N^(-63:ℝ)*H+N^(-63:ℝ)*H)) :=
    Twin.projected_clipping (board.localRead_le hj t i)
      (by decide : (2:ℕ) ≠ 0) hwF hi.1 hi.2 hfi
      (d:=board.cellProbe hj t i (centeringShift board hj X)) (hclip.mono (add_le_add htight le_rfl))
  have hs' := (h₁.add h₂ (by decide)).mono (terminal_tight_cost hn hh')
  simpa only [sub_add_sub_cancel,c,Pi.neg_apply,mul_neg,neg_mul,board.shapeFactor_eq X] using hs'

def TightReports (hj : j < endIndex) (X : Bloc) (H : ℝ) : Prop :=
          let S := (stageRoom).safe (level (stage) N τ j)
          ∀ (t : UnitTorus) (i : C₁) (p : PT), dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            Capped ((Twin.law (ν₀) (board.localRead_le hj t i)).restrict (S ×ˢ S)) 2 (fun z =>
              Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.1) p -
                Reading.report (board.site hj.le).positive (Move.current board hj.le hj.le X z.2) p)
              (N^(-64:ℝ)*H)


def gapSource (hj : j < endIndex) (X : Bloc) (v : View (ord) N τ)
    (t : UnitTorus) (i : C₁) (z : ℕ → Ω) :=
  (-normalization A (rₓ) w.2.1.2.1 X) * Move.rowValue board hj X t i z - v.raw t (Move.rowDirection board hj.le X z) i

structure GapTest (hj : j < endIndex) (X : Bloc) (v : View (ord) N τ)
    (t : UnitTorus) (H : ℝ) : Prop where
  background : DistantRows (OffBall.regions W) t (fun i z => v.raw t (board.rowBackground hj.le z) i)
    N (N^2) (Real.exp (-14*A))
  missing : ∀ i, Bound ν₀ 2 (fun z => centeredMeasurement board hj X t i z -
    v.raw t (Move.rowDirection board hj.le X z) i) (N^(-61:ℝ)*H)
  window : ∀ (h : ∀ s, (OffBall.regions W).info s ≤ (inferInstance : MeasurableSpace (ℕ → Ω))) (i j : C₁),
    N^12 < FreeSum.separation t i j →
    Bound (refreshed (OffBall.regions W) (tile t i) (tile t j) h) 2
      (fun z => gapSource board hj X v t i z.1 - gapSource board hj X v t i z.2)
      (Real.exp (-14*A)*H)

theorem tight_saved (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hq : Shortage N τ M) (hM : 1 ≤ M) (hh : 0 ≤ H)
    (hw : cellPrice N M ≤ N) (hs : TightReports board hj X H) :
    TightPair board hj X t i (N^(-63:ℝ)*H) := by
  have hp := zero_lt_one.trans_le hq.large
  have hc : cellPrice N M * (N^(-64:ℝ)*H) ≤ N^(-63:ℝ)*H := by
    refine le_trans (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ N^(-64:ℝ)*H)) ?_
    rw [←mul_assoc,show (-63:ℝ) = 1+(-64:ℝ) by norm_num,Real.rpow_add hp,Real.rpow_one]
  have he := tight_average board hj X t i (by positivity : 0 ≤ N^(-64:ℝ)*H)
    (one_le_mul_of_one_le_of_one_le hM hq.scale) (hs t i)
  exact Capped.mono he hc

theorem gap_budget (hj : j < endIndex) (t : UnitTorus) {v : View (ord) N τ} [NeZero (ord)]
    (hb : board.RowBudget) (hm : Payment board) (hs : board.SafeCost)
    (hh : Full board X 256 H (historyExponent m+52))
    (hf : ‖forward (rₓ) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hq : Shortage N τ M)
    (ht : τ ≤ 1/100000000) (hlarge : 4*N^260 ≤ Real.exp N)
    (hp : (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hM : 1 ≤ M) (hg : 1 ≤ g*(2*N))
    (hscale : RareVolume N) (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (hnear : TightReports board hj X H) (hD : (d₀).rows.D j X ≤ H)
    (hclip : ∀ i, tight_test board hj X t i)
    (hgap : GapTest board hj X v t H) :
    TwinBudget (OffBall.regions W) t (gapSource board hj X v t)
      (fun i z => v.raw t (board.rowBackground hj.le z) i) ((g*H/N^6)/4) := by
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hN := zero_lt_one.trans_le hq.large
  have hsmall : cellPrice N M ≤ N := by
    refine le_trans (b:=FreeSum.allowance N τ)
      (by linarith only [hq.cash,show 0 ≤ cellPrice N M by unfold cellPrice; positivity]) ?_
    unfold FreeSum.allowance
    exact (Real.rpow_le_rpow_of_exponent_le hq.large
      (by linarith only [ht] : τ/128 ≤ 1)).trans_eq (Real.rpow_one _)
  refine rare_budget hn board.fit.low hlarge hscale hord hH hg ⟨?_,hgap.window⟩ hgap.background
  intro i
  have h₁ := near_projection board hj t i hb hm hs hh hf hn hq ht hlarge hp
    (tight_saved board hj t i hq hM hH hsmall hnear) (hclip i) hD
  have h₂ := (hgap.missing i).sub h₁ (by decide)
  have he : N^(-61:ℝ)*H + N^(-62:ℝ)*H ≤ N^(-60:ℝ)*H := by
    have hu := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hq.large (by norm_num : (-62:ℝ) ≤ -61)) hH
    rw [show (-60:ℝ) = 1+(-61:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one]
    have h₁' : 0 ≤ N^(-61:ℝ)*H := by positivity
    linarith only [hu,h₁',mul_le_mul_of_nonneg_right hn h₁']
  simpa only [gapSource,sub_sub_sub_cancel_left] using h₂.mono he


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end