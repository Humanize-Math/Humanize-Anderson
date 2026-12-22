import Critical.AnnulusFreeRareSpan

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareOutsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareOutsideSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareOutsideBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareOutsideVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

theorem outer_charge {D : ℝ} (hA : 64 ≤ A) (hn : 1 ≤ N) (hh : 0 ≤ H)
    (hd : (D+D)*Real.exp (-((historyExponent m+62)*A)) ≤ N^(-1/6:ℝ)*H) :
    (D+D)*Real.exp (-127*((historyExponent m+62)*A)) ≤ Real.exp (-31*A)*H := by
  have ha := mul_nonneg (historyExponent_nonneg m) (show 0 ≤ A by linarith)
  have he : N^(-1/6:ℝ)*H ≤ H := mul_le_of_le_one_left hh
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  rw [show -127*((historyExponent m+62)*A) =
    -((historyExponent m+62)*A) + -126*((historyExponent m+62)*A) by ring,Real.exp_add,
    ← mul_assoc, mul_comm _ H]
  exact mul_le_mul (hd.trans he)
    (Real.exp_le_exp.mpr (by linarith only [ha,hA])) (Real.exp_pos _).le hh

theorem outer_scale {n : ℕ} (hA : 64 ≤ A) (hh : 0 ≤ H) (ho : (n:ℝ) ≤ Real.exp (2*A)) :
    ‖-((n:ℝ)^8)‖ * (6*(Real.exp (-31*A)*H)) ≤ Real.exp (-14*A)*H := by
  have h₆ : 6 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
  rw [norm_neg,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (2*A)^8 * (Real.exp A*(Real.exp (-31*A)*H)) := by gcongr
    _ = _ := by rw [←Real.exp_nat_mul,←mul_assoc,←mul_assoc,← Real.exp_add,←Real.exp_add]
                norm_num
                ring_nf
                simp

open scoped ProbabilityTheory
theorem row_fixed (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {r R : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) (hr : r < R) :
    let a := (OffBall.rawInfo W (ball (tile t i) R)).le
    ∀ᵐ z ∂Twin.law (ν₀) a, d.rowValue hj X t i z.1 = d.rowValue hj X t i z.2 := by
  intro a
  let G := (d.walk X (j+1) j).read (tile t i)
  let Y := (ν₀)[G|d.localRead hj t i]
  have hY : Measurable[d.localRead hj t i] Y := stronglyMeasurable_condExp.measurable
  have hu := (d.localRead_inside hj t i hw).trans ((OffBall.regions W).completed.mono
    (closedBall_subset_ball hr))
  have he := Twin.completed_same (r:=OffBall.regions W) (U:=ball (tile t i) R) a
    (hY.mono hu le_rfl)
  have hf := d.row_conditional hj X t i
  filter_upwards [he,(Twin.first (ν₀) a).quasiMeasurePreserving.ae hf,
    (Twin.second (ν₀) a).quasiMeasurePreserving.ae hf] with z hz h₁ h₂
  rw [h₁,h₂]
  exact congrArg (· - ∫ b, G b ∂ν₀) hz


theorem span_window (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁)
    {r R : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) (hr : r < R)
    (hb : d.RowBudget) (hm : d.Retention)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hc : cellPrice N M ≤ N)
    (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (hμ : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hs : let S := (h₀).safe (level s N θ j)
          let a := (OffBall.rawInfo W (closedBall (tile t i) r)).le
          let ν := (Twin.law (ν₀) a).restrict (S ×ˢ S)
          ∀ p : PT, dist p.1 (tile t i) < rad j/2 →
            Capped ν 2 (fun z =>
              Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.1) p -
                Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.2) p) (Real.exp (-31*A)*H)) :
    let a := (OffBall.rawInfo W (ball (tile t i) R)).le
    let V := d.gapSource hj X (d.exactView hj hp) t i
    Bound (Twin.law (ν₀) a) 2 (fun z => V z.1 - V z.2) (Real.exp (-14*A)*H) := by
  intro a V
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hA := hn.trans d.fit.low
  let L := d.spanForm hj hp t i
  have hi := d.row_direction_zero hj.le X hb L
  obtain ⟨D,hY,hD⟩ := d.point_price hj L (d.span_size hj hp t i) hb hm hh hf hn hc
  have he := d.span_refresh hj hp t i (by positivity : 0 ≤ Real.exp (-31*A)*H)
    (closedBall (tile t i) r) hs
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (d.safe j hj))).trans hμ
  have hz := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  have hu := (OffBall.regions W).mono (closedBall_subset_ball (x:=tile t i) hr)
  have ht := Twin.projected_change hu a hi.1 hY hz hw'
    (outer_charge hA (by linarith only [hn]) hh' hD) he
  have hx := (ht.scale (-((ord:ℝ)^8))).mono (outer_scale hA hh' hord)
  let F z := L (d.rowDirection hj.le X z)
  have hk (z) : (ord:ℝ)^8*F z = (d.exactView hj hp).raw t (d.rowDirection hj.le X z) i := by
    unfold F L
    rw [spanForm,ContinuousLinearMap.smul_apply,smul_eq_mul,View.rawForm_apply,
      ←mul_assoc, ←mul_pow]
    have h₀' : (0:ℝ) < ord := by
      letI := d.slice_pos hj
      exact_mod_cast NeZero.pos (ord)
    rw [←inv_order hj,mul_inv_cancel₀ h₀'.ne',one_pow,one_mul]
  have hV : (fun z : (ℕ → Ω) × (ℕ → Ω) => -((ord:ℝ)^8) * (F z.1-F z.2)) =ᵐ[Twin.law (ν₀) a]
      fun z => V z.1 - V z.2 := by
    filter_upwards [d.row_fixed hj X t i hw hr] with z h
    unfold V gapSource
    rw [h,sub_sub_sub_cancel_left,neg_mul,mul_sub,hk,hk,neg_sub]
  exact ⟨hx.pos,hx.measured.congr hV,(eLpNorm_congr_ae hV.symm).trans_le hx.upper⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
