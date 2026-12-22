import Critical.AnnulusFreeRareBelt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareBuckleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusRareBuckleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareBuckleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareBuckleVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


private theorem centered_fee {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private theorem belt_cost {n : ℕ} (hn : 64 ≤ N) (ha : N ≤ A) (ha' : A ≤ 2*N)
    (hp : 4*N^260 ≤ Real.exp N) (hh : 0 ≤ H) (ho : (n:ℝ) ≤ Real.exp (2*A))
    {r : ℝ} (hr : r = (n:ℝ)⁻¹) (hr' : 0 < r) :
    let b := r^8*(2*(|A^2|+1))^4*(N^(-80:ℝ)*H)+Real.exp (-31*A)*H
    let u := Real.exp (-31*A)*H
    ‖-((n:ℝ)^8)‖ * (b+u+(b+u)) ≤ N^(-61:ℝ)*H := by
  intro b u
  have hN : 0 < N := by linarith
  have hN' : 1 ≤ N := by linarith
  have hA : 0 < A := by linarith
  have hn' : 0 < (n:ℝ) := by rw [hr] at hr'; exact inv_pos.mp hr'
  have hu : (n:ℝ)^8*u ≤ N^(-62:ℝ)*H := by
    unfold u
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hh
    calc
      _ ≤ Real.exp (2*A)^8*Real.exp (-31*A) := by gcongr
      _ ≤ Real.exp (-N) := by
        rw [←Real.exp_nat_mul,←Real.exp_add,Real.exp_le_exp]
        push_cast
        linarith
      _ ≤ _ := by
        rw [Real.exp_neg,Real.rpow_neg hN.le,show (62:ℝ)=(↑(62:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        exact inv_anti₀ (by positivity)
          ((pow_le_pow_right₀ hN' (by decide : 62 ≤ 260)).trans
            (by linarith only [hp,pow_nonneg hN.le 260]))
  have hq : (2*(|A^2|+1))^4*(N^(-80:ℝ)*H) ≤ N^(-62:ℝ)*H := by
    have hl : 2*(|A^2|+1) ≤ N^3 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      linarith only [one_le_pow₀ (n:=2) hN',pow_le_pow_left₀ hA.le ha' 2,
        mul_le_mul_of_nonneg_right hn (sq_nonneg N)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 4)
      (by positivity : 0 ≤ N^(-80:ℝ)*H)).trans ?_
    rw [←pow_mul,←mul_assoc,←Real.rpow_natCast,←Real.rpow_add hN]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)) hh
  have he : (n:ℝ)^8*b ≤ N^(-62:ℝ)*H + N^(-62:ℝ)*H := by
    unfold b
    rw [mul_add,←mul_assoc ((n:ℝ)^8),←mul_assoc ((n:ℝ)^8),←mul_pow,hr,mul_inv_cancel₀ hn'.ne',one_pow,one_mul]
    exact add_le_add hq hu
  rw [norm_neg,Real.norm_of_nonneg (by positivity)]
  have he' : N*N^(-62:ℝ) = N^(-61:ℝ) := by
    rw [show (-61:ℝ) = 1+(-62:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one]
  rw [←he']
  linarith only [he,hu,mul_le_mul_of_nonneg_right
    (by linarith only [hn] : (6:ℝ) ≤ N) (by positivity : 0 ≤ N^(-62:ℝ)*H)]

theorem belt_small (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁)
    (hb : d.RowBudget) (hm : d.Retention)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hc : cellPrice N M ≤ N)
    (hord : (ord:ℝ) ≤ Real.exp (2*A)) (hlarge : 4*N^260 ≤ Real.exp N)
    (hμ : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hd : d.WindowDistant hj X)
    (hσ : forward (r₀) w.2.1.2.1 X ≠ 0 → Shot.factor A (r₀) w.2.1.2.1 X ≤ Real.exp (8*A)*H)
    (hmid : d.MiddleReports hj X H) :
    Bound ν₀ 2 (fun z => d.centeredMeasurement hj X t i z -
      (d.exactView hj hp).raw t (d.rowDirection hj.le X z) i) (N^(-61:ℝ)*H) := by
  let L := d.beltForm hj hp t i
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hA := hn.trans d.fit.low
  have hi := d.row_direction_zero hj.le X hb L
  obtain ⟨D,hY,hD⟩ := d.point_price hj L (d.belt_size hj hp t i) hb hm hh hf hn hc
  have he := d.belt_read hj hp t i hA hh' hd hσ hmid
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (d.safe j hj))).trans hμ
  have hz := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  have ht := centered_fee hi.1 hi.2 hY hz hw'
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans (outer_charge hA (by linarith only [hn]) hh' hD)) he
  have hx := (ht.scale (-((ord:ℝ)^8))).mono
    (belt_cost hn d.fit.low d.fit.high hlarge hh' hord (inv_order hj).symm (d.fit.pos hj.le))
  have hk (z) : -((ord:ℝ)^8)*L (d.rowDirection hj.le X z) =
      d.centeredMeasurement hj X t i z - (d.exactView hj hp).raw t (d.rowDirection hj.le X z) i := by
    unfold L
    rw [beltForm,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sub_apply,
      View.rawForm_apply,neg_mul,←mul_assoc, ←mul_pow]
    have h₀' : (0:ℝ) < ord := by
      letI := d.slice_pos hj
      exact_mod_cast NeZero.pos (ord)
    rw [←inv_order hj,mul_inv_cancel₀ h₀'.ne',one_pow,one_mul,neg_sub]
    rfl
  simpa only [hk,smul_eq_mul] using hx

end Board
end Gauge
end Critical.Shield.Method.Vary
