import Critical.AnnulusFreeRareRelay
import Critical.AnnulusFreeRareAlarm
import Critical.TangentSlotNearEarlyMix
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rareDawnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance rareDawnSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance rareDawnBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



local notation "size" => 15*(M*Real.log N)*rad j

open Shot


variable {d}
theorem relay_dawn (a : PulseInitial q) {o : ℕ}
    (ho : 1 ≤ o) (hH : 0 < H)
    (hj : j < endIndex)
    (hh : d.relayWindow X hj.le H (A^o)) (hc : a.C ≤ A)
    (hs : Alarm.Thermal.Slender (rtime j))
    (hd' : d.DecisionSignals) (h : Regime C N θ)
    (p : Ends) (hx : M*Real.log N*rad j < dist p.1 p.2)
    (hR : a.C ≤ M*Real.log N)
    (hM : 20000000 ≤ M*Real.log N) (hU : M*Real.log N*rad j ≤ 1) :
    let S := (d.site hj.le).S
    let P₀ := 12*(A^o)^2
    let D := A^o * H/S
    let E := Real.exp (-(a.γ*(M*Real.log N)))
    Capped ((ν₀).restrict ((h₀).safe (indices j))) 128
      (fun z => Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p)
      ((S^3*earlyCost P₀ E S)*(2*D)) := by
  intro S P₀ D E
  let S₁ := (h₀).safe (indices j)
  let R := M*Real.log N*rad j
  have hr' := d.fit.pos hj.le
  have h₁ : 2 ≤ M*Real.log N := by linarith only [hM]
  have h₂ : 0 < R := mul_pos (zero_lt_two.trans_le h₁) hr'
  have hS : 0 < S := (d.site hj.le).positive
  have hv : H + ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ (d.site hj.le).S*D := by
    refine le_trans hh.2.1 ?_
    change A^o * H ≤ S*(A^o * H/S)
    rw [mul_div_cancel₀ _ hS.ne']
  have hP : 1 ≤ A^o := one_le_pow₀ (by linarith only [s.large])
  have hP' : 1 ≤ P₀ := by unfold P₀; linarith only [one_le_pow₀ (n:=2) hP]
  have hm' : M*Real.log N = R/Real.exp (rtime j) := by
    rw [Real.exp_log hr']
    exact (mul_div_cancel_right₀ _ hr'.ne').symm
  let v := s.scheduled d.fit d.small hj.le
  obtain ⟨hl,_⟩ := a.leg (h₀) v.bound v.arc hs h₂ hP
    (hc.trans (le_self_pow₀ (by linarith only [s.large]) (Nat.ne_of_gt ho)))
    (hR.trans_eq hm') hh.1
  have he : initialError a.γ R (rtime j) = E := by unfold initialError;rw [←hm']
  have he₀ : 0 ≤ E := (Real.exp_pos _).le
  have he₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg a.pos.le (zero_le_two.trans h₁)))
  have hleg (z : Z₀) (y : UnitTorus) :
      EarlyLeg (d.site hj.le) z (normalPulse (d.site hj.le) y) y (initialRadius R) P₀ E := by
    rw [←he]
    exact hl z y
  have hc' : Capped ((ν₀).restrict S₁) 128 (d.supplied X hj.le (indices j)) D := by
    have hc₀ := hh.2.2.short Set.univ (K:=0) (by
      rw [mul_zero,Real.exp_zero,Measure.real_def,Measure.restrict_apply_univ]
      exact measureReal_le_one)
    rw [Measure.restrict_univ,neg_zero,Real.exp_zero,mul_one] at hc₀
    exact hc₀
  obtain ⟨hl₁,_,hend⟩ := d.scheduled_radius h hj.le
  have hr₀ : 0 < initialRadius R := by unfold initialRadius; positivity
  have hr₁ : 9*(256*initialRadius R) ≤ 1 := by unfold initialRadius R;linarith only [hU]
  have hw : rad j ≤ initialRadius R := by
    unfold initialRadius R
    linarith only [mul_le_mul_of_nonneg_right hM hr'.le]
  have hs₀ : (d.site hj.le).S ≤ (initialRadius R)^2 := by
    rw [d.site_time]
    exact pow_le_pow_left₀ hr'.le hw 2
  refine early_single hc' (mul_nonneg (pow_nonneg hS.le _) (earlyCost_nn _ _ _)) ?_
  filter_upwards [ae_restrict_mem ((h₀).safe_meas v.bound),
    ae_restrict_of_ae (d.supplied_reach hd' hj.le X hl₁)] with z hz ht'
  rw [d.relay_normal hj.le X z p,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (pow_nonneg (d.site hj.le).positive.le _),norm_neg,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((early_far _ _ hH hr₀ hr₁ hs₀ hP' he₀ he₁
    (hleg z _) (hleg z _) ?_ ?_).trans (early_fee hS hP' he₀ he₁ hv (norm_nonneg _)))
    (pow_nonneg hS.le _)
  · unfold initialRadius
    change R < dist _ _ at hx
    linarith only [h₂,hx]
  intro u u' hu hu'
  rw [←inner_conj_symm]
  have hm : ⟪d.supplied X hj.le (indices j) z (u':H₀),(u:H₀)⟫_ℂ = 0 := by
    apply ht' hz hu' hu
    rw [dist_comm]
    unfold initialRadius
    change R < dist _ _ at hx
    linarith only [hend,hw,show 20000000*rad j ≤ R from
      mul_le_mul_of_nonneg_right hM hr'.le,hx,h₂]
  rw [hm,map_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
