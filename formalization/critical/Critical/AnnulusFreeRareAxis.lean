import Critical.AnnulusFreeRareAcross

import Critical.AnnulusFreeRareBand
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareAxisFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusRareAxisSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareAxisBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareAxisVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

private theorem axis_fee {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} {Y : α → ℝ} {a D T u b : ℝ}
    (hi : Integrable Y μ) (hc : (∫ z, Y z ∂μ) = 0)
    (hy : Bound μ 256 (fun z => Y z + a) D)
    (hs : MeasurableSet S) (hp : μ.real Sᶜ ≤ Real.exp (-256*T))
    (hcost : D*Real.exp (-127*T) ≤ u)
    (h : Capped (μ.restrict S) 128 (fun z => Y z + a) b) :
    Capped (μ.restrict S) 128 Y (b+(b+u)) := by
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
    have hh := (hl.limit (by decide : 2 ≤ 128)).add (hn.mono hcost) (by decide)
    have he : (fun z => (S.indicator Z) z + (Sᶜ.indicator Z) z) = Z := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    simpa only [he,Z] using hh
  have hm := hu.mean (by decide)
  dsimp only [Z] at hm
  rw [integral_add hi (integrable_const a),hc,zero_add,integral_const,
    measureReal_univ_eq_one,one_smul] at hm
  have ha := ((Bound.constant (μ:=μ) (p:=128) hm).mono_measure
    (Measure.restrict_le_self (s:=S))).capped
  simpa only [add_sub_cancel_right] using h.sub ha (by decide)

theorem west_high (hj : j < endIndex) (ha : 64 ≤ A) (hh : 0 ≤ H)
    (hd : d.WindowDistant hj X)
    (hc : forward (r₀) w.2.1.2.1 X ≠ 0 → (Shot.factor A (r₀) w.2.1.2.1 X) ≤ Real.exp (8*A)*H)
    (p : PT) (hp : A^2*rad j < dist p.1 p.2) :
    Capped ((ν₀).restrict ((h₀).safe (level s N θ j))) 128
      (fun z => Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p) (Real.exp (-31*A)*H) := by
  by_cases hv : forward (r₀) w.2.1.2.1 X = 0
  · have he := d.window_idle hj hv
    refine ((Bound.zero (p:=128) (H:=ℂ)).capped.mono
      (show 0 ≤ Real.exp (-31*A)*H by positivity)).major ?_
    filter_upwards [ae_restrict_of_ae he] with z hz
    rw [hz]
    simp [Reading.report,physicalHeatSmoothedKernel]
  have hf₀ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hu : (Shot.factor A (r₀) w.2.1.2.1 X)*Real.exp (-40*A) ≤ Real.exp (-31*A)*H := by
    refine (mul_le_mul_of_nonneg_right (hc hv) (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm _ H,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hh
  obtain ⟨Z,hZ,hz⟩ := hd p hp
  have hm := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  refine (((hZ.mono_measure Measure.restrict_le_self).capped.weighted hf₀.le ?_).mono hu)
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hz] with z h h'
  exact h' h

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem axis_form (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (p : PT) :
    let v := d.exactView hj hp
    ∃ L : Op →L[ℝ] ℝ, (∀ T, L T = (d.site hj.le).S^3*(v.kernel T p).re) ∧
      (∀ T, L T = (Reading.report (d.site hj.le).positive T p).re) ∧
      (∀ T, ‖L T‖ ≤ Shot.readingCost (ℓ₀)*(d.site hj.le).S*‖T‖) := by
  intro v
  let L : Op →L[ℝ] ℝ := ((d.site hj.le).S^3) • Complex.reCLM.comp
    ((v.globalEntry p).restrictScalars ℝ)
  have he (T : Op) : L T = (Reading.report (d.site hj.le).positive T p).re := by
    change (d.site hj.le).S^3 * (v.kernel T p).re =
      (((((d.site hj.le).S^3:ℝ):ℂ)) * v.kernel T p).re
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine ⟨L,fun _ => rfl,he,?_⟩
  intro T
  have hu : (d.site hj.le).S ≤ 1 :=
    under ((d.radius_upper hj.le).trans (by linarith only [s.pos]))
  have hi := (d.site hj.le).positive
  have hc := Reading.report_bound.choose_spec.1
  rw [he,Real.norm_eq_abs]
  refine ((Complex.abs_re_le_norm _).trans (Reading.report_bound.choose_spec.2 hi hu T p)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hi.le) (norm_nonneg T)
  exact le_mul_of_one_le_right hc (one_le_pow₀ (by linarith only [abs_nonneg (ℓ₀)]))


theorem remote_root (hj : j < endIndex)
    (hb : d.RowBudget) (hm : d.Retention)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hc : cellPrice N M ≤ N)
    (hμ : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hd : d.WindowDistant hj X)
    (hσ : forward (r₀) w.2.1.2.1 X ≠ 0 → Shot.factor A (r₀) w.2.1.2.1 X ≤ Real.exp (8*A)*H)
    (hmid : d.OffAxis hj X H) (h : Regime C N θ) (hmv : MovingProbes m) :
    d.RemoteRoot hj X H := by
  intro hp v p hfar
  obtain ⟨L,hk,hl,hL⟩ := d.axis_form hj hp p
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hA := hn.trans d.fit.low
  have hi := d.row_direction_zero hj.le X hb L
  obtain ⟨D,hY,hD⟩ := d.point_price hj L hL hb hm hh hf hn hc
  have hw' := (measureReal_mono (Set.compl_subset_compl.mpr (d.safe j hj))).trans hμ
  have hz := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  let b := if dist p.1 p.2 ≤ A^2*rad j then 2*(N^(-15:ℝ)*H) else Real.exp (-31*A)*H
  let u := Real.exp (-31*A)*H
  have hv : Capped ((ν₀).restrict ((h₀).safe (level s N θ j))) 128
      (fun z => Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p) b := by
    unfold b
    split
    · exact (hmid p hfar (by assumption)).1
    exact d.west_high hj hA hh' hd hσ p (lt_of_not_ge (by assumption))
  have ht := axis_fee hi.1 hi.2 hY hz hw'
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hY.pos)
      (Real.exp_pos _).le).trans (outer_charge hA (by linarith only [hn]) hh' hD))
    (hv.major (g:=fun z => L (d.rowDirection hj.le X z) + L (d.seedEntry hj.le X)) (by
      filter_upwards [ae_restrict_mem hz] with z h'
      rw [d.row_direction_at hj.le X z h',map_sub,sub_add_cancel,hl,Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _))
  have hlaw := Measure.restrict_mono (Shot.later_safe (h₀)
    (d.level_le hj (Nat.le_succ j) h)) (le_refl ν₀)
  have hprice : b+(b+u) ≤
      if dist p.1 p.2 ≤ A^2*rad j then N^(-14:ℝ)*H else Real.exp (-17*A)*H := by
    have hN : 0 < N := by linarith
    unfold u b
    split
    · have hsmall : Real.exp (-31*A) ≤ N^(-15:ℝ) := by
        rw [Real.rpow_def_of_pos hN,Real.exp_le_exp]
        linarith only [Real.log_le_sub_one_of_pos hN,d.fit.low,hN]
      have hnext : N^(-14:ℝ) = N^(-15:ℝ)*N := by
        rw [← Real.rpow_add_one hN.ne']
        norm_num
      rw [hnext]
      have ha := mul_le_mul_of_nonneg_left hn (show 0 ≤ N^(-15:ℝ) by positivity)
      linarith only [mul_le_mul_of_nonneg_right hsmall hh',mul_le_mul_of_nonneg_right ha hh',
        show 0 ≤ N^(-15:ℝ)*H by positivity]
    have hx : 3*Real.exp (-31*A) ≤ Real.exp (-17*A) := by
      exact (mul_le_mul_of_nonneg_right (show 3 ≤ Real.exp (14*A) by
        linarith only [hA,Real.add_one_le_exp (14*A)]) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    linarith only [mul_le_mul_of_nonneg_right hx hh']
  have hr := d.fit.pos hj.le
  rw [div_eq_inv_mul]
  refine ((ht.mono hprice).mono_measure hlaw).weighted (by positivity) ?_
  have hproj : d.seedEntry hj.le X = Reading.projected (d.seedEntry hj.le X) :=
    sub_eq_zero.mp (d.projectedShift_eq hmv hj.le X)
  filter_upwards [d.readRoot_eq hj h X,ae_mono hlaw (ae_restrict_mem hz)] with z hz' hz''
  rw [hz',d.row_direction_at hj.le X z hz'',hproj,hk,d.site_time,
    norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ((rad j)^2)^3),←pow_mul]
  change ‖(v.kernel (d.rowRoot hj.le X z) p).re‖ ≤ (rad j ^ 6)⁻¹ *
    (rad j ^ 6 * ‖(v.kernel (d.rowRoot hj.le X z) p).re‖)
  rw [←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

end Board
end Gauge
end Critical.Shield.Method.Vary
