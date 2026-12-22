import Critical.AnnulusBallOpening
import Critical.AnnulusFrozenWalk
import Critical.AnnulusFrozenPatch
import Critical.AnnulusBallOrigin

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenOpeningFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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



open Shot.Backheat Room

theorem frozen_opening (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (o : ℕ) (θ M : ℝ) :
    ∀ᶠ A in atTop, ∀ {N C J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
    ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A θ),
      l ∈ between s N θ j → s.grid.t (l+1) ≤ A^o*s.grid.t 0 →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
    ∀ x : TangentV,
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      let X := Tangent.Match.trial a b p.g x
      let H := d.request p z.size x X j
      Even.Capped (d.frozenPointLaw (j+1)) 256 (d.frozenScaled hj X l) (Real.exp (A/25600)*H/s.startTime) := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  obtain ⟨t,ht⟩ := prefix_polynomial (W:=W) (φ:=φ) q m
  let n := layers θ o + 1
  let p := 204800*n+256
  have hn : 0 < p := by unfold p; omega
  have hn' : 256 ≤ 2*p := by unfold p; omega
  let a₀ := o*r+5+((o+1)*5+4)
  let b₀ := o*t+1
  filter_upwards [Method.meshes hp q.setup,Room.width_moment (Nat.mul_pos (by decide : 0 < 2) hn) W φ m hB,
    packed_scale W φ m hB, eventually_ge_atTop (responseRate m), eventually_ge_atTop (2*φ.radius),
    eventually_ge_atTop m.d.φ.radius, eventually_ge_atTop (layers θ o:ℝ),
    eventually_ge_atTop |M|, eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential,
    eventually_ge_atTop (2+Even.pairCost p*2), Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (4*basisCharge)), finite_budget a₀ (b₀+38+o) n hn
      (by unfold p; omega)]
      with A hm hw hpu hR hφ hψ hJ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro N C J s w d hP j l hj hl hV hs hc h hg hq a b ha hb' x z p' X H
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hh : 0 ≤ H := request_pos (d:=d) p'
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hj.le
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hgu : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h hg hq ha hb' d.fit.low).2.2
  have hX := d.trial_size hP hj hl hV h hg hq ha hb' x
  change scaling w A (Tangent.Radii.radius N A θ 0) X *
    shortSize s (passing w A (Tangent.Radii.radius N A θ 0) X) ≤ A^((o+1)*5+4)*H at hX
  rw [short_scaling] at hX
  have hA := s.pos
  have hY : 4*basisCharge * ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (24*A)*(A^((o+1)*5+4)*H) := by
    have hu := d.trial_request h hg hq ha hb' x hj.le
    refine (mul_le_mul h₆ hu (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hA]))
      (le_mul_of_one_le_left hh (one_le_pow₀ (by linarith only [s.large]))) hh
      (Real.exp_pos _).le
  have hT := d.origin_depth hj hl hV
  have hf (i : ℕ) (hi : i ≤ j) := d.earlier_time h hj hl hV hi
  have he (i : ℕ) (hi : i ≤ j) : level s N θ i < s.grid.k := d.level_open (hi.trans hj.le)
  have he' := d.between_lt hj hl
  have hv := d.frozen_packed_walk hP hφ hψ hj ((Nat.cast_le.mpr hT).trans hJ) hc
    (fun u hu => hpu _ hP.1 hu _) hs hgu hp ((by decide : 128 ≤ 256).trans hn')
    (hw _ d.room hL) hX hY (fun i hi => hr (he i hi) (hf i hi).1)
    (fun i hi _ => (hf i hi).2) (fun i hi => ht (he i hi) (hf i hi).1 hR)
    le_rfl he'.le (ht he' hV hR)
  have hu := transfer_growth s (row_growth s h.ready.large d.fit.low h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz := h₇ (Nat.succ_le_succ hT)
    (le_add_of_nonneg_right (transferPrice_nn s M N p o b₀)) hu
  obtain ⟨Y,hY',hY''⟩ := hv
  refine (Even.Capped.mono_measure (μ:=ν₀) (p:=256)
    (f:=d.frozenScaled hj X l) ⟨Y,hY'.limit hn',hY''⟩ Measure.restrict_le_self).mono ?_
  apply div_le_div_of_nonneg_right _ s.startTime_pos.le
  unfold a₀ at hz
  rw [pow_add _ (o*r+5)] at hz
  simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh

end Board
end Gauge
end Critical.Shield.Method.Vary
