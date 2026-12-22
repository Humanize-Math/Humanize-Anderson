import Critical.TransitArcGreenOrbital
import Critical.AnnulusBallOpening
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance trialGreenInitialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]

open Shot.Backheat Room

theorem trial_early_entry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (o : ℕ) (θ M : ℝ) :
    ∃ d₀ : ℕ, ∀ᶠ A in atTop, ∀ {N C J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
    ∀ {j i : ℕ} (hj : j < Tangent.Radii.count N A θ) (hi : i ≤ j+1), j ≤ i →
      s.grid.t (level s N θ i+1) ≤ A^o*s.grid.t 0 →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
    ∀ x : TangentV,
      let z := h.geometry d.fit hg hq
      let p := z.budget h.ready
      let X := Tangent.Match.trial a b p.g x
      let H := d.request p z.size x X j
      ∀ p : UnitTorus × UnitTorus, Even.Capped (d.pointLaw (j+1)) 256
        (fun z => Reading.report (d.site (hi.trans hj)).positive (d.current (hi.trans hj) hj X z) p)
          (A^d₀*H) := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  obtain ⟨t,ht⟩ := prefix_polynomial (W:=W) (φ:=φ) q m
  let n := layers θ o + 2
  let a₀ := o*r+5+((o+1)*5+4)
  let b₀ := o*t+1
  let d₀ := (b₀+38+o+1)*n+a₀
  refine ⟨4+o+d₀,?_⟩
  filter_upwards [Method.meshes hp q.setup,Room.width_variable W φ m hB,
    packed_scale W φ m hB, eventually_ge_atTop (responseRate m), eventually_ge_atTop (2*φ.radius),
    eventually_ge_atTop m.d.φ.radius, eventually_ge_atTop (layers θ o:ℝ),
    eventually_ge_atTop |M|, eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential,
    Even.choose_order, Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (4*basisCharge))]
      with A hm hw hpu hR hφ hψ hJ h₁ h₂ h₃ h₄ hord h₆
  obtain ⟨p,hn',hpa,h₅,h₇⟩ := hord
  intro N C J s w d hP j i hj hi hji hV₀ hs hc h hg hq a b ha hb' x z p' X H pt
  let l := level s N θ i
  have he' : l < s.grid.k := d.level_open (hi.trans hj)
  have hl₀ := d.level_le (hi.trans hj) hji h
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hh : 0 ≤ H := request_pos (d:=d) p'
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hj.le
  have hgu : ‖w.2.1.2.1‖ ≤ 1 := (matched_bounds h hg hq ha hb' d.fit.low).2.2
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have width := hw (by omega : 0 < 2*p) hpa d.room.self_of_nhds d.room hL
  have hl := d.level_inside h hj
  have hV : s.grid.t (level s N θ j + 1) ≤ A^o * s.grid.t 0 :=
    (s.grid.increasing (Nat.succ_le_succ hl₀) he').trans hV₀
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
  have hv := d.linear_walk hP hφ hψ hj ((Nat.cast_le.mpr hT).trans hJ) hc
    (fun u hu => hpu _ hP.1 hu _) hs hgu hp ((by decide : 128 ≤ 256).trans hn')
    width hX hY (fun i hi => hr (he i hi) (hf i hi).1)
    (fun i hi _ => (hf i hi).2) (fun i hi => ht (he i hi) (hf i hi).1 hR)
    (show j+1 ≤ j+1 by omega) he'.le (ht he' hV₀ hR)
  have hu := linear_growth s (row_growth s h.ready.large d.fit.low h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz : (1+linearTransfer s M N p o b₀)^(j+1+1)*A^a₀ ≤ A^d₀ := by
    unfold d₀
    rw [pow_add _ _ a₀,pow_mul _ _ n]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right
      (linearTransfer_nn s M N p o b₀)) (by unfold n;omega : j+1+1 ≤ n)).trans ?_
    have hnn := linearTransfer_nn s M N p o b₀
    refine pow_le_pow_left₀ (by positivity) (hu.trans ?_) n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left h₇ (by positivity)
  have hx : A^(o*r+5)*(A^((o+1)*5+4)*H) ≤ A^d₀*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hh)
    rw [show a₀ = o*r+5+((o+1)*5+4) from rfl, pow_add _ (o*r+5)]
    have hh' := one_le_pow₀ (n:=j+1+1) (le_add_of_nonneg_right (linearTransfer_nn s M N p o b₀))
    exact le_trans (le_mul_of_one_le_left (by positivity) hh') (le_of_eq (by ring))
  have hb₀ : Even.Capped ((Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe l)) 256
      (d.U hj X l) (A^d₀*H/s.startTime) := by
    obtain ⟨Y,hY',hY''⟩ := hv
    refine (Even.Capped.mono_measure (μ:=ν₀) (p:=256)
      (f:=d.U hj X l) ⟨Y,hY'.limit (by omega),hY''⟩ Measure.restrict_le_self).mono ?_
    apply div_le_div_of_nonneg_right _ s.startTime_pos.le
    unfold a₀ at hz
    rw [pow_add _ (o*r+5)] at hz
    simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh
  have hW := d.early_tangent he'.le hgu hp (width.limit (by omega : 256 ≤ 2*p))
    _ hX hY (hr he' hV₀)

  have hμ : d.pointLaw (j+1) ≤ ((Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe l)) :=
    Measure.restrict_mono (Shot.later_safe (d.room.self_of_nhds) (d.level_le hj hi h)) le_rfl
  have hS : (d.site (hi.trans hj)).S ≤ A^o*s.startTime := by
    have hu := (d.room.self_of_nhds).shot_after he' (s.scheduled d.fit d.small (hi.trans hj)).arc
    exact (hu.trans hV₀).trans_eq (congrArg (fun t => A^o*t) s.grid.start)
  have hk : ‖kinetic (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X).2.1‖ ≤ A^d₀*H := by
    refine le_trans ?_ (hX.trans ((le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith only [s.large]))).trans hx))
    have hτ := s.startTime_pos
    exact le_add_of_nonneg_left (by positivity)
  exact d.early_report Measure.restrict_le_self (hi.trans hj) hj X hS hh h₂ h₃ h₄ hk
    ((hW.1.mono (div_le_div_of_nonneg_right hx s.startTime_pos.le)).mono_measure hμ)
    (hb₀.mono_measure hμ) pt

end Board
end Gauge
end Critical.Shield.Method.Vary
