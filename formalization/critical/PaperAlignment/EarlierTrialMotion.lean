import PaperAlignment.EarlierTrialBudget

/-! All physical motion windows under the short-time trial budget. The linear residuals use the global 13 A allowance. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialMotion0Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection
variable {K₀ : ℝ}

theorem SensorSetup.trial_earlier_motions_localized {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hK : 0 ≤ K₀) (hK' : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ γ ≤ κ ∧ ∀ᶠ N in atTop, 4*(16*|M|+2) ≤ N^(θ/2) ∧
    ∀ {A C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      Regime C N θ → (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ {y : ℝ} (e : s.Shot y),
      y ≤ -β*A → s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
      Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) {H : ℝ},
        TrialBudget s (-A,x,0) (Tangent.Radii.radius N A θ 0) X H →
      ∀ {i k : ℕ}, i ≤ k → k ≤ Tangent.Radii.count N A θ →
        (∀ j ∈ Finset.Ico i k, Tangent.Radii.radius N A θ j ≤ Real.exp y) →
        d.MotionReadings e i k X H κ γ K₀ := by
  filter_upwards [SensorSetup.earlier_unified g hsc hB family hT hh hδ hβ hgauge hK hK',
    SensorSetup.trial_earlier_paid g hsc hB family hT hh hδ hβ hgauge] with R hp hpaid
  filter_upwards [hp,hpaid] with J hp hpaid
  intro θ hθ M
  obtain ⟨κ,γ,hκ,hγ,hγ',hp⟩ := hp hθ M
  refine ⟨κ,γ,hκ,hγ,hγ',?_⟩
  filter_upwards [hp,hpaid hθ M,trial_earlier_motion_256 W φ m B hh,eventually_ge_atTop (64:ℝ),
    (tendsto_rpow_atTop (half_pos hθ)).eventually (eventually_ge_atTop (4*(16*|M|+2))),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually
      (eventually_ge_atTop (2*φ.radius))] with N hp hpaid hc hN hcost hN'
  refine ⟨hcost,?_⟩
  intro A C x s d h hw hx hq hrun y e hy hi hs X H hX i k h₁ h₂ hr
  obtain ⟨E,hE,hE',ha,hb,_⟩ := hp.2 d hw hx hq hrun e hy hi (d.earlier_initial_padding hw hN' hs)
  have hc' := hpaid.2 d hw hx hq hrun
  have he : s.grid.firstFace y < s.grid.k := by
    by_contra! hle
    have hu := s.grid.logPoint_mono hle
    rw [show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at hu
    exact (not_le_of_gt (MarkSite.ofShot hB e hy).before) hu
  have hu : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le))
  have ha' : A/2 ≤ -(-A,x,(0:State)).1 := by
    change A/2 ≤ - -A
    linarith only [s.pos]
  have hw' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hs₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hx]
  exact d.trial_earlier_motion_readings e hu hκ hx hγ hγ' (by linarith only [hN]) hw he h hθ hp.1 hE hE' ha hb
    (fun X {_} hX {_} hj {_} hr => hc' X hX hj hr) hX hK' hs h₁ h₂ hr (hc d ha' hs₀ X hX h₁ h₂ e)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialMotion1Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}

theorem SensorSetup.trial_earlier_supp_motions {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hK : 0 ≤ K₀) (hK' : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ,
    ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ κ ∧ ∀ᶠ N in atTop, 4*(16*|M|+2) ≤ N^(θ/2) ∧
    ∀ {A C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      Regime C N θ → (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ {y : ℝ} (e : s.Shot y),
      y ≤ -β*A → s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
      ∀ (X : TangentV) {H : ℝ},
        TrialBudget s (-A,x,0) (Tangent.Radii.radius N A θ 0) X H →
      ∀ {i k l : ℕ}, i ≤ k → k ≤ Tangent.Radii.count N A θ → l ≤ Tangent.Radii.count N A θ →
        Tangent.Radii.radius N A θ l ≤ Real.exp y →
        (∀ j < k, Tangent.Radii.radius N A θ j ≤ Real.exp y) →
        ∀ {Z : ℝ}, 0 ≤ Z →
          (∀ j ∈ Finset.Ico i k, Real.exp y / Tangent.Radii.radius N A θ j ≤ N^Z) →
          d.MotionFull e i k l X H κ η Z K₀ := by
  obtain ⟨α,hα,hα'⟩ := earlier_interval_linear W φ m B family
  filter_upwards [SensorSetup.trial_earlier_motions_localized g hsc hB family hT hh hδ hβ hgauge hK hK']
    with R hp
  filter_upwards [hp] with J hp
  intro θ hθ M
  obtain ⟨κ,γ,hκ,hγ,hγ',hp⟩ := hp hθ M
  obtain ⟨D,hD,hf⟩ := hα' |M|
  have hD₀ : 0 < D := by linarith only [hD]
  let η := min α (min (γ/256) (1/D))
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ α := min_le_left _ _
  have hη₂ : η ≤ γ/256 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ 1/D := (min_le_right _ _).trans (min_le_right _ _)
  have hη₄ : η ≤ κ := by linarith only [hη₂,hγ',hγ]
  refine ⟨κ,η,hκ,hη,hη₄,?_⟩
  filter_upwards [hp,hf,earlier_motion_256 W φ m B hh,eventually_ge_atTop (64:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hf hz hN hlog
  refine ⟨hp.1,?_⟩
  intro A C x s d h hw hx hq hrun y e hy hi X H hX i k l h₁ h₂ hl hs hr Z hZ hnear
  have hH := hX.nn
  have hX' := hX.global
  have hs₀ := (d.fit.site_le h (Nat.zero_le l) hl).trans hs
  have ht := Real.exp_le_exp.mp ((d.origin_radius_lower hlog).trans hs₀)
  have he : s.grid.firstFace y < s.grid.k := by
    by_contra! hle
    have hu := s.grid.logPoint_mono hle
    rw [show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at hu
    exact (not_le_of_gt (MarkSite.ofShot hB e hy).before) hu
  have hw' : x.2.1 ≤ 1 := by
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hw₀ : ‖x.2.1‖ ≤ 1 := by rwa [Real.norm_eq_abs,abs_of_pos hx]
  have hu := hp.2 d h hw hx hq hrun e hy hi hs₀ X hX h₁ h₂
    (fun j hj => hr j (Finset.mem_Ico.mp hj).2)
  have hv : d.MotionRemote e i k X H D α := by
    by_cases hzero : forward (Tangent.Radii.radius N A θ 0) x.2.1 X = 0
    · have ha' : A/2 ≤ -(-A,x,(0:State)).1 := by
        change A/2 ≤ - -A
        linarith only [s.pos]
      have hzero' : ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ 0 := by
        rw [hzero,norm_zero]
      intro u m₀ R _ _ j hj
      refine ⟨fun _ => 0,measurable_const,?_⟩
      simp only [sub_zero]
      obtain ⟨U,hU,hU'⟩ := hz d ha' hw₀ X hzero' h₁ h₂ e u
      rw [mul_zero,mul_zero] at hU
      have hmajor := (d.charge_nn hj X).trans (d.charge_le_paperMajor hj X hH)
      refine (((hU.limit (by decide : 128 ≤ 256)).mono_measure Measure.restrict_le_self).major
        (hu u).1.measured ?_).mono (by positivity)
      exact (ae_restrict_of_ae hU').mono fun _ hv => hv.trans (le_abs_self _)
    have hscale : scaling (-A,x,0) A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H :=
      (balancing_norm (w:=(-A,x,0)) s.pos.le hzero).trans hX'
    exact hf d le_rfl h hw hw₀ X hX' hscale h₁ h₂ e he ht hr
  exact d.earlier_motion_all_distances e h₂ hl hH (by linarith only [hlog]) hZ
    hs hnear hγ hη hη₄ hη₁ hη₂ hD hη₃ hK hu hv

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialMotion2Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {η : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)

def TrialNearWindow (k f : ℕ) (κ η K₀ : ℝ) :=
  ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
  ∀ i ≤ k, obsR ≤ (n₀)^f * rad i →
  ∀ l ∈ Finset.Icc i (k+1), d.MotionFull e i l k X H κ η ((↑(2*f:ℕ)):ℝ) K₀

theorem trial_earlier_near_window (h : Regime C N θ) (hk : k < endIndex)
    (hl : rad k ≤ obsR) (hN : 2 ≤ N)
    (hu : ∀ (X : TangentV) {H : ℝ}, TrialBudget s w (r₀) X H →
      ∀ {i k l : ℕ}, i ≤ k → k ≤ endIndex → l ≤ endIndex →
        rad l ≤ obsR → (∀ j < k, rad j ≤ obsR) →
        ∀ {Z : ℝ}, 0 ≤ Z → (∀ j ∈ Finset.Ico i k, obsR / rad j ≤ N^Z) →
          d.MotionFull e i k l X H κ η Z K₀) :
    d.TrialNearWindow e k f κ η K₀ := by
  intro X H hX i hi hr l hl'
  obtain ⟨hil,hlk⟩ := Finset.mem_Icc.mp hl'
  have ht := hlk.trans hk
  refine hu X hX hil ht hk.le hl (fun j hj => (d.fit.site_le h
    (Nat.le_of_lt_succ (hj.trans_le hlk)) hk.le).trans hl) (by positivity) ?_
  intro j hj
  obtain ⟨hij,hjl⟩ := Finset.mem_Ico.mp hj
  have hjk := hjl.le.trans ht
  have hn : (n₀) ≤ N^2 := (Nat.floor_le s.pos.le).trans
    (d.fit.high.trans (by nlinarith only [hN]))
  rw [Real.rpow_natCast,pow_mul,div_le_iff₀ (d.fit.pos hjk)]
  exact hr.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hn f)
    (d.fit.site_le h hij hjk) (d.fit.pos (hi.trans hk.le)).le (by positivity))

theorem trial_earlier_near_selected (hk : k < endIndex)
    (h : d.TrialNearWindow e k (f+2) κ η K₀)
    (hr : obsR/(n₀)^f ≤ rad i) (hi : i ≤ k)
    (X : TangentV) {H : ℝ} (hX : TrialBudget s w (r₀) X H) :
    ∀ l ∈ Finset.Icc i (k+1), d.MotionFull e i l k X H κ η (↑(2*(f+2):ℕ)) K₀ := by
  have hn : 1 ≤ (n₀) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  refine h X hX i hi ?_
  have hu := (div_le_iff₀ (by positivity : 0 < (n₀)^f)).mp hr
  rw [mul_comm] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by omega))
    (d.fit.pos (hi.trans hk.le)).le)

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialMotion3Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
variable {d} {X : TangentV} {r κ : ℝ} {e : s.Shot y} {g : TrueRule q}
local notation "σ₀" => scaling w A (r₀) X
open Tangent.Match
variable {η H u K₀ : ℝ}

theorem trial_earlier_window_sum {e : s.Shot y} (hk : k < endIndex) {l : ℕ} (hl : k ≤ l) (hl' : l ≤ k+1)
    (h : d.TrialNearWindow e k ((largePower θ (chosenPower Z) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H)
    (hr : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad (candidate θ (chosenPower Z) k a))
    (p : PT) (hu : 0 ≤ u) (hd : u*Real.exp y ≤ dist p.1 p.2) :
    let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
    let L := d.motionAmount X H κ η (↑(2*((largePower θ (chosenPower Z) (2*n))+2):ℕ)) K₀ u k
    ∃ V : (ℕ → Ω) → ℝ, Bound ((ν₀).restrict S) 128 V (((↑(2*(2*n)+1:ℕ)):ℝ)*L) ∧
      ∀ z, ∀ a : Fin (2*(2*n)+1),
        ‖d.annularEntry e (candidate θ (chosenPower Z) k a) l X p z‖ ≤ V z := by
  intro S L
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  let V (a : I) := d.annularEntry e (i a) l X p
  have hc (a : I) : Bound ((ν₀).restrict S) 128 (V a) L := by
    have hi : i a ≤ k := candidate_le _
    have ht := d.trial_earlier_near_selected e hk h (hr a) hi X hX l
      (Finset.mem_Icc.mpr ⟨hi.trans hl,hl'⟩)
    exact (ht p u hu).1 hd
  have hh := Bound.uniform_sum (T:=fun a z => ‖V a z‖) (by decide)
    Finset.univ (fun a _ => (hc a).norm)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _] at hh
  exact ⟨_,hh,fun z a => Finset.single_le_sum (f:=fun a => ‖V a z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialMotion4Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
variable {d} {X : TangentV} {r κ : ℝ} {e : s.Shot y} {g : TrueRule q}
local notation "σ₀" => scaling w A (r₀) X
open Tangent.Match
variable {η H u K₀ : ℝ}
open Shot Alarm.OffBall
local notation "Pairs" => ((ℕ → Ω) × (ℕ → Ω))

theorem trial_earlier_window_difference {e : s.Shot y} (hk : k < endIndex) {l : ℕ} (hl : k ≤ l) (hl' : l ≤ k+1)
    (h : d.TrialNearWindow e k ((largePower θ (chosenPower Z) (2*n))+2) κ η K₀)
    (hX : TrialBudget s w (r₀) X H)
    (hr : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad (candidate θ (chosenPower Z) k a))
    (p : PT) (hu : 0 ≤ u) {U : ℝ} (hU : u*Real.exp y ≤ U)
    (hw : motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U) :
    let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
    let L := d.motionAmount X H κ η (↑(2*((largePower θ (chosenPower Z) (2*n))+2):ℕ)) K₀ u k
    let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
    ∃ V : Pairs → ℝ, Bound μ 128 V (((↑(2*(2*n)+1:ℕ)):ℝ)*(2*L)) ∧
      ∀ᵐ z ∂μ, ∀ a : Fin (2*(2*n)+1),
        let T := d.annularEntry e (candidate θ (chosenPower Z) k a) l X p
        ‖T z.1 - T z.2‖ ≤ V z := by
  intro S L μ
  let I := Fin (2*(2*n)+1)
  let i (a : I) := candidate θ (chosenPower Z) k a
  let V (a : I) := d.annularEntry e (i a) l X p
  have hc := (rawInfo W (testing U p.1)).le
  have hS : MeasurableSet S := d.room.self_of_nhds.safe_meas e.bound
  have ht (a : I) : Capped μ 128 (fun z => V a z.1 - V a z.2) (2*L) := by
    have hi : i a ≤ k := candidate_le _
    have hb := d.trial_earlier_near_selected e hk h (hr a) hi X hX l
      (Finset.mem_Icc.mpr ⟨hi.trans hl,hl'⟩)
    obtain ⟨Y,hY,hy⟩ := (hb p u hu).2 U hU (fun hm j hj => hw hm j (Finset.mem_Ico.mp hj).2)
    refine (cap_on_twins (Twin.first ν₀ hc) (Twin.second ν₀ hc) hS hy.capped).major ?_
    filter_upwards [ae_restrict_of_ae (Twin.same ν₀ hc hY)] with z hz
    rw [hz,sub_sub_sub_cancel_right]
  choose U₀ hU₀ hU' using ht
  have hh := Bound.uniform_sum (T:=fun a z => ‖U₀ a z‖) (by decide)
    Finset.univ (fun a _ => (hU₀ a).norm)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [ae_all_iff.mpr hU'] with z hz a T
  exact ((hz a).trans (le_abs_self (U₀ a z))).trans
    (Finset.single_le_sum (f:=fun a => ‖U₀ a z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a))

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialMotion5Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
variable {K₂ Z y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
variable {X : TangentV} {r κ : ℝ}
local notation "σ₀" => scaling w A (r₀) X
open Tangent.Match

theorem trial_earlier_supported_live {hk : k < endIndex} {e : s.Shot y} {g : TrueRule q} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (p : PT)
    {u H : ℝ} (hH : TrialBudget s w (r₀) X H) (hv : forward (r₀) w.2.1.2.1 X ≠ 0)
    (h : PanelCover t p u H) : EarlierSupported t p u H := by
  obtain ⟨V,hV,hv'⟩ := h
  exact ⟨V,hV.mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (hH.scale hv) (Real.exp_pos _).le)),hv'⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialMotion6Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
variable {X : TangentV} {r κ : ℝ} {e : s.Shot y} {g : TrueRule q}
local notation "σ₀" => scaling w A (r₀) X
open Tangent.Match

theorem trial_earlier_panel_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m) (hh : 103 < m.H)
    (B M K₂ θ Z : ℝ) (n : ℕ) (g : TrueRule q) (hZ : 30 ≤ Z) :
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) {H : ℝ},
      TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ (p : PT) {u : ℝ}, u*Real.exp y ≤ dist p.1 p.2 → EarlierSupported t p u H := by
  filter_upwards [earlier_panel_separation W φ m B family g.hκ,
    earlier_panel_residual W φ m B M K₂ θ Z n g hZ,
    eventually_ge_atTop (10:ℝ),reserve_even (by decide : 0 < 128) W φ m B hh]
    with N h₁ h₂ h₃ h₄
  intro A C y J s w d k hk hr hw hx hl hu hs X e t H hX p u hd
  have hH := hX.nn
  by_cases hv₀ : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · exact earlier_supported_idle t p hH hv₀
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hres : d.ThermalReserve 256 := h₄ d hw' hv
  obtain ⟨Y,hY,hy⟩ := h₂ d hk hr hres hl hu hs X e t
  refine trial_earlier_supported_live t p hX hv₀ (earlier_panel_cover t p hH ?_ Y hY hy)
  intro a
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have he := hi.trans hk.le
  let f := largePower θ (chosenPower Z) (2*n)
  have hA := h₃.trans d.fit.low
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  obtain ⟨ha,hb,_⟩ := candidate_range d.fit hr hk hA hl hu hs a
  have hc : Real.exp y / Tangent.Radii.radius N A θ i ≤ A^f := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (Nat.floor_le s.pos.le) f)
    rw [div_le_iff₀ (d.fit.pos he),mul_comm]
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hn) f)).mp ha
  have hX' := hX.global
  have hscale := (balancing_norm (w:=w) s.pos.le hv₀).trans hX'
  exact h₁ d hr hw' hv X hX' hscale hk hi (t.panel a) hZ
    (one_le_pow₀ (d.fit.positive.le.trans d.fit.low)) hl hc hb p hd

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialMotion7Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} {d : Board s w N θ M}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
variable {K₂ Z y : ℝ} {hk : k < endIndex}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
variable {X : TangentV} {r κ : ℝ} {e : s.Shot y} {g : TrueRule q}
local notation "σ₀" => scaling w A (r₀) X
open Tangent.Match

theorem trial_earlier_drift_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Alarm.Family m) (hh : 103 < m.H)
    (B M K₂ θ Z : ℝ) (n : ℕ) (g : EarlierDrift) (hZ : 30 ≤ Z) :
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → w ∈ Plate β J A → -w.1 = A → Trajectory.Body.Safe β (2*J) A w.2.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
      ∀ (X : TangentV) (e : s.Shot y) {g₀ : TrueRule q} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) {H : ℝ},
      TrialBudget s w (Tangent.Radii.radius N A θ 0) X H →
      ∀ (p : PT) {R U : ℝ}, Real.exp y ≤ R → R ≤ U → DriftCover g t p R U H := by
  filter_upwards [earlier_drift_boundary_height W φ m B family g.hκ M,
    earlier_drift_residual W φ m B M K₂ θ Z n g hZ,
    eventually_ge_atTop (10:ℝ),reserve_even (by decide : 0 < 128) W φ m B hh]
    with N h₁ h₂ h₃ h₄
  intro A C y J s w d k hk hr hplate hw hx hl hu hs X e g₀ t H hX p R U hR hU
  have hH := hX.nn
  by_cases hv₀ : forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0
  · exact earlier_drift_idle t p hH hv₀
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hres : d.ThermalReserve 256 := h₄ d hw' hv
  obtain ⟨hfee,Y,hY,hy⟩ := h₂ d hk hr hres hl hu hs X e t
  refine earlier_drift_pack t p (hX.scale hv₀) ?_
  intro a i he'
  
  have hi : i ≤ k := candidate_le _
  have he := hi.trans hk.le
  let f := largePower θ (chosenPower Z) (2*n)
  have hA := h₃.trans d.fit.low
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (d.fit.positive.le.trans d.fit.low)
  obtain ⟨ha,hb,_⟩ := candidate_range d.fit hr hk hA hl hu hs a
  have hc : Real.exp y / Tangent.Radii.radius N A θ i ≤ A^f := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (Nat.floor_le s.pos.le) f)
    rw [div_le_iff₀ (d.fit.pos he),mul_comm]
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hn) f)).mp ha
  have hX' := hX.global
  have hscale := (balancing_norm (w:=w) s.pos.le hv₀).trans hX'
  have hidx := (d.level_le hk.le hi hr).trans (d.shot_between hk hl hu).2.1
  let hp := t.panel a
  have hY₀ : 1 ≤ A^f := one_le_pow₀ (d.fit.positive.le.trans d.fit.low)
  have hpr := earlier_pair_rms hp.joint (fun u => hp.read_height u hk.le hH hY₀ hl hc)
    p (Real.exp_pos y) g.hκ
  have hm : 1 ≤ R/Real.exp y := (one_le_div (Real.exp_pos _)).mpr hR
  have hmu : R/Real.exp y*Real.exp y ≤ U :=
    (div_mul_cancel₀ _ (Real.exp_pos _).ne').le.trans hU
  have hw₀ := h₁ d hr hplate hv X hX' hscale hk hi hZ hY₀ hl hc hb p hm hmu
  have hμ := (OffBall.rawInfo W (testing U p.1)).le
  refine ⟨hidx,earlier_drift_side (g:=g) (n:=f) (e:=e) hp t.slender hidx p
    ((Real.exp_pos _).le.trans hR) ((d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH))
    (Twin.first ν₀ hμ) (Twin.second ν₀ hμ) hY ?_ (hfee a) hpr hw₀⟩
  exact hy.mono fun z hz => hz a

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierTrialMotion8Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)
open Alarm.OffBall Alarm.Selection Shot
variable {K₀ : ℝ}
variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
variable {F c ξ U₀ : ℝ} {d}
variable {V : Input} {γ η Z E K' : ℝ} {e}
variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}
variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}
open scoped ProbabilityTheory

theorem trial_jump_far_rows (family : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hc : RestartCover W φ m B K)
    (hK : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧
    ∀ M : ℝ, ∃ E : ℝ, 16 ≤ E ∧
    ∀ᶠ N in atTop, ∀ {A θ C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
      TrialBudget s (-A,x,0) (Tangent.Radii.radius N A θ 0) X H →
      d.JumpFar e X k H K₀ E δ γ := by
  obtain ⟨δ,hδ₁,D₁,hD₁,h₁⟩ := jump_linear_distance W φ m B family (by decide : 0 < 64)
  obtain ⟨γ,hγ,h₂⟩ := earlier_linear_locality W φ m B family (by decide : 0 < 64)
  have ht := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [jump_safe family hh hb hδ hβ ht hc hK] with R hs
  filter_upwards [hs] with J hs
  refine ⟨δ,γ,hδ₁,hγ,?_⟩
  intro M
  obtain ⟨D₂,hD₂,h₂⟩ := h₂ |M|
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),?_⟩
  filter_upwards [hs,h₁,h₂,jump_global_moments W φ m B hh,trial_jump_global_moments W φ m B hh,eventually_ge_atTop (64:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hs h₁ h₂ hg₀ hg hN hlog
  intro A θ C x s d hr hx hrun k hk y hl hu e X H hX l hl₁ hl₂ p V u hu₀
  obtain ⟨hplate,hpos,hsize⟩ := d.earlier_board_strength hx
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hpos]
    nlinarith only [hsize,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  have hA : 1 ≤ A := by linarith only [hN.trans d.fit.low]
  have hH := hX.nn
  have hmajor := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  by_cases hzero : forward (Tangent.Radii.radius N A θ 0) x.2.1 X = 0
  · have hb := hg₀ d hw hv X (H:=0) (by
      change ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ 0
      rw [hzero,norm_zero]) hl₂ e p
    rw [mul_zero] at hb
    have hb' : Bound ν₀ 128 V 0 := hb.limit (by decide)
    constructor
    · intro _
      exact hb'.mono (by positivity)
    intro U _
    exact (Twin.jump_cond_cost (rawInfo W (testing U p.1)).le hb').mono (by rw [mul_zero]; positivity)
  have hX' := hX.global
  have hscale : scaling (-A,x,0) A (Tangent.Radii.radius N A θ 0) X ≤ Real.exp (13*A)*H :=
    (balancing_norm (w:=(-A,x,0)) s.pos.le hzero).trans hX'
  have hj := (d.earlier_shot_horizon e hβ hk hl hu).2.2
  have hy := Real.exp_le_exp.mp
    ((d.origin_radius_lower hlog).trans ((d.fit.site_le hr (Nat.zero_le k) hk.le).trans hl))
  have hr' (i : ℕ) (hi : i < l) : Tangent.Radii.radius N A θ i ≤ Real.exp y :=
    (d.fit.site_le hr (by omega : i ≤ k) hk.le).trans hl
  have h₃ := (mul_le_mul_of_nonneg_right (le_max_left D₁ D₂) s.pos.le).trans hu₀
  have h₄ := (mul_le_mul_of_nonneg_right (le_max_right D₁ D₂) s.pos.le).trans hu₀
  have h₅ := hs d hx hrun e
  have h₆ := hg d hw hv X hX hl₂ e p
  have h₇ := d.room.self_of_nhds.safe_meas e.bound
  constructor
  · intro hsep
    refine (Twin.jump_transfer (a:=0) (rawInfo W (testing 0 p.1)).le hA hH h₇ h₅ h₆).1 ?_
    exact h₁ d hw hv X hX' hscale hl₂ hj e.arc p u h₃ hsep k hk.le
  intro U hU
  refine (Twin.jump_transfer (r:=0) (rawInfo W (testing U p.1)).le hA hH h₇ h₅ h₆).2 ?_
  obtain ⟨Y,hY,hY'⟩ := h₂ d le_rfl hr hplate hv X hX' hscale hl₂ hj e.arc hy hr' p u h₄ k hk.le
  exact ⟨_,hY.mono (rawInfo_mono (Metric.closedBall_subset_closedBall hU)) le_rfl,hY' _ (by decide)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end