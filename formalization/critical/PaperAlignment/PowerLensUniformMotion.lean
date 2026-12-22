import PaperAlignment.PowerLensUniformLinear
import PaperAlignment.PowerLensUniformGradient
import PaperAlignment.EarlierTrialMotion
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMotionsiEarlierTrialMotion0Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

theorem SensorSetup.width_motions_localized {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hK : 0 ≤ K₀) (hK' : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ →
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ γ ≤ κ ∧ ∀ M : ℝ, ∀ᶠ N in atTop, 4*(16*|M|+2) ≤ N^(θ/2) ∧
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
  filter_upwards [SensorSetup.width_unified g hsc hB family hT hh hδ hβ hgauge hK hK',
    SensorSetup.trial_earlier_paid g hsc hB family hT hh hδ hβ hgauge] with R hp hpaid
  filter_upwards [hp,hpaid] with J hp hpaid
  intro θ hθ
  obtain ⟨κ,γ,hκ,hγ,hγ',hp⟩ := hp hθ
  refine ⟨κ,γ,hκ,hγ,hγ',?_⟩
  intro M
  filter_upwards [hp M,hpaid hθ M,trial_earlier_motion_256 W φ m B hh,eventually_ge_atTop (64:ℝ),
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
local instance ulSuppiEarlierTrialMotion1Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

theorem SensorSetup.width_supp_motions {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hK : 0 ≤ K₀) (hK' : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ →
    ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ κ ∧ ∀ M : ℝ, ∀ᶠ N in atTop, 4*(16*|M|+2) ≤ N^(θ/2) ∧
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
  obtain ⟨α,D,hα,hD,hα'⟩ := uniform_interval_linear W φ m B family
  filter_upwards [SensorSetup.width_motions_localized g hsc hB family hT hh hδ hβ hgauge hK hK']
    with R hp
  filter_upwards [hp] with J hp
  intro θ hθ
  obtain ⟨κ,γ,hκ,hγ,hγ',hp⟩ := hp hθ
  have hD₀ : 0 < D := by linarith only [hD]
  let η := min α (min (γ/256) (1/D))
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ α := min_le_left _ _
  have hη₂ : η ≤ γ/256 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ 1/D := (min_le_right _ _).trans (min_le_right _ _)
  have hη₄ : η ≤ κ := by linarith only [hη₂,hγ',hγ]
  refine ⟨κ,η,hκ,hη,hη₄,?_⟩
  intro M
  filter_upwards [hp M,hα' |M|,earlier_motion_256 W φ m B hh,eventually_ge_atTop (64:ℝ),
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
local instance ulJumpiEarlierTrialMotion8Unit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

theorem width_jump_far_rows (family : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hc : RestartCover W φ m B K)
    (hK : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧
    ∃ E : ℝ, 16 ≤ E ∧ ∀ M : ℝ,
    ∀ᶠ N in atTop, ∀ {A θ C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
      TrialBudget s (-A,x,0) (Tangent.Radii.radius N A θ 0) X H →
      d.JumpFar e X k H K₀ E δ γ := by
  obtain ⟨δ,hδ₁,D₁,hD₁,h₁⟩ := jump_linear_distance W φ m B family (by decide : 0 < 64)
  obtain ⟨γ,D₂,hγ,hD₂,h₂⟩ := uniform_linear_locality W φ m B family (by decide : 0 < 64)
  have ht := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [jump_safe family hh hb hδ hβ ht hc hK] with R hs
  filter_upwards [hs] with J hs
  refine ⟨δ,γ,hδ₁,hγ,?_⟩
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),?_⟩
  intro M
  filter_upwards [hs,h₁,h₂ |M|,jump_global_moments W φ m B hh,trial_jump_global_moments W φ m B hh,eventually_ge_atTop (64:ℝ),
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

