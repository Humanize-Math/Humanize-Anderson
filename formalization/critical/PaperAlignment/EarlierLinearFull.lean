import PaperAlignment.EarlierLinearBound
import PaperAlignment.EarlierNearLocal

/-! The near-motion summands of T:supp on any physical interval and at every separation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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

theorem SensorSetup.earlier_supp_motions {K u : ℝ} (g : SensorSetup W φ m B K u)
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
        ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
      ∀ {i k l : ℕ}, i ≤ k → k ≤ Tangent.Radii.count N A θ → l ≤ Tangent.Radii.count N A θ →
        Tangent.Radii.radius N A θ l ≤ Real.exp y →
        (∀ j < k, Tangent.Radii.radius N A θ j ≤ Real.exp y) →
        ∀ {Z : ℝ}, 0 ≤ Z →
          (∀ j ∈ Finset.Ico i k, Real.exp y / Tangent.Radii.radius N A θ j ≤ N^Z) →
          d.MotionFull e i k l X H κ η Z K₀ := by
  obtain ⟨α,hα,hα'⟩ := earlier_interval_linear W φ m B family
  filter_upwards [SensorSetup.earlier_motions_localized g hsc hB family hT hh hδ hβ hgauge hK hK']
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
  have hH := (norm_nonneg _).trans hX
  have hX' := hX.trans (le_mul_of_one_le_left hH (Real.one_le_exp_iff.mpr
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 13) s.pos.le)))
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

#print axioms SensorSetup.earlier_supp_motions
end Board
end Gauge
end Critical.Shield.Method.Vary