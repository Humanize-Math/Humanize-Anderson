import PaperAlignment.PowerLensMildSignals
import PaperAlignment.EarlierBriefRecords
import PaperAlignment.PowerLensUniformGradient
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

set_option Elab.async false
theorem SensorSetup.mild_gradient {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ θ : ℝ}, 0 < δ → 0 < θ →
    ∃ κ > (0:ℝ), ∀ M : ℝ, ∀ᶠ N in atTop, Real.log N ≤ N^(θ/2) ∧
    ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ {y : ℝ} (e : s.Shot y),
      y ≤ -β*A → s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
      d.room.self_of_nhds.data.i.ε * φ.radius ≤ Real.exp y →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        d.MildMotionGradient e hσ (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) κ (x.2.1*N^δ) ∧
        ∀ (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
          ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ), d.MotionPaid hj X H := by
  filter_upwards [SensorSetup.earlier_paid g hsc hB family hT hh hδ hβ hgauge,
    Room.mild_joint_gradient hσ uσ g hB family hT hh hδ hβ] with R hp hg
  filter_upwards [hp,hg] with J hp hg
  intro δ θ hδ hθ
  obtain ⟨κ,hk,hg⟩ := hg hδ
  refine ⟨κ,hk,?_⟩
  intro M
  filter_upwards [hp hθ M,hg] with N hp hg
  refine ⟨hp.1,?_⟩
  intro A x s d hw hx hq hrun y e hy hi hφ
  let h := d.room.self_of_nhds
  obtain ⟨E,hE,hE',ha⟩ := hg d.fit.low d.fit.high h e hy hw hx hrun hφ
  refine ⟨E,hE,hE',?_,?_⟩
  · have hb := (ae_restrict_iff' (h.safe_meas e.bound)).mp
      (ha _ (Nat.lt_succ_of_le hi))
    filter_upwards [hb] with z hz hz'
    exact hz hz'.1 hz'.2
  intro X H hX j hj r hr b i
  exact hp.2 d hw hx hq hrun X hX hj hr b i

end Board
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

set_option Elab.async false
theorem SensorSetup.mild_unified {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) {K u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13)) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hK : 0 ≤ K₀) (hK' : 6*(K₀+2) ≤ historyExponent m) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ →
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ γ ≤ κ ∧ ∀ M : ℝ, ∀ᶠ N in atTop, Real.log N ≤ N^(θ/2) ∧
    ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      (-A,x,0) ∈ Plate β J A → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      Through (s.sample x) P (-β*A) (2*R) → ∀ {y : ℝ} (e : s.Shot y),
      y ≤ -β*A → s.grid.firstFace y ≤ s.grid.firstFace (-Critical.Budget.a*A) →
      d.room.self_of_nhds.data.i.ε * φ.radius ≤ Real.exp y →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        d.MildMotionGradient e hσ (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) κ (x.2.1*N^(1:ℝ)) ∧
        d.MildMotionTwin hσ e (d.room.self_of_nhds.safe (s.grid.firstFace y) ∩ Eᶜ) γ K₀ ∧
        ∀ (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x.2.1 X‖ ≤ H →
          ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ), d.MotionPaid hj X H := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  obtain ⟨ρ,hρ,hrate⟩ := Room.brief_motion_rates hσ uσ W φ m B family K K₀ hK
  filter_upwards [SensorSetup.mild_gradient hσ uσ g hsc hB family hT hh hδ hβ hgauge,
    ht.eventually (Room.brief_records hσ uσ g hB family hT hh hδ hβ)] with R hp hg
  filter_upwards [hp,ht.eventually hg] with J hp hg
  intro θ hθ
  obtain ⟨κ,hk,hp⟩ := hp (by unfold motionExponent; norm_num : 0 < motionExponent) hθ
  have ht' : (0:ℝ) < 1/64 := by norm_num
  obtain ⟨n,c₁,c,C,γ,hc₁,hc,hC,hγ,hγ',hm,hγm,hrec⟩ :=
    hg ht' (by norm_num) (lt_min hρ hk)
  let ξ := max 0 (historyExponent m+22)
  have hξ : 22 ≤ ξ := (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  have hξ' : 6*(K₀+2) ≤ ξ-21 := by
    linarith only [hK',show historyExponent m+22 ≤ ξ from le_max_right _ _]
  obtain ⟨T,hT'⟩ := eventually_atTop.mp (hrec.and (hrate n hc₁ hc hC hξ hξ' hγ
    (hγ'.trans (min_le_left _ _)) hm hγm ht' le_rfl (by norm_num : (16:ℝ)*(1/64) ≤ 1/4)))
  refine ⟨κ,γ,hk,hγ,hγ'.trans (min_le_right _ _),?_⟩
  intro M
  filter_upwards [hp M,eventually_ge_atTop (2:ℝ),eventually_ge_atTop T] with N hp hN hT
  refine ⟨hp.1,?_⟩
  intro A x s d hw hx hq hrun y e hy hi hφ
  let h := d.room.self_of_nhds
  let f := MarkSite.ofShot hB e hy
  have hs : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hw.2.2
    rwa [neg_neg] at hu
  obtain ⟨hrec,hrate⟩ := hT' A (hT.trans d.fit.low)
  obtain ⟨E,hE,hE',ha,hb⟩ := hp.2 d hw hx hq hrun e hy hi hφ
  obtain ⟨F,hF,hF',hf⟩ := hrec h f hy hs hrun
  refine ⟨E ∪ F,hE.union hF,(measureReal_union_le _ _).trans
    ((add_le_add hE' hF').trans_eq (two_mul _).symm),?_,?_,?_⟩
  · exact d.mild_gradient_mono e hσ hx.le ha fun _ hz => ⟨hz.1,fun k => hz.2 (.inl k)⟩
  · refine d.brief_motion_merge hσ e hB hy hN hx ?_ (hf _ (Nat.lt_succ_of_le hi)) (hrate h f hy hs)
    filter_upwards [ha] with z hz hsafe u t
    have hu := (hz hsafe).1 u t
    refine hu.trans (mul_le_of_le_one_right (by positivity) ?_)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity))
  intro X H hX j hj r hr b i
  exact hb X hX hj hr b i

end Board
end Gauge
end Critical.Shield.Method.Vary
end


