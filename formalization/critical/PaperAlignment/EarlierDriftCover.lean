import PaperAlignment.EarlierDriftSide
import PaperAlignment.EarlierDriftResidual
import PaperAlignment.EarlierPanelIdle

/-! Controlling all old candidate boundaries by one two-sample envelope. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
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




open Shot
variable {g : EarlierDrift} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator


open Tangent.Match Alarm.OffBall
variable {U H : ℝ} {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
local notation "Pairs" => ((ℕ → Ω) × (ℕ → Ω))

def driftAmount (g : EarlierDrift) (A : ℝ) (n f : ℕ) (u H ε : ℝ) :=
  (↑(2*(2*n)+1:ℕ))*driftPrice g A f u H ε

def DriftCover (g : EarlierDrift) {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (_t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT) (R U H : ℝ) : Prop :=
  let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
  let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
  ∃ V : Pairs → ℝ, Bound μ 128 V
    (driftAmount g A n (largePower θ (chosenPower Z) (2*n)) (R/Real.exp y)
      (d.paperMajor X H k) (H*Real.exp (-K₂*A))) ∧
    ∀ᵐ z ∂μ, ∀ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      ∀ hl : (ind i) ≤ s.grid.firstFace y,
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
        g.columns d.room.self_of_nhds hl e.bound (s.scheduled d.fit d.small hi).arc e.arc R u z.1 z.2) →
      ‖d.pointOld e hi X z.1 p - d.pointOld e hi X z.2 p‖ ≤ V z

theorem earlier_drift_idle {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT)
    (hH : 0 ≤ H) (hv : forward (r₀) w.2.1.2.1 X = 0) : DriftCover g t p R U H := by
  have hh := (d.charge_nn hk.le X).trans (d.charge_le_paperMajor hk.le X hH)
  have hc := radialCost_nn (half_pos g.hκ)
  have hc' := radialCost_nn g.hκ
  have hA := s.pos
  refine ⟨_,(Bound.zero (H:=ℝ)).mono ?_,?_⟩
  · unfold driftAmount driftPrice driftHeight driftDifference
    positivity
  let I := Fin (2*(2*n)+1)
  have hi (a : I) : candidate θ (chosenPower Z) k a ≤ endIndex :=
    (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
  have hm := (rawInfo W (testing U p.1)).le
  have h := ae_all_iff.mpr (fun a : I => d.prior_idle (hi a) (hi a) hv)
  filter_upwards [ae_restrict_of_ae ((Twin.first ν₀ hm).quasiMeasurePreserving.ae h),
      ae_restrict_of_ae ((Twin.second ν₀ hm).quasiMeasurePreserving.ae h)] with z hz hz' a j hj _ _
  refine (norm_sub_le _ _).trans ?_
  rw [d.point_norm e hj X z.1 p,d.point_norm e hj X z.2 p,hz a,hz' a]
  simp

theorem earlier_drift_pack {hk : k < endIndex} {e : s.Shot y} {g₀ : TrueRule q}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g₀ K₂) (p : PT)
    (hσ : (scaling w A (r₀) X) ≤ H) :
    (∀ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      ∃ hl : (ind i) ≤ s.grid.firstFace y,
      let S := d.room.self_of_nhds.safe (ind i)
      let μ := (twins W (testing U p.1)).restrict (S ×ˢ S)
      ∃ V : Pairs → ℝ, Bound μ 128 V
        (driftPrice g A (largePower θ (chosenPower Z) (2*n)) (R/Real.exp y) (d.paperMajor X H k)
          ((scaling w A (r₀) X)*Real.exp (-K₂*A))) ∧
        ∀ᵐ z ∂μ, (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          g.columns d.room.self_of_nhds hl e.bound (s.scheduled d.fit d.small hi).arc e.arc R u z.1 z.2) →
          ‖d.pointOld e hi X z.1 p - d.pointOld e hi X z.2 p‖ ≤ V z) →
    DriftCover g t p R U H := by
  intro h
  unfold DriftCover
  intro S μ
  let I := Fin (2*(2*n)+1)
  choose hl V hV hv using h
  have hm (a : I) : μ ≤ (twins W (testing U p.1)).restrict
      (d.room.self_of_nhds.safe (ind (candidate θ (chosenPower Z) k a)) ×ˢ
       d.room.self_of_nhds.safe (ind (candidate θ (chosenPower Z) k a))) := by
    refine Measure.restrict_mono ?_ le_rfl
    intro z hz
    exact ⟨Shot.later_safe (h₀) (hl a) hz.1,Shot.later_safe (h₀) (hl a) hz.2⟩
  have hV' := Bound.uniform_sum (T:=fun a z => ‖V a z‖) (by decide)
    Finset.univ (fun a _ => ((hV a).mono_measure (hm a)).norm)
  rw [Finset.card_univ,Fintype.card_fin] at hV'
  refine ⟨_,hV'.mono ?_,?_⟩
  · unfold driftAmount driftPrice
    have hu := mul_le_mul_of_nonneg_right hσ (Real.exp_pos (-K₂*A)).le
    gcongr
  filter_upwards [ae_all_iff.mpr (fun a : I => (ae_mono (hm a)) (hv a))] with z hz a j hj hl' hcols
  exact ((hz a hcols).trans (le_abs_self (V a z))).trans
    (Finset.single_le_sum (f:=fun a => ‖V a z‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a))

end Board
end Gauge
end Critical.Shield.Method.Vary