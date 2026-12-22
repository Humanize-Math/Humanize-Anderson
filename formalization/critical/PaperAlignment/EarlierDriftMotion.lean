import PaperAlignment.EarlierPanelWindows

/-! Controlling motion differences before or after a scheduled motion, for all choices of the common boundary. -/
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

theorem earlier_window_difference {e : s.Shot y} (hk : k < endIndex) {l : ℕ} (hl : k ≤ l) (hl' : l ≤ k+1)
    (h : d.NearWindow e k ((largePower θ (chosenPower Z) (2*n))+2) κ η K₀)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H)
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
    have hb := d.earlier_near_selected e hk h (hr a) hi X hX l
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