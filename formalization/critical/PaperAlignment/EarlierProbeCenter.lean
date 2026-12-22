import PaperAlignment.EarlierProbeTwins
import PaperAlignment.EarlierStartRows

/-! Initial full row under two-sample resampling, with a far endpoint estimated by separation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbeCenterUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3700000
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





variable {x : UnitTorus} {z z' : ℕ → Ω} {I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))




variable {F c ξ U₀ : ℝ} {d}



variable {X : TangentV} {H η δ S : ℝ} {a : PulseInitial q} {g : ℕ} {e}
variable {D' E' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}
local notation "Pairs" => ((ℕ → Ω) × (ℕ → Ω))

variable (d) in
def earlierFirstAmount (e : s.Shot y) (X : TangentV) (a : PulseInitial q)
    (k f g : ℕ) (H κ η K₀ δ R S : ℝ) (p : PT) :=
  let u := R/240/Real.exp y
  let L := d.motionAmount X H κ η (↑(2*f:ℕ)) K₀ u k
  let P₀ := earlierStartCost a A (f*2+4) ((f*2+4)*g)*earlierStartFactor a u*
    (A^f*d.paperMajor X H k)
  if dist p.1 p.2 ≤ R/240 then
    S*shortSize s (forward (r₀) w.2.1.2.1 X)*earlierDecayFloor δ A (R/Real.exp y)
  else 2*(L+P₀)

theorem earlier_first_center (p : PT)
    (h : d.EarlierFirstTwins e D' E' p.1 128 U₀ R δ S)
    (hb : d.BareObservation e D' n Y₀)
    (hx : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H)
    (hs : d.EarlierStartRows e a k f g κ η K₀)
    (hR : 0 ≤ R) :
    let T := d.rowEntry (Nat.zero_le (endIndex)) X e.bound e.arc p
    let A₀ := (h₀).safe (obs)
    let μ := (twins W (testing U₀ p.1)).restrict (A₀ ×ˢ A₀)
    ∃ V : Pairs → ℝ,
      Bound μ 128 V (d.earlierFirstAmount e X a k f g H κ η K₀ δ R S p) ∧
      ∀ᵐ b ∂μ, b.1 ∉ D' → b.2 ∉ D' → b.1 ∉ E' → b.2 ∉ E' →
        ‖T b.1 - T b.2‖ ≤ V b := by
  intro T A₀ μ
  have hc := (rawInfo W (testing U₀ p.1)).le
  have hA := (h₀).safe_meas e.bound
  unfold earlierFirstAmount
  dsimp only
  split
  · rename_i hnear
    let V := forward (r₀) w.2.1.2.1 X
    obtain ⟨Y,hY,hy⟩ := h
    have hu := (hY.scale (shortSize s V)).scale (earlierDecayFloor δ A (R/obsR))
    rw [Real.norm_of_nonneg (shortSize_nn s V),
      Real.norm_of_nonneg (show 0 ≤ earlierDecayFloor δ A (R/obsR) from (Real.exp_pos _).le)] at hu
    refine ⟨_,(hu.mono_measure Measure.restrict_le_self).mono (le_of_eq (by unfold V; ring)),?_⟩
    have hT : ∀ᵐ z ∂ν₀, z ∈ A₀ → T z = d.earlierFirstEntry e V p z := by
      filter_upwards [hb.2 X] with z hz h₁
      unfold T rowEntry
      rw [d.runningRow_block]
      change Reading.report (obsA).positive (d.pointRow e (Nat.zero_le _) X z) p = _
      rw [((hz h₁).2 p).2 0 (Nat.zero_le _),Finset.Ico_self,Finset.sum_empty,add_zero]
      rfl
    filter_upwards [ae_restrict_of_ae (hy V),ae_restrict_mem (hA.prod hA),
      ae_restrict_of_ae ((Twin.first ν₀ hc).quasiMeasurePreserving.ae hT),
      ae_restrict_of_ae ((Twin.second ν₀ hc).quasiMeasurePreserving.ae hT)] with b hh ht h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁ ht.1,h₂ ht.2,norm_sub_rev]
    exact (hh h₃ h₄ h₅ h₆ ht.1 ht.2 p (by rw [dist_self]; positivity) hnear).trans_eq
      (by simp only [smul_eq_mul]; ring)
  rename_i hfar
  have hu : 0 ≤ R/240/Real.exp y := by positivity
  have hd : R/240/Real.exp y*Real.exp y ≤ dist p.1 p.2 := by
    rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']
    exact (not_le.mp hfar).le
  have hh := hs 0 (Nat.zero_le _) (Nat.zero_le _) X hx p hu hd
  obtain ⟨Y,hY,hy⟩ := cap_on_twins (Twin.first ν₀ hc) (Twin.second ν₀ hc) hA hh.capped
  exact ⟨Y,hY,hy.mono fun _ hv _ _ _ _ => hv⟩

end Board
end Gauge
end Critical.Shield.Method.Vary