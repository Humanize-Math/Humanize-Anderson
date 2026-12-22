import PaperAlignment.EarlierProbeCenter

/-! Initial full rows including any of the earlier motions up to the end of the observation block. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierProbeRowsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def EarlierFirstRows (e : s.Shot y) (D E : Set (ℕ → Ω)) (a : PulseInitial q)
    (k f g : ℕ) (κ η K₀ U R δ S : ℝ) :=
  ∀ (l : ℕ), l ≤ k+1 → ∀ (hl : l ≤ endIndex)
    (X : TangentV) {H : ℝ}, ‖forward (r₀) w.2.1.2.1 X‖ ≤ H →
    ∀ (v : PT) (u : ℝ), 0 ≤ u → u*Real.exp y ≤ U →
    (motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y+motionWindow M N θ*rad j ≤ U) →
    let T := d.rowEntry hl X e.bound e.arc v
    let A₀ := d.room.self_of_nhds.safe (s.grid.firstFace y)
    let μ := (twins W (testing U v.1)).restrict (A₀ ×ˢ A₀)
    let L := d.motionAmount X H κ η (↑(2*f:ℕ)) K₀ u k
    ∃ V : Pairs → ℝ, Bound μ 128 V (d.earlierFirstAmount e X a k f g H κ η K₀ δ R S v+2*L) ∧
      ∀ᵐ b ∂μ, b.1 ∉ D → b.2 ∉ D → b.1 ∉ E → b.2 ∉ E → ‖T b.1 - T b.2‖ ≤ V b

theorem earlier_first_rows
    (h : ∀ x, d.EarlierFirstTwins e D' E' x 128 U₀ R δ S)
    (hb : d.BareObservation e D' n Y₀)
    (hs : d.EarlierStartRows e a k f g κ η K₀)
    (hm : d.NearWindow e k f κ η K₀) (hcut : Real.exp y ≤ (⌊A⌋₊:ℝ)^f * (r₀))
    (hR : 0 ≤ R) :
    d.EarlierFirstRows e D' E' a k f g κ η K₀ U₀ R δ S := by
  intro l hl hl' X H hx v u hu hU hw T A₀ μ L
  obtain ⟨V,hV,hv⟩ := earlier_first_center v (h v.1) hb hx hs hR
  have hc := (rawInfo W (testing U₀ v.1)).le
  have hA := (h₀).safe_meas e.bound
  have hd := hm X hx 0 (Nat.zero_le _) hcut l (Finset.mem_Icc.mpr ⟨Nat.zero_le _,hl⟩)
  obtain ⟨Y,hY,hy⟩ := (hd v u hu).2 U₀ hU (fun ha j hj => hw ha j (Finset.mem_Ico.mp hj).2)
  have he : Capped μ 128 (fun z =>
      d.annularEntry e 0 l X v z.1 - d.annularEntry e 0 l X v z.2) (2*L) := by
    refine (cap_on_twins (Twin.first ν₀ hc) (Twin.second ν₀ hc) hA hy.capped).major ?_
    filter_upwards [ae_restrict_of_ae (Twin.same ν₀ hc hY)] with z hz
    rw [hz,sub_sub_sub_cancel_right]
  obtain ⟨W₀,hW,hw'⟩ := he
  refine ⟨_,hV.add hW (by decide),?_⟩
  have heq := d.annularEntry_eq e (Nat.zero_le _) hl' X v
  filter_upwards [hv,hw',ae_restrict_of_ae ((Twin.first ν₀ hc).quasiMeasurePreserving.ae heq),
    ae_restrict_of_ae ((Twin.second ν₀ hc).quasiMeasurePreserving.ae heq)] with b hb ht h₁ h₂ h₃ h₄ h₅ h₆
  have hh := (norm_add_le _ _).trans (add_le_add (hb h₃ h₄ h₅ h₆) ht)
  rw [h₁,h₂] at hh
  refine le_trans (le_of_eq ?_) hh
  exact congrArg norm (by unfold T; abel)

#print axioms earlier_first_rows
end Board
end Gauge
end Critical.Shield.Method.Vary