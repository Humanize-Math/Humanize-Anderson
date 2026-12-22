import PaperAlignment.EarlierPanelWindows
import PaperAlignment.EarlierPanelPhysical
import PaperAlignment.EarlierJointPoint

/-! The actual supported row after removing the remaining insertion sum, before and after the current motion. -/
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


def EarlierRemainder {hk : k < endIndex} {e : s.Shot y} {g : TrueRule q} (_t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂)
    (D : Set (ℕ → Ω)) (κ η K₀ H : ℝ) :=
  ∀ (l : ℕ), k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex)
    (p : PT) (u : ℝ), 0 ≤ u → u*Real.exp y ≤ dist p.1 p.2 →
    let S := d.room.self_of_nhds.safe (s.grid.firstFace y)
    let L := d.motionAmount X H κ η (↑(2*((largePower θ (chosenPower Z) (2*n))+2):ℕ)) K₀ u k
    let P₀ := earlierPanelAmount g A n (largePower θ (chosenPower Z) (2*n)) u (d.paperMajor X H k) (H*Real.exp (-K₂*A))
    ∃ V : (ℕ → Ω) → ℝ, Bound ((ν₀).restrict S) 128 V (P₀+((↑(2*(2*n)+1:ℕ)):ℝ)*L) ∧
      ∀ᵐ z ∂((ν₀).restrict S), z ∈ d.good → z ∉ D →
      ∃ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
        Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        (∀ x, d.ChangeCells i hi X y n x z) ∧
        ‖d.rowEntry hl X e.bound e.arc p z + Reading.jump (d.point e) z
          (-(scaling w A (r₀) X) • d.changeSum y hi X z) p‖ ≤ V z

theorem earlier_panel_remainder {hk : k < endIndex} {e : s.Shot y} {g : TrueRule q} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂)
    {D : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ}
    (h : d.NearWindow e k ((largePower θ (chosenPower Z) (2*n))+2) κ η K₀)
    (hX : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H)
    (hr : ∀ a : Fin (2*(2*n)+1), Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad (candidate θ (chosenPower Z) k a))
    (hf : ∀ (p : PT) {u : ℝ}, u*Real.exp y ≤ dist p.1 p.2 → EarlierSupported t p u H)
    (hs : SimultaneousPoint D t Y) : EarlierRemainder t D κ η K₀ H := by
  intro l hl hl' hl₀ p u hu hd S L P₀
  obtain ⟨V,hV,hv⟩ := hf p hd
  obtain ⟨U,hU,hu'⟩ := earlier_window_sum hk hl hl' h hX hr p hu hd
  obtain ⟨F,hF,hf⟩ := hs
  have hm := d.room.self_of_nhds.safe_meas e.bound
  refine ⟨_,(hV.mono_measure Measure.restrict_le_self).add hU (by decide),?_⟩
  filter_upwards [ae_restrict_of_ae hF,ae_restrict_of_ae hv,ae_restrict_mem hm]
    with z hf' hv' hz hg hn
  obtain ⟨a,hal,hau,hc,hv⟩ := hf z z hf' hf' hg hg hn hn hz hz p
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have hx := hv z (.inl rfl)
  refine ⟨a,hal,hau,hx.2.1,?_⟩
  rw [rowEntry,d.runningRow_block]
  change ‖Reading.report (d.point e).positive (d.pointRow e hl₀ X z) p +
    Reading.jump (d.point e) z (-(scaling w A (r₀) X) • d.changeSum y (hi.trans hk.le) X z) p‖ ≤ V z + U z
  rw [hx.2.2.2.1 l (hi.trans hl) hl₀,add_right_comm,sub_add_cancel]
  exact (norm_add_le _ _).trans (add_le_add (hv' a hg z hc) (hu' z a))

#print axioms earlier_panel_remainder
end Board
end Gauge
end Critical.Shield.Method.Vary