import PaperAlignment.EarlierUniPinnedPairs
import PaperAlignment.EarlierUniPinnedBare

/-! Pass from local noise restrictions to a deterministic statement for every admissible pair. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPinnedEventUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Alarm.OffBall Alarm.Selection
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {σ D γ η Z δ₀ P₀ B₀ δ χ D₅ K₂ H : ℝ} {a b₀ g : EarlierDrift}
variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {rule : BriefRule q hσ} {ρ c : ℕ}
variable {Λ Λ' Δ Δ' Δ'' : Set (ℕ → Ω)} {e} {d} {X : TangentV} {err : (ℕ → Ω) → ℝ}
variable {S : Set (ℕ → Ω)}
theorem pinned_good_twins {hk : k < endIndex}
    (h : d.PinnedClipTwins hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ Δ Δ' Δ'' err) :
    let E := (d.uniGood Λ Λ' Δ Δ' Δ'')ᶜ
    d.PinnedClipTwins hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ E E E err := by
  intro E p U hu hd
  filter_upwards [h p hu hd] with z hz _ _ h₁ h₂ _ _ _ _
  have hx : z.1 ∈ d.uniGood Λ Λ' Δ Δ' Δ'' := not_not.mp h₁
  have hy : z.2 ∈ d.uniGood Λ Λ' Δ Δ' Δ'' := not_not.mp h₂
  exact hz hx.1.1.1.1.1 hy.1.1.1.1.1 hx.1.1.2 hy.1.1.2 hx.1.2 hy.1.2 hx.2 hy.2


theorem pinned_full_event {U : ℝ} {x : UnitTorus} {Q : ((ℕ → Ω) × (ℕ → Ω)) → Prop}
    (hS : MeasurableSet S)
    (h : ∀ᶠ p in Room.pinned W (testing U x), p.1 ∈ S → p.2 ∈ S → Q p) :
    ∃ T : Set (ℕ → Ω), MeasurableSet T ∧ T ⊆ S ∧ (ν₀).real Tᶜ ≤ (ν₀).real Sᶜ ∧
      ∀ z ∈ T, ∀ z' ∈ T, rawRead W (testing U x) z = rawRead W (testing U x) z' → Q (z,z') := by
  obtain ⟨F,hm,hnull,hf⟩ := pin_fiber W (testing U x) h
  refine ⟨S ∩ Fᶜ,hS.inter hm.compl,Set.inter_subset_left,?_,?_⟩
  · have hs : (S ∩ Fᶜ)ᶜ ⊆ Sᶜ ∪ F := by tauto_set
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
    have hf : (ν₀).real F = 0 := by rw [Measure.real,hnull,ENNReal.toReal_zero]
    rw [hf,add_zero]
  intro z hz z' hz' he
  exact hf z hz.2 z' hz'.2 he hz.1 hz'.1

def PinnedPointwise (d : Board s w N θ M) (hk : k < endIndex) (e : s.Shot y) (X : TangentV)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (rule : BriefRule q hσ) (b₀ a g : EarlierDrift)
    (n c : ℕ) (Z P₁ B δ₀ δ χ D₅ : ℝ) (S : Set (ℕ → Ω))
    (err : (ℕ → Ω) → ℝ) :=
  ∀ (p : PT) {U : ℝ}, D₅*Real.exp y ≤ U → dist p.1 p.2 ≤ U/960 →
    ∃ T : Set (ℕ → Ω), MeasurableSet T ∧ T ⊆ S ∧ (ν₀).real Tᶜ ≤ (ν₀).real Sᶜ ∧
    ∀ z ∈ T, ∀ z' ∈ T, rawRead W (testing U p.1) z = rawRead W (testing U p.1) z' →
      ∃ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
        let f := largePower θ (chosenPower Z) (2*n)
        Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        d.UniVisible hi e X z uσ p rule a n f c δ₀ P₁ (err z) ∧
        d.UniVisible hi e X z' uσ p rule a n f c δ₀ P₁ (err z') ∧
        d.UniRecordPair hi e X z z' hσ uσ p b₀ a g f c B δ₀ δ
          (Real.exp (-(χ*(U/Real.exp y)))) err


theorem pinned_pointwise {hk : k < endIndex}
    (hS : MeasurableSet S) (hs : S ⊆ d.good)
    (h : d.PinnedClipTwins hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ Sᶜ Sᶜ Sᶜ err) :
    d.UniClipTwins hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ Sᶜ Sᶜ Sᶜ err ∧
    d.PinnedPointwise hk e X hσ uσ rule b₀ a g n c Z P₀ B₀ δ₀ δ χ D₅ S err := by
  refine ⟨fun p {_} hu hd => pin_twins W _ (h p hu hd),?_⟩
  intro p U hu hd
  let Q : ((ℕ → Ω) × (ℕ → Ω)) → Prop := fun z =>
      ∃ j : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k j
        let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) j.val).trans hk.le
        let f := largePower θ (chosenPower Z) (2*n)
        Real.exp y/(n₀)^f ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
        d.UniVisible hi e X z.1 uσ p rule a n f c δ₀ P₀ (err z.1) ∧
        d.UniVisible hi e X z.2 uσ p rule a n f c δ₀ P₀ (err z.2) ∧
        d.UniRecordPair hi e X z.1 z.2 hσ uσ p b₀ a g f c B₀ δ₀ δ
          (Real.exp (-(χ*(U/Real.exp y)))) err
  apply pinned_full_event (W:=W) (x:=p.1) (U:=U) (Q:=Q) hS
  filter_upwards [h p hu hd] with z hz h₁ h₂
  have h₁' : z.1 ∉ Sᶜ := not_not.mpr h₁
  have h₂' : z.2 ∉ Sᶜ := not_not.mpr h₂
  exact hz (hs h₁) (hs h₂) h₁' h₂' h₁' h₂' h₁' h₂'

def PinnedBarePair (d : Board s w N θ M) (e : s.Shot y) (hσ : 0 < σ) (ρ c : ℕ)
    (X : TangentV) (S : Set (ℕ → Ω)) (H η D K₂ : ℝ) :=
  ∀ (p : PT) {U : ℝ}, D*Real.exp y ≤ U →
    ∃ Y : ((ℕ → Ω) × (ℕ → Ω)) → ℝ,
      Bound (twins W (testing U p.1)) ρ Y
        (((n₀)^c*Real.exp (-(η*(U/Real.exp y)))+Real.exp (-K₂*(n₀)))*H) ∧
      ∃ T : Set (ℕ → Ω), MeasurableSet T ∧ T ⊆ S ∧ (ν₀).real Tᶜ ≤ (ν₀).real Sᶜ ∧
      ∀ z ∈ T, ∀ z' ∈ T, rawRead W (testing U p.1) z = rawRead W (testing U p.1) z' →
        let L := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
        ‖L z-L z'‖ ≤ Y (z,z')

theorem pinned_bare_pair (hS : MeasurableSet S)
    (hs : S ⊆ d.room.self_of_nhds.safe (s.grid.firstFace y))
    (h : d.PinnedInitial e hσ ρ c X Sᶜ Sᶜ H γ η D K₂) :
    d.UniInitial e hσ ρ c X Sᶜ Sᶜ H γ η D K₂ ∧ d.PinnedBarePair e hσ ρ c X S H η D K₂ := by
  refine ⟨⟨h.1,?_⟩,?_⟩
  · intro p U hu
    obtain ⟨Y,hY,hf⟩ := h.2 p hu
    exact ⟨Y,hY,pin_twins W _ hf⟩
  intro p U hu
  obtain ⟨Y,hY,hf⟩ := h.2 p hu
  let L := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
  refine ⟨Y,hY,pinned_full_event (W:=W) (x:=p.1) (U:=U) (Q:=fun z => ‖L z.1-L z.2‖ ≤ Y z) hS ?_⟩
  filter_upwards [hf] with z hz h₁ h₂
  have h₁' : z.1 ∉ Sᶜ := not_not.mpr h₁
  have h₂' : z.2 ∉ Sᶜ := not_not.mpr h₂
  exact hz h₁' h₂' h₁' h₂' (hs h₁) (hs h₂)


end Board
end Gauge
end Critical.Shield.Method.Vary
end