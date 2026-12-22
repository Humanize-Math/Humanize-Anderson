import PaperAlignment.EarlierStripCutRate
import PaperAlignment.EarlierJointAll

/-! Simultaneous genuine integrals at the same chosen boundary for both good configurations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierStripCutJoinUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5400000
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
variable {θ C : ℝ} {i j k l n f p : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces



variable {Z K₂ y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus



local notation "depth" => historyDepth θ (chosenPower Z) (2*n)



local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

def StripCutPoint (D : Set (ℕ → Ω)) {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : TrueRule q} {K₂ : ℝ} (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (Y : (ℕ → Ω) → ℝ) {δ : ℝ} (hδ : 0 < δ) : Prop :=
    ∃ P₀ : (ℕ → Ω) → Prop, (∀ᵐ z ∂ν₀, P₀ z) ∧ ∀ z z', P₀ z → P₀ z' → z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D →
    ∀ p : PT, ∃ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      let r := Real.exp y
      let C' := pulsePrice (d.point e).S (d.site hi).S (g.L*A^2) A g.κ
      Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z') ∧
      ∀ v, v = z ∨ v = z' →
        (d.StripCutAt hi e X g (largePower θ (chosenPower Z) (2*n)) hδ p v (Y v)) ∧
        (∀ x, d.ChangeCells i hi X y n x v) ∧
        (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          d.room.self_of_nhds.Vacant v u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
        (∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
          Reading.report (d.point e).positive (d.pointRow e hl X v) p =
          d.pointOld e hi X v p - Reading.jump (d.point e) v
            (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
            ∑ j ∈ Finset.Ico i l, Reading.report (d.point e).positive (d.pointMotion e j X v) p) ∧
        ∀ x : UnitTorus, dist p.1 x ≤ r → dist p.2 x ≤ r →
          ‖d.pointOld e hi X v p‖ ≤ scaling w A (r₀) X *
            (C' * (t.panel a).sum x r g.κ v + t.error v)



theorem strip_cut_point {D : Set (ℕ → Ω)} {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : TrueRule q} {K₂ : ℝ}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (Y : (ℕ → Ω) → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hg : d.good ⊆ d.room.self_of_nhds.safe (ind (endIndex)))
    {U : (ℕ → Ω) → ℝ} (ht : SimultaneousPoint D t U) (hY : ∀ᵐ z ∂ν₀,
        ∀ a : Fin (2*(2*n)+1),
        let i := candidate θ (chosenPower Z) k a
        let hi : i ≤ endIndex := (candidate_le _).trans hk.le
        z ∈ d.good → ∀ (z' : ℕ → Ω) (p : PT),
        (∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z') →
        d.StripCutAt hi e X g (largePower θ (chosenPower Z) (2*n)) hδ p z (Y z)) : StripCutPoint D t Y hδ := by
  unfold StripCutPoint
  obtain ⟨P₀,hp,h⟩ := ht
  refine ⟨_,hp.and hY,?_⟩
  intro z z' h₁ h₂ hz hz' hd hd' p
  have hs := Shot.later_safe d.room.self_of_nhds
    (((d.shot_between hk hl hu).2.2).trans (d.level_le le_rfl hk hr))
  obtain ⟨a,hal,hau,hc,hv⟩ := h z z' h₁.1 h₂.1 hz hz' hd hd' (hs (hg hz)) (hs (hg hz')) p
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have hi' := hi.trans_lt hk
  obtain ⟨_,hl',hu'⟩ := d.shot_between hk hl hu
  have hi'' := (d.level_le hk.le hi hr).trans hl'
  have hb := (d.point_ratios hi'.le e hA hZ hal hau).1
  have hh v (hw : v = z ∨ v = z') u (hm : u ∈ ({p.1,p.2} : Set UnitTorus)) :=
    d.point_vacant hi'.le hu hu' ((hv v hw).2.2.1 u hm)
  refine ⟨a,hal,hau,hc,?_⟩
  intro v hw
  refine ⟨?_,(hv v hw).2⟩
  rcases hw with hw|hw
  · rw [hw]
    exact h₁.2 a hz z' p hc
  rw [hw]
  apply h₂.2 a hz' z p
  intro u hm
  have H := g.solve d.room.self_of_nhds hi'' e.bound
    (s.scheduled d.fit d.small hi'.le).arc e.arc (by linarith only [hA]) t.slender hb u z'
    (hh z' (.inr rfl) u hm)
  exact ⟨H.1,fun x R hR hx => H.2 hR hx z (hh z (.inl rfl) u hm)⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end