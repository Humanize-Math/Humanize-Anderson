import PaperAlignment.EarlierJointPoint
import PaperAlignment.EarlierLinearInsertions

/-! A common choice in the physical resampling law, including the coefficient gain and the intermediate insertions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000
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

open Shot

def JointCompare (D : Set (ℕ → Ω)) {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : TrueRule q} {K₂ : ℝ}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (Y : (ℕ → Ω) → ℝ)
    (x : UnitTorus) (R : ℝ) : Prop :=
  ∀ᵐ pair ∂twins W (testing R x),
    let z := pair.1
    let z' := pair.2
    z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D →
    z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    z' ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ p : PT, ∃ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      let r := Real.exp y
      let C' := pulsePrice (d.point e).S (d.site hi).S (g.L*A^2) A g.κ
      Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      (∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z') ∧
      d.MirroredInputs (y:=y) hi X x R z z' ∧
      (∀ v, v = z ∨ v = z' →
        (∃ V : PT → ℂ, PriceKernel p r g.κ
            ((legMass g.hκ*g.L)^2 * A^((largePower θ (chosenPower Z) (2*n))*2*5+6)) V ∧
          ‖d.pointOld e hi X v p - ∫ u, V u * Reading.report (d.site hi).positive
            (d.current hi hi X v) u ∂ν₂‖ ≤ scaling w A (r₀) X * Y v) ∧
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
            (C' * (t.panel a).sum x r g.κ v + t.error v)) ∧
      (dist x p.1 ≤ R/240 → dist x p.2 ≤ R/240 →
      let b := d.site hi
      let a := d.point e
      let input (u : UnitTorus) := returned a b z' (normalPulse a u)
      let T := d.current hi hi X
      let tensorTerm := ((a.S^3*b.base^2:ℝ):ℂ)*⟪input p.1,(T z-T z') (input p.2)⟫_ℂ
      let fee := ((legMass g.hκ*g.L)^2 * A^((largePower θ (chosenPower Z) (2*n))*2*5+6))*Real.exp (-(g.α*(R/Real.exp y)))
      ∃ V U : PT → ℂ, PriceKernel p (Real.exp y) g.κ fee V ∧ PriceKernel p (Real.exp y) g.κ fee U ∧
        ‖d.pointOld e hi X z p - d.pointOld e hi X z' p - tensorTerm -
          ((∫ u, V u * Reading.report b.positive (T z) u ∂ν₂) +
          (∫ u, U u * Reading.report b.positive (T z) u ∂ν₂))‖ ≤
          2*(pulseLoss a.S b.S (g.L*A^2) A g.γ*(b.S*‖T z‖)))

theorem joint_compare {D : Set (ℕ → Ω)} {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : TrueRule q} {K₂ : ℝ}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂) (Y : (ℕ → Ω) → ℝ)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : SimultaneousPoint D t Y) (x : UnitTorus) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ᵐ z ∂twins W (testing R x), z.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        z.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ (i : ℕ) (hi : i ≤ endIndex), rad i ≤ Real.exp y →
          d.MirroredInputs (y:=y) hi X x R z.1 z.2) :
    JointCompare D t Y x R := by
  obtain ⟨P₀,hp,h⟩ := h
  let hm := (OffBall.rawInfo W (testing R x)).le
  unfold JointCompare
  filter_upwards [hs,(Twin.first ν₀ hm).quasiMeasurePreserving.ae hp,
    (Twin.second ν₀ hm).quasiMeasurePreserving.ae hp] with pair hs h₁ h₂
  let z := pair.1
  let z' := pair.2
  dsimp only
  intro hz hz' hd hd' hs₁ hs₂ p
  obtain ⟨a,hal,hau,hc,hv⟩ := h z z' h₁ h₂ hz hz' hd hd' hs₁ hs₂ p
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  have hi' := hi.trans hk.le
  have hi'' := (d.level_le hk.le hi hr).trans (d.shot_between hk hl hu).2.1
  have hh := hs hs₁ hs₂ i hi' ((d.fit.site_le hr hi hk.le).trans hl)
  refine ⟨a,hal,hau,hc,hh,hv,?_⟩
  intro hx hx'
  refine compare_selected_earlier t hr hA hZ hl hu a hal hau hc ?_ x R hR hx hx'
    (hh.1 _ le_rfl) (hh.1 _ hi'')
  intro v hw
  exact (hv v hw).2.2.1 p.1 (by simp)

#print axioms joint_compare
end Board
end Gauge
end Critical.Shield.Method.Vary