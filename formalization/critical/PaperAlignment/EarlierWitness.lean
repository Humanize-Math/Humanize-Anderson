import PaperAlignment.EarlierIntegrals
import PaperAlignment.EarlierComparison

/-! Comparison on the selected boundary, isolating the change of its input tensor. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3800000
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


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ}


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


local notation "UV" => UnitTorusL2

variable {K₂ Z : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "depth" => largePower θ (chosenPower Z) (2*n)

include P W in
theorem compare_selected_earlier {d : Board s w N θ M} {hk : k < endIndex} {e : s.Shot y} {X : TangentV} {g : TrueRule q}
    (t : TrueTable (Ω := Ω) (s := s) d hk e X Z n g K₂)
    (hr : Regime C N θ) (hA : 10 ≤ A) (hZ : 30 ≤ Z)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (index : Fin (2*(2*n)+1))
    {z z' : ℕ → Ω} {p : PT} :
    let i := candidate θ (chosenPower Z) k index
    let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) index.val).trans hk.le
    Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i → rad i ≤ Real.exp y/(n₀)^Z →
    (∀ u ∈ ({p.1,p.2} : Set UnitTorus), ColumnsAt (d:=d) e hi g u z z') →
    (∀ v, v = z ∨ v = z' →
      (d.room.self_of_nhds).Vacant v p.1 (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) →
    ∀ x : UnitTorus, ∀ R : ℝ, 0 ≤ R → dist x p.1 ≤ R/240 → dist x p.2 ≤ R/240 →
    (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
      s.potentialAt (s.grid.firstFace y) w z (v:UV) =
        s.potentialAt (s.grid.firstFace y) w z' (v:UV)) →
    (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
      s.potentialAt (ind i) w z (v:UV) = s.potentialAt (ind i) w z' (v:UV)) →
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
        2*(pulseLoss a.S b.S (g.L*A^2) A g.γ*(b.S*‖T z‖)) := by
  intro i hi hal hau hc hv x R hR hx hx' hj hi' b a input T tensorTerm fee
  have his : i ≤ k := candidate_le _
  obtain ⟨_,hl',hu'⟩ := shot_between (Ω:=Ω) (P:=P) (W:=W) (s:=s) (d:=d) hk hl hu
  have hi'' := (d.level_le hk.le his hr).trans hl'
  obtain ⟨hb,hn⟩ := d.point_ratios hi e hA hZ hal hau
  have hh v (hw : v = z ∨ v = z') := d.point_vacant hi hu hu' (hv v hw)
  have hc' : ColumnsAt (d:=d) e hi g p.1 z' z := by
    have H := g.solve d.room.self_of_nhds hi'' e.bound
      (s.scheduled d.fit d.small hi).arc e.arc (by linarith only [hA]) t.slender hb p.1 z'
      (hh z' (.inr rfl))
    exact ⟨H.1,fun x R hR hx => H.2 hR hx z (hh z (.inl rfl))⟩
  obtain ⟨V,U,hV,hW,hpair⟩ := ColumnsAt.compare hc hc' t.slender hn hR hx hx' hj hi'
  refine ⟨V,U,hV,hW,le_trans (le_of_eq ?_) (hpair (T z))⟩
  rw [d.old_pair e hi X z p,d.old_pair e hi X z' p]
  unfold tensorTerm input a b T
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]
  dsimp only
  congr 1
  abel

#print axioms compare_selected_earlier
end Board
end Gauge
end Critical.Shield.Method.Vary