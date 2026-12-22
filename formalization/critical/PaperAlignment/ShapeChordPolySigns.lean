import PaperAlignment.ShapeChordPolyDiff
import Critical.OriginTouchBilling
import Critical.OriginTouchReceipt

/-! Price the two shape insertions and the scalar correction with
independent coefficients. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual.Touch
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 420000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open Born Shield.Alarm ProbabilityTheory
open Critical.Shield.Method.Vary.Gauge.Shot
local instance chordPolySignsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
open Shield.Alarm.Mass
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (ρ φ ψ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  (g c a : ℝ)
local notation "μ" => (P : Measure Ω)
local notation "k₀" => y.a.shortGreen y.s
local notation "e₀" => unitVector
local notation "d₀" => freeNoise ρ W i g
local notation "d₁" => freeNoise φ W i g
local notation "d₂" => freeNoise ψ W i g

open Tangent.Origin
open Trajectory (centeredRead)
variable (x α : ℝ)
local notation "F₀" => shapeFull φ ψ W i y g a
local notation "D₀" => shapeTrial ρ φ ψ W i y g c a

def SourceFee : Prop :=
  Fee P (Real.sqrt y.S) (x*(α^2)^2)
    (pricePair ρ W i y ψ g c (e₀) (e₀)) ∧
  Fee P (Real.sqrt y.S) (x*α^2)
    (massPair ρ W i y g (e₀) (e₀)) ∧
  Fee P (Real.sqrt y.S) (x*α)
    (target ρ W i y ψ g c (e₀) (e₀))

theorem signed_fee (hg : 0 < g)
    (h₁ : SourceFee ρ φ W i y g c x α) (h₂ : SourceFee ρ ψ W i y g c x α) :
    Receipt P y.S (x*(α^2)^2+x*(α^2)^2+|a| * (x*α^2)) (fun z => (F₀) z-(D₀) z) ∧
    Measurable (F₀) ∧ SquareBound μ (centeredRead P (D₀)) (x*α+x*α+|a| * (4*g)) := by
  have hh := (h₂.1.less h₁.1).less (h₁.2.1.scaled (le_rfl : |a| ≤ |a|))
  have hd := h₂.2.2.less h₁.2.2
  obtain ⟨hm,hc⟩ := mass_trial_bounds ρ W i y hg
  have ht := hd.plain.sub (scaled hm (le_rfl : |a| ≤ |a|))
  have hv := offset hd.plain.int hm.int a hd.centered hc (le_rfl : |a| ≤ |a|)
  have hp : Fee P (Real.sqrt y.S) (x*(α^2)^2+x*(α^2)^2+|a| * (x*α^2))
      (fun z => (F₀) z - (D₀) z) := by
    simp_rw [shape_gap]
    exact hh
  have he := hp.plain.meas.add (show Measurable (D₀) from ht.meas)
  simp only [sub_add_cancel] at he
  exact ⟨hp.receipt y.positive,he,⟨hv.pos,hv.energy.int,hv.energy.bound⟩⟩

end Critical.Trajectory.FirstContact.Outer.Residual.Touch
end