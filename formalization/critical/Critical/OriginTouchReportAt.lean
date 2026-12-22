import Critical.OriginTouchReport

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchReportAtFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchReportAtTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

open Shield.RollingNoise Shield.RollingNoise.Six Tangent.Origin
variable {U₀ : Ω → ℝ} {Q : KineticMatrix} {α : ℝ}

theorem Items.report_at {Z : Ω → Surface r} {d : JetSplit φ} (h : Items φ W i y d γ c C t α)
    (hQ : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q hQ) (he : (i.ε*l)^2=y.S)
    (hh : Coupled φ W Z) (hr : 0 < r) (hi : r < i.ε)
    (hL : 1 ≤ i.length) (hL' : 16416 ≤ Real.exp i.length)
    (hφ : i.ε*(2*(φ.radius+3)) < 1) (hs : y.S ≤ 1) (hc : 0 ≤ C)
    (ha : |a| ≤ 2*C*α^2) (hb : |b/(2*γ^2)| ≤ 1) (hg : 0 < γ) (hu : γ ≤ 1)
    (hα : 0 < α) (hα' : α ≤ 1) (ht : 1024*C ≤ t) (ht' : 1 ≤ t)
    (hv : Integrable U₀ μ)
    (hp : Measurable (full φ W i y d γ a b) →
      Receipt P y.S (t*α^4/64) (fun z => full φ W i y d γ a b z - (U₀ z:ℂ))) :
    Report P U₀ (field W φ hQ i.ε l c γ a b) y.S t α := by
  obtain ⟨⟨B,hB⟩,h₄⟩ := h.trial φ W i y hc ha hb hg hu hα hα' ht
  have h₀ := (h.price φ W i y hc ha hb)
  have hy₀ : 0 < (i.ε*l)^2 := he.symm ▸ y.positive
  have hm : Measurable (full φ W i y d γ a b) := by
    have hu' := h₀.plain.meas.add hB.meas
    simp only [sub_add_cancel] at hu'
    exact hu'
  have h₁ := (hp hm).less (h₀.receipt y.positive) y.positive.le
  have he' : (fun z => full φ W i y d γ a b z - (U₀ z:ℂ) -
        (full φ W i y d γ a b z - derivative φ W i y d γ c a b z)) =
      (fun z => derivative φ W i y d γ c a b z - (U₀ z:ℂ)) := by
    funext z;abel
  rw [he'] at h₁
  have ht₀ := zero_lt_one.trans_le ht'
  refine report ht' hα hα' y.positive hs hv (fun _ => field_int W hQ hy₀)
    (h₁.weaken (by linarith only [show 0 ≤ t*α^4 by positivity])) hB.int h₄
    (slope_L2 φ W i y d hh hr hi hg hL hL' hφ hB (by positivity)) ?_
  filter_upwards [regular_eventually i hi hg b] with h hh'
  exact ⟨hh'.1,field_change φ W i y hQ hy he hr hh' hg c a⟩
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

