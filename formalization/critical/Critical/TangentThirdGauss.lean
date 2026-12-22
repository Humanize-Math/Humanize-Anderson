import Critical.TangentThirdStep
import Critical.TangentStartSlots

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCubicGaussFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCubicGaussTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Tangent.Cubic (avg)
local notation "e" => torusOperatorMode 1
variable {W} {Z U V : Ω → ℂ}

theorem coupled_linear (h : Couples W X f) : LinearTest W X := by
  obtain ⟨v,w,he,_⟩ := h
  exact ⟨v,w,he⟩

theorem marked {J : Type} [DecidableEq J] [Fintype J] (h : LinearTest W X)
    (F : J → Ω → ℂ) (hs : ∀ j, LinearTest W (F j)) :
    Identity μ X F := by
  obtain ⟨v,w,he⟩ := h
  choose a b hb using hs
  exact (complex_identity W v w a b).transfer he.symm (fun j => (hb j).symm)

theorem one_linear (h : LinearTest W X) : avg μ X = 0 := by
  have hh := (marked h (fun _ : Fin 1 => X) (fun _ => h)).ward ∅
  simpa [avg,tested,slots] using hh

theorem linear_three (hx : LinearTest W X) (hy : LinearTest W Y) (hz : LinearTest W Z) :
    Tangent.Cubic.triple μ X Y Z = 0 := by
  let F : Fin 2 → Ω → ℂ := ![Y,Z]
  have hm := marked hx F (by intro j;fin_cases j;exact hy;exact hz)
  let s : Finset (Fin 2) := {0,1}
  have hh := hm.ward s
  unfold Ward.summand at hh
  rw [show ∀ f : Fin 2 → ℂ, ∑ j ∈ s, f j = f 0+f 1 by simp [s],
    show s.erase 0 = {1} by decide,show s.erase 1 = {0} by decide] at hh
  have hi : avg μ (X*Y*Z) = 0 := by
    have hu := one_linear hy
    have hv := one_linear hz
    unfold avg at hu hv ⊢
    simpa [s,F,tested,slots,hu,hv,Pi.mul_apply,mul_assoc] using hh
  simp [Tangent.Cubic.triple,one_linear hx,one_linear hy,one_linear hz,hi]

/-- The diagonal pairing cancels exactly, including when all frequencies vanish. -/
theorem connected_wick (hx : LinearTest W X) (hy : LinearTest W Y)
    (hz : LinearTest W Z) (hu : LinearTest W U) :
    Tangent.Cubic.triple μ X Y (Z*U) = avg μ (X*Z)*avg μ (Y*U) + avg μ (X*U)*avg μ (Y*Z) := by
  let F : Fin 3 → Ω → ℂ := ![Y,Z,U]
  have hm := marked hx F (by intro j;fin_cases j;exact hy;exact hz;exact hu)
  let s : Finset (Fin 3) := {0,1,2}
  have hh := hm.ward s
  unfold Ward.summand at hh
  have hs (f : Fin 3 → ℂ) : ∑ j ∈ s, f j = f 0 + f 1 + f 2 := by simp [s,add_assoc]
  rw [hs,show s.erase 0 = {1,2} by decide,show s.erase 1 = {0,2} by decide,
    show s.erase 2 = {0,1} by decide] at hh
  have hi : avg μ (X*Y*(Z*U)) =
      avg μ (X*Y)*avg μ (Z*U)+avg μ (X*Z)*avg μ (Y*U)+avg μ (X*U)*avg μ (Y*Z) := by
    simpa [avg,s,F,tested,slots,Pi.mul_apply,mul_assoc] using hh
  rw [Tangent.Cubic.triple,one_linear hx,one_linear hy,hi]
  ring

theorem linear_one_int (h : LinearTest W X) : Integrable X μ := by
  have hi := (marked h (fun _ : Fin 1 => X) (fun _ => h)).marked ∅
  unfold tested slots at hi
  simpa using hi

theorem linear_two_int (hx : LinearTest W X) (hy : LinearTest W Y) :
    Integrable (X*Y) μ := by
  change Integrable (fun z => X z * Y z) μ
  have hi := (marked hx (fun _ : Fin 1 => Y) (fun _ => hy)).marked {0}
  unfold tested slots at hi
  simpa using hi

theorem linear_four_int (hx : LinearTest W X) (hy : LinearTest W Y)
    (hz : LinearTest W Z) (hu : LinearTest W U) :
    Integrable (X*Y*(Z*U)) μ := by
  let F : Fin 3 → Ω → ℂ := ![Y,Z,U]
  have hm := marked hx F (by intro j;fin_cases j;exact hy;exact hz;exact hu)
  have he : tested X F {0,1,2} = X*Y*(Z*U) := by
    funext z
    simp [F,tested,slots,mul_assoc]
  rw [← he]
  exact hm.marked _

end Critical.Trajectory.FirstContact.Outer.Start
