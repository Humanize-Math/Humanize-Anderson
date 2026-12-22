import Critical.AlarmFluxSamples
import Critical.AlarmForceConnector

/-! Spatial formula for one nonlinear increment. Only the two
smoothed columns see the randomness inside the integral. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set Mass
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3400
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {b : Visit (law P : Measure (Space Ω)) scope} {j : ℕ} {u x y : ℝ}

namespace Flux


def pair (f g : UnitTorusL2) : UnitTorusOperator →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ f).comp
    (ContinuousLinearMap.apply ℂ UnitTorusL2 g)).restrictScalars ℝ)

theorem pair_apply (f g : UnitTorusL2) (T : UnitTorusOperator) :
    pair f g T = (⟪f,T g⟫_ℂ).re := rfl

def link (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (l r : Bool) (x : ℝ) (ω : Space Ω) (f g : UnitTorusL2) :=
  ∫ y : UnitTorus × UnitTorus,
    ⟪field b j l x ω f,Force.H x y.1⟫_ℂ * Force.kernel b.p.a x y *
      ⟪Force.H x y.2,field b j r x ω g⟫_ℂ

theorem link_eq (hr : b.p.Origin W φ L B) (hj : j ≤ b.j)
    (hx : x ∈ Icc (tick b j) (tick b (j+1))) (ω : Space Ω)
    (l r : Bool) (f g : UnitTorusL2) :
    link b j l r x ω f g = ⟪f,(field b j l x ω * connector b.p.a x * field b j r x ω) g⟫_ℂ := by
  rw [link,Force.resolve,symmetric hr hj hx ω l]
  rfl

def spatial (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (mode : Bool) (x : ℝ) (ω : Space Ω) (f g : UnitTorusL2) :=
  if mode then (link b j true false x ω f g + link b j false true x ω f g).re
  else (link b j false false x ω f g).re

theorem spatial_eq (hr : b.p.Origin W φ L B) (hj : j ≤ b.j)
    (hx : x ∈ Icc (tick b j) (tick b (j+1))) (ω : Space Ω)
    (mode : Bool) (f g : UnitTorusL2) :
    spatial b j mode x ω f g = pair f g (slope b j mode x ω) := by
  cases mode
  · exact congrArg Complex.re (link_eq hr hj hx ω false false f g)
  · simp only [spatial,if_true,pair_apply,slope,link_eq hr hj hx ω,
      ContinuousLinearMap.add_apply,inner_add_right]

def arc (b : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (mode : Bool) (u : ℝ) (ω : Space Ω) (f g : UnitTorusL2) :=
  ∫ x in u..tick b (j+1), spatial b j mode x ω f g

theorem arc_eq (hr : b.p.Origin W φ L B) (hj : j ≤ b.j)
    (hu : u ∈ Icc (tick b j) (tick b (j+1))) (ω : Space Ω)
    (mode : Bool) (f g : UnitTorusL2) :
    arc b j mode u ω f g = pair f g (field b j mode (tick b (j+1)) ω) -
      pair f g (field b j mode u ω) := by
  have hc := (regular hr hj ω mode).mono (Icc_subset_Icc_left hu.1)
  have he : Set.EqOn (fun x => spatial b j mode x ω f g)
      (fun x => pair f g (slope b j mode x ω)) (Set.uIcc u (tick b (j+1))) := by
    rw [Set.uIcc_of_le hu.2]
    exact fun _ hx => spatial_eq hr hj (Icc_subset_Icc_left hu.1 hx) ω mode f g
  rw [arc, intervalIntegral.integral_congr he,
    (pair f g).intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc (μ := volume) hu.2),
    evolve hr hj hu.1 hu.2 le_rfl ω mode,map_sub]

end Flux
end Critical.Shield.Alarm

