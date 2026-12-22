import Critical.AnnulusRawGrid
import Critical.TangentFlowHermitian

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spaceMirrorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 890000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance spaceMirrorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spaceMirrorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open scoped ScoreNoise



open Tangent.Cylindrical.Local



open scoped ComplexConjugate

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {V : E → Operator}

omit [BorelSpace E] in
private theorem symmetric_all (hν : Rich ν) (hc : Continuous V)
    (hr : ∀ x y : UnitTorusL2, ∀ᵐ z ∂ν, ⟪V z x,y⟫_ℂ = ⟪x,V z y⟫_ℂ)
    (u : E) (x y : UnitTorusL2) : ⟪V u x,y⟫_ℂ = ⟪x,V u y⟫_ℂ := by
  obtain ⟨d,hd,hh⟩ := hν
  have he : ∀ᵐ z ∂ν, ∀ n : ℕ, ⟪V (z + d n) x,y⟫_ℂ = ⟪x,V (z + d n) y⟫_ℂ := by
    refine ae_all_iff.mpr fun n => ?_
    simpa only [one_smul] using (hh n 1).ae (hr x y)
  obtain ⟨z,hz⟩ := he.exists
  have hf : Continuous (fun t => ⟪V (z+t) x,y⟫_ℂ) := by fun_prop
  have hg : Continuous (fun t => ⟪x,V (z+t) y⟫_ℂ) := by fun_prop
  have ho := hd.equalizer hf hg (funext hz)
  simpa only [show z+(u-z)=u by abel] using congrFun ho (u-z)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem differentiated_symm (hv : ∀ z x y, ⟪V z x,y⟫_ℂ = ⟪x,V z y⟫_ℂ)
    {z : E} {Q : E →L[ℝ] Operator} (hd : Derivative V z Q) (u : E)
    (x y : UnitTorusL2) : ⟪Q u x,y⟫_ℂ = ⟪x,Q u y⟫_ℂ := by
  refine tendsto_nhds_unique (hd u x y) ?_
  rw [← inner_conj_symm]
  refine ((Complex.continuous_conj.tendsto _).comp (hd u y x)).congr (fun t => ?_)
  rw [Function.comp_apply,inner_conj_symm]
  change ⟪x,Cylindrical.trial V z t u y⟫_ℂ = ⟪Cylindrical.trial V z t u x,y⟫_ℂ
  rw [Cylindrical.trial,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,← Complex.coe_smul,
    ← Complex.coe_smul,inner_smul_right,inner_smul_left,Complex.conj_ofReal,inner_sub_left,
    inner_sub_right,hv,hv]

end

theorem joint_symmetric {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, ∀ u : H, ∀ x y : UnitTorusL2,
      ⟪h.jointRate π j z u x,y⟫_ℂ = ⟪x,h.jointRate π j z u y⟫_ℂ := by
  let V := (h.potential_factor hj).choose
  let X := h.tape j
  letI : IsProbabilityMeasure ((ν₀).map X) :=
    isProbabilityMeasure_map (h.measured_tape j).aemeasurable
  have hc : Continuous V := (h.potential_factor hj).choose_spec.1.continuous
  have he : ∀ x y : UnitTorusL2, ∀ᵐ z ∂(ν₀).map X, ⟪V z x,y⟫_ℂ = ⟪x,V z y⟫_ℂ := by
    intro x y
    refine (ae_map_iff (h.measured_tape j).aemeasurable
      (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet).mpr ?_
    filter_upwards [(h.potential_factor hj).choose_spec.2] with z hz
    change ⟪V (X z) x,y⟫_ℂ = ⟪x,V (X z) y⟫_ℂ
    change V (X z) = s.potentialAt j w z at hz
    rw [hz,potential_symm]
  have hs := symmetric_all (h.shifts_tape j) hc he
  filter_upwards [(h.jointInput π hj).derivative] with z hz
  intro u x y
  rw [jointRate,dif_pos hj]
  exact differentiated_symm hs hz (h.combined π j u) x y

theorem RawMotion.symmetric [StandardBorelSpace Ω] [Nonempty Ω]
    {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} (b : h.RawMotion j Γ I)
    {l : ℕ} (hl : l ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, ∀ x y : UnitTorusL2, ⟪b.response l z x,y⟫_ℂ = ⟪x,b.response l z y⟫_ℂ := by
  filter_upwards [h.joint_symmetric (coord (j+1)) hl] with z hz
  exact hz (b.perturb.average (b.offset : Measure Γ) z)

end Room
end Gauge
end Critical.Shield.Method.Vary
