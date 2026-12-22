import Critical.TransitHeatActivation
import Critical.JointSparse
import Critical.MeterJetMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance edgeMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

local instance edgeMaskMeas : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance edgeMaskBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem mask_at_point (h : s.Room w) {R : ℝ} (he : h.Activation (j+1) R)
    (x : UnitTorus) : (ν₀).real {z | h.mask j z x ≠ 0} ≤ R := by
  let i := (s.grid.tiles j).label x
  have hsub : {z | h.mask j z x ≠ 0} ⊆ h.alarmCell j i := by
    intro z ht
    have hh := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 j i
    have hr : restore W z ∈ m.active W φ h.data.i s.grid B h.data.c h.data.kinetic
        h.symbol s.rolling_good.2.1.1 j i := by
      rw [active,Paint.active_iff]
      refine ⟨x,rfl,?_⟩
      rw [Rule.equation]
      exact ht
    exact hh.subset hr
  refine (measureReal_mono (μ:=ν₀) hsub).trans ?_
  rw [alarmCell,m.readMask_real]
  exact he j (Nat.lt_succ_self j) i

theorem mask_square (h : s.Room w) {R : ℝ} (he : h.Activation (j+1) R)
    (hp : 0 ≤ R) :
    Integrable (fun z => maskEnergy (h.mask j z) 0) ν₀ ∧
      (∫ z, maskEnergy (h.mask j z) 0 ∂ν₀) ≤ 2*R := by
  have hm (z : ℕ → Ω) (x : UnitTorus) : |h.mask j z x - (0:C(UnitTorus,ℝ)) x| ≤ 1 := by
    rw [ContinuousMap.zero_apply,sub_zero,h.mask_eq]
    change |ψ _| ≤ 1
    rw [abs_of_nonneg (ψ_range _).1]
    exact (ψ_range _).2
  obtain ⟨hf,hg⟩ := sparse_energy (h.mask_meas j).measurable
    (measurable_const (a:=(0:C(UnitTorus,ℝ)))) (L:=1) (ε:=0) (h.mask_at_point he)
    (fun x => by simpa using hp) (fun x => by
      simp only [not_lt.mpr (hm _ x),setOf_false,measureReal_empty,le_refl]) hm
  exact ⟨hf,hg.trans_eq (by ring)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
