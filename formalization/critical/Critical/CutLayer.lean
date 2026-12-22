import Critical.OperatorLayers
import Critical.MaskBound
import Critical.MaskedHS
import Critical.HilbertProduct

/-! A realized Bernoulli layer at a fixed radius. Before clipping costs
and local averaging are used, every masked operator has measurable
entries and every pair has integrable nuclear distance at unit damping. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout MeasureTheory ShortTest Screen
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω]

structure CutLayer (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) where
  start : Sample Ω
  M : ℝ
  t : ℝ
  σ : ℝ
  amplitude : 0 ≤ M
  time : 0 < t
  pos : 0 < σ
  χ : UnitTorus × UnitTorus → ℝ
  measurable : Measurable χ
  range : ∀ z, χ z ∈ Set.Icc (0:ℝ) 1
  K : Cells.Mask n → Ω → Operator
  mask : ∀ x ω, Mask (K x ω)
  empty : ∀ ω, K (fun _ => false) ω = 0
  meas : ∀ x u, Measurable (fun ω => K x ω u)

namespace CutLayer
variable {n : ℕ} (h : CutLayer Ω n)

def Φ := CutHeat.operator h.pos h.measurable h.range

def U (x : Cells.Mask n) (ω : Ω) := correction h.M h.t h.Φ (h.K x ω)

def sample (x : Cells.Mask n) : Sample Ω where
  ref := h.start.ref
  V ω := h.start.V ω + h.U x ω
  meas u := by
    letI := separableSpace_unitTorusL2
    let F := ((h.M/h.t:ℝ):ℂ) • h.Φ.adjoint
    exact (h.start.meas u).add (F.measurable.comp (h.meas x (h.Φ u)))
  symm ω u v := by
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,
      h.start.symm,U,(h.mask x ω).correction_symmetric]

theorem initial (ω : Ω) : (h.sample (fun _ => false)).A ω = h.start.A ω := by
  apply LinearMap.ext
  intro u
  simp only [Sample.apply,sample,U,correction,h.empty,mul_zero,zero_mul,smul_zero,add_zero]

theorem hs : ColumnBound (torusOperatorFourierBasis 1) h.Φ (CutHeat.hsBound h.pos) := by
  intro s
  simpa only [torusOperatorFourierBasis_apply,Φ] using
    CutHeat.hs h.pos h.measurable h.range s

def cost := h.M/h.t * CutHeat.hsBound h.pos

theorem nuclear (x : Cells.Mask n) (ω : Ω) : NuclearTail (h.U x ω) h.cost 0 := by
  have hh := (h.hs.insert (h.mask x ω).norm_le).smul_nonneg
    (div_nonneg h.amplitude h.time.le)
  unfold U correction cost
  rw [Complex.coe_smul]
  exact hh

def layer (μ : Measure Ω) [IsFiniteMeasure μ] : Layer μ n where
  S := h.sample
  same _ _ := rfl
  envelope _ := h.cost + h.cost
  integrable := integrable_const _
  difference x y ω := by
    change NuclearTail ((h.start.V ω+h.U x ω)-(h.start.V ω+h.U y ω)) _ 0
    rw [add_sub_add_left_eq_sub]
    simpa only [add_zero] using (h.nuclear x ω).sub (h.nuclear y ω)

end CutLayer
end Critical.Modes
