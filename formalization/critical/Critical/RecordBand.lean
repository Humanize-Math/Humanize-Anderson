import Critical.FieldInsertions
import Critical.RecordShift
import Critical.ShiftGap

/-!
# The spectral band and the first actual insertion on a common sample

The count and trace steps use the same insertion layers as the later
short tests. Include failure of the initial matching in the clipping
set. Away from the declared exceptional event, this costs zero outer
measure. The measurable hull in the shifted gap estimate then gives a
pointwise initial identity at every remaining sample.
-/
noncomputable section
namespace Critical.Record
open PAM4D FixedMass Readout MeasureTheory Filter Modes
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1100000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

/-- The finite-scale inequalities hold uniformly over all points in
the mass corridor. They do not depend on the trace allowance C. -/
structure Parameters {N L : ℝ} (p : Point N L) (β a : ℝ) : Prop where
  hn : 1 ≤ N
  haN : 2*a+1 ≤ N/2
  hm : |p.c-1| ≤ Real.exp (6*N)/16
  hg : p.g ≤ 1
  hg' : p.g⁻¹ ≤ Real.exp (β*N)
  hv : (normalProduct P : Measure (Ω × ℝ)).real
    {x | Real.exp (6*N)/16 < ‖p.noise φ W x‖} ≤ Real.exp (-a*N)

theorem eventual_parameters {β a : ℝ} (L : ℝ) (hβ : 0 < β) (ha : 0 < a) :
    ∀ᶠ N in atTop, ∀ p : Point N L, Parameters φ W p β a := by
  filter_upwards [coupling_rates hβ,mass_limit L,clip_rate φ W ha,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2*(2*a+1))]
    with N hc hm hv hn hn'
  intro p
  obtain ⟨-,hg,hg'⟩ := hc p.i p.size
  exact ⟨hn,by linarith only [hn'],hm _ p.mass,hg,hg',hv _ p.size⟩

structure Band (N B ξ a : ℝ) where
  L : ℝ
  p : Point N L
  C : ℝ
  β : ℝ
  layers : p.Layers φ W C β
  hC : 160000 ≤ C
  hβ : 0 < β
  ha : 0 < a
  ha' : a ≤ 180
  hξ : 5*β+a ≤ ξ
  hB : 4 + 3*C*Real.exp 2 + C ≤ B ∧ 3*C+2*Wegner.constant*C ≤ B
  param : Parameters φ W p β a

namespace Band
variable {φ W} {N B ξ a : ℝ} (b : Band φ W N B ξ a)

def extra : Set (Ω × ℝ) :=
  b.layers.bad ∪
    {x | (b.layers.layer 0).start.A x ≠ shifted (b.p.sample φ W).A b.p.g x}

theorem extra_ae : b.extra =ᵐ[(normalProduct P : Measure (Ω × ℝ))] b.layers.bad := by
  filter_upwards [b.layers.initial] with x hx
  apply propext
  refine ⟨?_,fun h => Or.inl h⟩
  rintro (hb | hm)
  · exact hb
  · exact Classical.byContradiction (fun h => hm (hx h))

theorem extra_rare :
    (normalProduct P : Measure (Ω × ℝ)).real b.extra ≤ Real.exp (-a*N) := by
  have he : (normalProduct P : Measure (Ω × ℝ)).real b.extra =
      (normalProduct P : Measure (Ω × ℝ)).real b.layers.bad :=
    congrArg ENNReal.toReal (measure_congr b.extra_ae)
  refine he.trans_le (b.layers.rare.trans (Real.exp_le_exp.mpr ?_))
  exact mul_le_mul_of_nonneg_right (neg_le_neg b.ha') (zero_le_one.trans b.param.hn)

/-- Only the exceptional set is enlarged. The probe basis, physical
Hamiltonian and kernel law are left unchanged. -/
def model : SpectralModel Ω (b.p.law φ W) N :=
  let d := b.p.model φ W b.p.g_positive b.param.hg
  { d with
    clip := d.clip ∪ b.extra
    kinetic := fun x hx => d.kinetic x (fun h => hx (Or.inl h))
    inverse := fun x hx => d.inverse x (fun h => hx (Or.inl h)) }

theorem clip_bound :
    (normalProduct P : Measure (Ω × ℝ)).real b.model.clip ≤ 3*Real.exp (-a*N) := by
  have hc := b.p.clipping φ W b.param.hn b.param.haN b.param.hm b.p.g_positive
    b.param.hg b.param.hv b.ha
  refine (measureReal_union_le (μ := (normalProduct P : Measure (Ω × ℝ)))
    ((b.p.sample φ W).bad N) b.extra).trans ((add_le_add hc b.extra_rare).trans_eq ?_)
  ring

def spec : Projected Ω (b.p.law φ W) B ξ a N where
  model := b.model
  C := b.C
  β := b.β
  large := b.hC
  pos := ⟨b.hβ.le,b.p.g_positive,b.param.hg,b.param.hn,b.ha.le⟩
  small := b.hξ
  amplitude := b.param.hg'
  modes := (b.p.sample φ W).modes
  stages := b.layers.stages
  clipping := b.clip_bound.trans (mul_le_mul_of_nonneg_right
    (by linarith only [b.hC]) (Real.exp_pos _).le)
  size := b.hB

theorem stages_eq : b.spec.stages = b.layers.stages := rfl

theorem outside (ω : Ω × ℝ) (hω : ω ∉ b.spec.interpolated.excluded) :
    ω ∉ b.layers.bad := by
  have h := (b.spec.interpolated.good_spectrum hω).1
  exact fun hb => h (Or.inr (Or.inl hb))

theorem initial (ω : Ω × ℝ) (hω : ω ∉ b.spec.interpolated.excluded) :
    (b.layers.layer 0).start.A ω = b.spec.model.A ω := by
  have h := (b.spec.interpolated.good_spectrum hω).1
  exact Classical.byContradiction fun he => h (Or.inr (Or.inr he))

end Band
end Critical.Record

