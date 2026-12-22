import Critical.ModulationResponse

/-! Testing a localized perturbation on both parts of the
modulated trial vector. The density is allowed to depend on
the same realization as the Gaussian vector. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modSparseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modSparseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Shield.Alarm ProbabilityTheory
variable {U : Ω → H}

def Sparse (P : ProbabilityMeasure Ω) (T : Ω → Op) (a : ℝ) :=
  0 ≤ a ∧ ∃ (D : UnitTorus → Ω → ℝ) (C : ℝ),
    Density.Small P D C ∧ Density.Bounds D T ∧ C ≤ a^2

theorem Sparse.mono (h : Sparse P X A) (ha : A ≤ B) : Sparse P X B := by
  obtain ⟨hp,D,C,hd,hx,hc⟩ := h
  exact ⟨hp.trans ha,D,C,hd,hx,hc.trans (pow_le_pow_left₀ hp ha 2)⟩

theorem Sparse.mode (h : Sparse P X a) :
    Tested P (fun z => X z (torusOperatorMode 1 k)) a := by
  obtain ⟨hp,D,C,hd,hx,hc⟩ := h
  let f := torusOperatorMode 1 k
  have he (z) : ‖X z f‖^2 ≤ ∫ y, D y z := by
    refine (hx.action z f).trans_eq (integral_congr_ae ?_)
    filter_upwards [torusOperatorMode_coe (L := 1) k] with y hy
    simp [f,hy,torusOperatorModeFn,norm_prod,Circle.norm_coe]
  have hi : Integrable (fun z => ‖X z f‖^2) μ := by
    refine hd.total.1.mono' ((hx.meas _).norm.pow_const _).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he z
  exact tested_of_second ⟨hi,(integral_mono hi hd.total.1 he).trans hd.total.2⟩ (hx.meas _) hp hc

variable {W}
theorem Sparse.wave (h : Sparse P X a) (hv : LinearWave W U v) :
    Tested P (fun z => X z (U z)) (2*a*v) := by
  obtain ⟨hp,D,C,hd,hx,hc⟩ := h
  have hh := hd.response (W := W) hx hv.linear hv.coeff (hv.test.second hv.meas)
  have hl := hv.test.pos
  exact tested_of_second hh (measurable_operator_apply_random _ hx.meas hv.meas)
    (by positivity) (by linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg v), mul_nonneg (sq_nonneg a) (sq_nonneg v)])

structure SparseShifts (P : ProbabilityMeasure Ω) (M : Op) (T : Ω → Op) (r a : ℝ) : Prop where
  zero : Sparse P T a
  one : Sparse P (fun z => bracket M (T z)) (r*a)
  two : Sparse P (fun z => double M (T z)) (r^2*a)

theorem SparseShifts.trial (h : SparseShifts P M X r a)
    (hv : Waves W M (torusOperatorMode 1 k) Y r v) (hr : 0 ≤ r) :
    TestedShifts P M (torusOperatorMode 1 k) (fun z => X z * (1+Y z)) r (a+4*(2*a*v)) := by
  have he : (fun z => X z * (1+Y z)) = fun z => X z + X z * Y z := by
    funext z;rw [mul_add,mul_one]
  rw [he]
  refine TestedShifts.add ⟨h.zero.mode k,h.one.mode k,h.two.mode k⟩
    (TestedShifts.product hr (h.zero.wave hv.base) ?_ ?_ ?_ ?_ ?_)
  · convert h.one.wave hv.base using 1;ring
  · convert h.zero.wave hv.first using 1;ring
  · convert h.two.wave hv.base using 1;ring
  · convert h.one.wave hv.first using 1;ring
  · convert h.zero.wave hv.second using 1;ring

end Critical.Trajectory.FirstContact.Outer.Modulation
