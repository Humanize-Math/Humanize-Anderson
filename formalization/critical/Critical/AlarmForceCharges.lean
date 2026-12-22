import Critical.AlarmForceProjection

/-! The two- and three-point forcing terms are sums over the marked
velocity slot. The transpose term is conjugated before summation. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set ShortTest
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

set_option maxHeartbeats 920000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]


namespace Force
variable {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

def single (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol)
    (x : ℝ) (p q : UnitTorus) :=
  charge μ V a x (H x p) (fun z => conj (evaluation μ V x z q))

def edge (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol)
    (x : ℝ) (p q : UnitTorus) :=
  charge μ V a x (H x p) (fun z => (centeredMode μ V z:ℂ) * conj (evaluation μ V x z q))

def middle (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol)
    (x : ℝ) (p q : UnitTorus) :=
  charge μ V a x unitVector (fun z => evaluation μ V x z p * conj (evaluation μ V x z q))

namespace Inputs
variable (h : Inputs V D a x) (h₀ : ∀ p, (∫ z, evaluation μ D x z p ∂μ) = 0)
include h h₀

theorem two_split (p q : UnitTorus) :
    twoForce μ V D x p q = single μ V a x p q + conj (single μ V a x q p) := by
  obtain ⟨_,hp⟩ := h.point μ p
  obtain ⟨_,hq⟩ := h.point μ q
  obtain ⟨_,hdp⟩ := projected_bound μ h.derivative (H x p)
  obtain ⟨_,hdq⟩ := projected_bound μ h.derivative (H x q)
  rw [single,single,← h.charge_eq (H x p) hq.conjugate (h₀ p),← h.charge_eq (H x q) hp.conjugate (h₀ q),
    ← integral_conj,← integral_add (hdp.product hq.conjugate).integrable
      (hdq.product hp.conjugate).conjugate.integrable]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul,starRingEnd_self_apply,mul_comm (conj _),add_comm]
  rfl

theorem three_split (p q : UnitTorus) :
    threeForce μ V D x p q = edge μ V a x p q + conj (edge μ V a x q p) + middle μ V a x p q := by
  obtain ⟨_,hp⟩ := h.point μ p
  obtain ⟨_,hq⟩ := h.point μ q
  obtain ⟨_,hs⟩ := h.scalar μ
  obtain ⟨_,hdp⟩ := projected_bound μ h.derivative (H x p)
  obtain ⟨_,hdq⟩ := projected_bound μ h.derivative (H x q)
  obtain ⟨_,hd⟩ := projected_bound μ h.derivative unitVector
  have hi := (hdp.product (hs.product hq.conjugate)).integrable (μ := μ)
  have hj := (hdq.product (hs.product hp.conjugate)).conjugate.integrable (μ := μ)
  have hk := (hd.product (hp.product hq.conjugate)).integrable (μ := μ)
  rw [edge,edge,middle,← h.charge_eq (H x p) (hs.product hq.conjugate) (h₀ p),
    ← h.charge_eq (H x q) (hs.product hp.conjugate) (h₀ q),
    ← h.charge_eq _ (hp.product hq.conjugate) (scalar_zero μ h.derivative),
    ← integral_conj,← integral_add hi hj]
  erw [← integral_add (hi.add hj) hk]
  apply integral_congr_ae
  filter_upwards with z
  have he : projected μ D unitVector z = (centeredMode μ D z:ℂ) := h.derivative.center_mode μ z
  rw [he,Pi.add_apply,map_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,
    show projected μ D (H x p) z = evaluation μ D x z p from rfl,
    show projected μ D (H x q) z = evaluation μ D x z q from rfl]
  ring

end Inputs
end Force
end Critical.Shield.Alarm.Mass
