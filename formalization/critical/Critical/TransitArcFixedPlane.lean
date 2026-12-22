import Critical.MeterPlaneTop
import Critical.ClockDiagonalJet
import Critical.FastScreenSymbol

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance arcModeTopFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcModeTopProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t δ γ w B D : ℝ} {G : KineticMatrix}


variable (k : Grid 4)


open LinearFlow Method.Vary.Gauge TwoLoop.Return

theorem Top.scale {b : Sample Z} {z : Z} {c : ℂ} {K : ℝ} (h : Top b z u w κ A)
    (hc : ‖c‖ ≤ K) : Top b z (c • u) w κ (K*A) := by
  let v : UnitTorusDomain := ⟨u,h.dom⟩
  refine ⟨Submodule.smul_mem _ _ h.dom,fun x => ?_,?_⟩
  · rw [W,map_smul,norm_smul]
    exact (mul_le_mul hc (h.mass x) (W_nn x w κ u) ((norm_nonneg _).trans hc)).trans_eq
      (by ring)
  change ∀ᵐ x ∂ν, ‖b.A z (c • v) x‖ ≤ _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (b.A z v),h.rhs] with x hx h'
  rw [hx,Pi.smul_apply,norm_smul]
  exact (mul_le_mul hc h' (norm_nonneg _) ((norm_nonneg _).trans hc)).trans_eq
    (by rw [mul_div_assoc])


def planeFactor (k : Grid 4) := 1 + Meter.refSymbol 0 k

theorem planeFactor_pos : 0 < planeFactor k :=
  add_pos zero_lt_one (Meter.refSymbol_pos (by norm_num) _)

theorem planeFactor_bound (ht : 0 < t) (hu : t ≤ 1) :
    ‖((Meter.refSum t 0 k : ℝ) : ℂ) * (t:ℂ)‖ ≤ planeFactor k := by
  have hx : ‖(0:Coordinates.Kinetic)‖ ≤ 1/8 := by norm_num
  have hr := Meter.refSymbol_pos hx k
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Meter.refSum_pos ht hx k).le,
    Complex.norm_real,Real.norm_of_nonneg ht.le,Meter.refSum,add_mul,planeFactor,add_comm]
  apply add_le_add _ (mul_le_of_le_one_right hr.le hu)
  exact (mul_le_mul_of_nonneg_right (correctionSymbol_le_inv_time ht hr) ht.le).trans_eq
    (inv_mul_cancel₀ ht.ne')

def fixedPlane (k : Grid 4) (y : Contact Z δ) (z : Z) :=
  Meter.marked (torusOperatorMode 1 k) (Meter.refSum y.S 0 k) (y.fixedG z)

theorem top_fixedPlane (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ κ A : ℝ, 0 < κ ∧ 0 ≤ A ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z δ) (z : Z),
      y.a = matrixHeat G hG → y.S = w^2 → Prepared (y.b.V z) w B →
      Top y.b z (fixedPlane k y z) w κ A := by
  obtain ⟨D,γ,hD,hγ,hc⟩ := corr_scalar
  obtain ⟨κ,hκ,hk,_,hg⟩ := Contact.weighted_fixed_green (Ω := Z) hd hB hγ
  obtain ⟨A,hA,h⟩ := plane_top_from (Z := Z) k hκ hd hD (γ := γ) hc hk
  have hp := mul_nonneg (planeFactor_pos k).le hA
  refine ⟨κ,planeFactor k*A,hκ,hp,?_⟩
  intro w hw hu hπ G hG y z ha hS hv
  by_cases hn : Screen.Near y.a δ ∧ δ ≤ 1
  · have hi := (y.fixed_spec hn.1 hn.2 z).1
    rw [Contact.fixedOp,iso_eq] at hi
    have hh := h hw hu hπ identityCube y z (y.fixedG z) hS hi (hg hw hu hπ hG y z ha hS hv)
    have hs : y.S ≤ 1 := hS.trans_le (pow_le_one₀ hw.le hu)
    have h₀ := hh.scale (planeFactor_bound k y.positive hs)
    have hn' : (y.S:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr y.positive.ne'
    rw [planeData,map_smul,Complex.ofReal_inv,mul_smul,smul_inv_smul₀ hn'] at h₀
    exact h₀
  rw [fixedPlane,Meter.marked,Contact.fixedG,dif_neg hn,ContinuousLinearMap.zero_apply,smul_zero]
  exact Top.zero _ _ _ _ hp

end Critical.Shield.Spatial
