import PaperAlignment.PowerMoments
import PaperAlignment.PowerGeometric
import PaperAlignment.PowerGraph
import Critical.AnnulusPowerBase

/-! A scale-dependent estimate at every order, uniform in centers and inputs. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2080000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic
open Spatial Spatial.Quartic.Powers

def graphFee (o : Spatial.Optic (Space Ω) β) (q : Plan β) (C : ℝ) (p : ℕ) :=
  Spatial.Quartic.Powers.growth p * (factorP o * ((1+feeFactor q*q.setup.M+q.setup.potential)*(2*max C (C/β))))

theorem arc_graph (o : Spatial.Optic (Space Ω) β) {x : State}
    (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k) (ht : t ∈ s.grid.arc j)
    (ha : AdmissibleRecord W φ q m 2 B J (s.sample x))
    (hsmall : Spatial.Small (2*Real.exp (-β*(A/2)))) {z : ℕ → Ω}
    (hz : ∃ v, (h.stage j).A v = h.layer j z)
    (hT : Real.exp t^2 ≤ T*(s.sample x).τ) {f : UnitTorusL2} (h₀ : ‖f‖ ≤ C)
    (p : ℕ) :
    MassPower ((h.contact hj ht).G z f) (p+2) ((graphFee o q C (p+2)*T)^(p+2) * Real.exp t^4) := by
  let D := max C (C/β)
  have hf : Face (s.sample x) t j := by
    rw [← s.rolling_at_base x]
    exact ⟨hj,ht⟩
  have hu : (s.sample x).pre j = h.stage j := by
    have hg (M : ℝ) (hp : 0 < M) (he : M = A) :
        (s.sample x).pre j = (s.fixedCourse hp x).pre j := by
      subst M
      rw [s.fixed_at_base]
    exact hg _ h.pos (neg_neg A)
  have hm' : (s.sample x).i.length = A := record_length s.pos x
  rw [←hm'] at hsmall
  obtain ⟨G,hG,ch⟩ := record_channel ha hf hsmall
  obtain ⟨v,hv⟩ := hz
  let y := h.contact hj ht
  have inv : IsDomainInverse (Local.op (matrixHeat h.data.G h.cube)
      (((s.sample x).pre j).A v) (Real.exp t ^ 2)) (y.G z) := by
    rw [hu,hv]
    exact h.true_inverse hj ht z
  have hg : ‖y.G z f‖ ≤ y.S*D :=
    ((y.G z).le_opNorm f).trans ((mul_le_mul_of_nonneg_right (y.solve z).choose_spec.2 (norm_nonneg f)).trans
      ((mul_le_mul_of_nonneg_left h₀ (div_pos y.positive q.beta).le).trans (by
        rw [div_mul_eq_mul_div,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) y.positive.le)))
  rw [show y.S = Real.exp t^2 from h.true_arc_time hj ht] at hg
  obtain ⟨hu₁,hu₂⟩ := Deep.solved_cost h.cube (y.G z) inv f hg (h₀.trans (le_max_left _ _))
  have hg' := near_graph ch (bare_of_origin ha.origin v)
    ⟨y.G z f,inv.inDomain f⟩ hu₁ hu₂ hT
  have hb := kinetic_power o ⟨y.G z f,inv.inDomain f⟩ hG p ch.small hg'.1 hg'.2
  refine ⟨hb.1,hb.2.trans_eq ?_⟩
  unfold graphFee D
  simp only [mul_assoc]

theorem graph_asymptotic (K χ : ℝ) {p : ℕ} (hp : 0 < p) (hχ : 0 < χ) :
    ∀ᶠ A in atTop, (K*A^(χ/(2*p)))^p ≤ A^χ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (half_pos hχ)).eventually (eventually_ge_atTop (K^p))]
    with A ha hk
  rw [mul_pow,←Real.rpow_mul_natCast ha.le,
    show χ/(2*p)*(p:ℝ) = χ/2 by field_simp; ring]
  exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ A^(χ/2))).trans_eq
    (by rw [←Real.rpow_add ha,add_halves])

end Room
end Gauge
end Critical.Shield.Method.Vary
