import Critical.TransitFlatEdgeResponse
import Critical.AnnulusPointBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance edgeRmsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


namespace Room



open Outer.Residual
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

theorem edge_face (g : Gauge W φ m B A) (x : State)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) : Face (g.sample x) y j := by
  obtain ⟨hk,ht⟩ := g.mesh_indices x
  refine ⟨hj.trans_eq hk,?_⟩
  change y ∈ (g.mesh x).arc j
  unfold Mesh.arc Mesh.logPoint
  rwa [← hk,← ht]

theorem edge_meas (h : g.Room w) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    Measurable (h.edgeVector hj hy) := by
  rw [h.edge_response]
  exact (h.contact hj hy).response_meas

theorem edge_rms (h : g.Room (-A,x,0)) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hx : Trajectory.Body.Safe β J A x) (hi : MeanPath.Interior (g.sample x) P R u)
    {R₀ : ℝ} (hR : 5*R ≤ R₀) (hm : Reset.Available W φ m B J R₀ A)
    (ht : 0 < t) (hτ : (g.sample x).τ ≤ 9*t) (hu : 24*Real.sqrt t ≤ 1/2) :
    Reset.GoodRMS ν₀ (h.edgeVector hj hy) t β A := by
  have hf := edge_face g x hj hy
  have hs : Reset.StrictPrefix (g.sample x) P j y R₀ := fun l hl v hv _ =>
    (hi.bound l (hl.trans hf.bound) v hv).trans_le
      (mul_le_mul_of_nonneg_right hR (g.sample x).i.variance_pos.le)
  obtain ⟨d,hd⟩ := Reset.actual_on g hx hf
  have hh := ((hm.past g hx hf (.inl hs)).2 d hd).1
  exact (Reset.enlarge_estimate hh ht hτ hu).change_law
    d.response_meas (h.edge_meas hj hy) (h.edge_law hj hy hd)

private theorem response_norm {Z : Type} [MeasurableSpace Z] (a : Contact Z β)
    (ha : a.S ≤ 1) (z : Z) : ‖a.response z‖ ≤ 2/β := by
  have hp := a.pos
  have hb := a.base_pos
  rw [Contact.response,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
  have he : ‖a.G z (e₀)‖ ≤ a.S/β := by
    refine ((a.G z).le_opNorm _).trans ?_
    rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one]
    exact (a.solve z).choose_spec.2
  refine (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hb.le)).trans ?_
  rw [inv_mul_le_iff₀ hb,← mul_div_assoc,div_le_div_iff_of_pos_right hp,mul_comm]
  exact Tangent.Reading.base_lower a ha

theorem edge_norm (h : g.Room w) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (ht : radiusTime y ≤ 1) (z : ℕ → Ω) : ‖h.edgeVector hj hy z‖ ≤ 2/β := by
  rw [h.edge_response]
  refine response_norm _ ?_ _
  change Real.exp (- -y)^2 ≤ 1
  rwa [neg_neg]

end Room
end Gauge
end Critical.Shield.Method.Vary
