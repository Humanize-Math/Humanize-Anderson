import Critical.SpatialFourthCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthTelescopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
local instance spatialFourthTelescopeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthTelescopeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

set_option Elab.async false
open Shot Spatial.Gate
variable {U V C F S : ℝ} {k i J : ℕ}

theorem mass_bound (x : UnitTorus) (R v : ℝ) (Q : C(UnitTorus,ℝ)) :
    Spatial.Gate.mass x R v Q ≤ Spatial.Gate.energy Q := by
  refine le_trans ?_ (restricted_le (Spatial.Gate.region x R v) Q)
  rw [Spatial.Gate.mass,← restricted_sq,Real.sqrt_sq (restricted_nn _ _)]

theorem telescope_noise (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2)
    (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, h.frozenGood k z → ∀ d : H, ∀ j ≤ k, h.frozenNoise π j z d =
      perturbing (h.seedSheet π d) + ∑ i ∈ Finset.range j, s.update i (h.incidence π i z d) := by
  have hh (i : ℕ) : ∀ᵐ z ∂ν₀, i < k → h.FrozenClean i z → ∀ d : H,
      h.frozenNoise π (i+1) z d = h.frozenNoise π i z d + s.update i (h.incidence π i z d) := by
    by_cases hi : i < k
    · exact (h.incidence_step π (hi.trans_le hk)).mono fun _ he _ => he
    · exact .of_forall fun _ hi' => (hi hi').elim
  filter_upwards [ae_all_iff.mpr hh,h.seedSheet_version π] with z hz hd
  intro hs d j hj
  induction j with
  | zero => rw [Finset.sum_range_zero,add_zero,hd hs.1 d]
  | succ j ih =>
    rw [hz j hj (hs.2 j hj) d,ih (Nat.le_of_succ_le hj),Finset.sum_range_succ,← add_assoc]

theorem vector_price {hj : j < s.grid.k} (p : h.Panel hj z M C F) (hp : RateProbes s K)
    (x : UnitTorus) (Q : ℕ → C(UnitTorus,ℝ)) (Y : C(UnitTorus,ℝ))
    {R D : ℝ} (hR : ∀ i < j, Spatial.Gate.energy (Q i)/s.grid.t (i+1) ≤ R)
    (hD : ∀ i < j, priceAt s i * ‖Q i‖ ≤ D) :
    ‖h.frozenLinear hj hp z x (perturbing Y + ∑ i ∈ Finset.range j, s.update i (Q i))‖ ≤
      Real.sqrt C * Spatial.Gate.energy Y + ‖Y‖*F +
        (j:ℝ)*(q.setup.M*C^2*wideFactor s*R + D*F) := by
  have hf := p.nonneg
  have hw := wide_nonneg s
  rw [map_add,map_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (p.initial_gate hp Y x).trans
      (add_le_add (mul_le_mul_of_nonneg_left (mass_bound _ _ _ _) (Real.sqrt_nonneg _)) le_rfl)
  · refine (norm_sum_le _ _).trans ?_
    have he (i : ℕ) (hi : i ∈ Finset.range j) :
        ‖(h.frozenLinear hj hp z x) (s.update i (Q i))‖ ≤ q.setup.M*C^2*wideFactor s*R+D*F := by
      have hi' := Finset.mem_range.mp hi
      have hm := q.setup.nonneg
      have hv : 0 ≤ priceAt s i := div_nonneg hm (s.grid.pos _).le
      refine (p.gate hp hi' (Q i) hw (wide_occupancy hj hi' _) x).trans
        (add_le_add ?_ (mul_le_mul_of_nonneg_right (hD i hi') hf))
      refine (mul_le_mul_of_nonneg_left (mass_bound _ _ _ _) (by positivity)).trans ?_
      unfold priceAt
      rw [show q.setup.M / s.grid.t (i+1) * C^2 * wideFactor s * Spatial.Gate.energy (Q i) =
        q.setup.M*C^2*wideFactor s*(Spatial.Gate.energy (Q i)/s.grid.t (i+1)) by ring]
      exact mul_le_mul_of_nonneg_left (hR i hi') (by positivity)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum he

end Room
end Gauge
end Critical.Shield.Method.Vary
