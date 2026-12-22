import Critical.AnnulusPowerInitial

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highIncrementFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
variable {o : Optic Z β} {H d L J R A δ K T : ℝ} {F : ℕ → Field}
  {U E p : ℕ → UnitTorus → ℝ}

namespace Bounds16
variable (h : Bounds16 o F U E p t n k A B C R L δ)
local notation "T₀" => volumeFee o.ξ o.hi
local notation "D₀" => cum16 A B C (T₀) R L k
local notation "W₀" => Real.exp t
include h


theorem late_estimate (hK : 0 ≤ K) (hp : Prices16 o t n k p J K) (hi : k < i)
    (hj : i < n) :
    mass16 (diff F i) ≤
      (D₀)*base16 (width t (i-k)) δ K (mass16 (F (i+1))) +
      65536*J^16*C*(T₀)*mass16 (F (i+1)) := by
  obtain ⟨d,H,hd,hL,hg⟩ := h.growth
  obtain ⟨q,hq,hq',hv⟩ := hp i hj hi
  have he (x) : 0 ≤ p i x ∧ p i x ≤ A :=
    ⟨(h.price i x).1,(h.price i x).2.trans (sub_le_self _ zero_le_one)⟩
  have hr : 1 ≤ i-k := by omega
  have hl := Nat.sub_le i k
  have hu := hg.far16 hd (h.envelope_nn (i-k)) h.extra h.cont hr hl hj.le
    (by omega : i-(i-k) ≤ k) hL h.cap h.limit he (h.change i hj (by omega))
    h.smooth (slope_pos o t (i-k)).le (step_pos t (i-k)) hq
    (h.main _ (hl.trans_lt hj)) hq' hv (slope_pos o t i).le (step_pos t i)
    (h.main _ hj) ((window_mass o.hi).choose_spec.2 (step_pos t i))
    (h.envelope_nn i) (h.tail_bound hr hl hj le_rfl)
  rw [←add_assoc,mul_assoc (65536*L^16*C)] at hu
  refine hu.trans (add_le_add (charge16 h.limit h.error h.smooth
    (volumeFee_pos _ _).le h.first h.loss h.small hK (mass16_nn _) ?_ _ _) le_rfl)
  refine (mul_le_mul_of_nonneg_left (h.monotone (show i-k+1 ≤ i+1 by omega)) hK).trans
    (le_add_of_nonneg_left ?_)
  exact mul_nonneg (mul_nonneg (by positivity) (volumeFee_pos _ _).le)
    (mul_nonneg h.first (by positivity))

end Bounds16

end Critical.Shield.Spatial.Quartic
