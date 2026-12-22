import Critical.MeterPhysicalRow
import Critical.MeterGateSite

/-! Convexity of the restrictions on the physical part of the velocity.
The correction for changes of reference is accounted for separately. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance baseConvexFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot

private theorem abs_blend (f : Input →ₗ[ℝ] ℝ) {v v' : Input} {a b ε : ℝ}
    (hu : |f v| ≤ ε) (hv : |f v'| ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    |f (a • v + b • v')| ≤ ε := by
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul,he,one_mul])

theorem physical_convex (p : g.Shot y) (h : g.Room w)
    (hw : ∀ᶠ u in 𝓝 w, g.Room u) (ε : ℝ) :
    Convex ℝ {v : Input | p.Physical h v ε} := by
  intro u hu v hv a b ha hb he
  change p.Physical h u ε at hu
  change p.Physical h v ε at hv
  constructor
  · intro k hk
    rw [← p.physicalRow_eq h hw]
    apply abs_blend _ _ _ ha hb he
    · rw [p.physicalRow_eq]
      exact hu.field k hk
    rw [p.physicalRow_eq]
    exact hv.field k hk
  rw [← p.productRow_eq h hw]
  apply abs_blend _ _ _ ha hb he
  · rw [p.productRow_eq]
    exact hu.mixed
  rw [p.productRow_eq]
  exact hv.mixed

end Shot

variable {n : ℕ}

def Allowed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N c : ℝ) (n : ℕ)
    (w : Input) : Set State :=
  {a | ∀ {L A : ℝ} (g : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → A < -w.1 →
    -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w → (∀ᶠ u in 𝓝 w, g.Room u) →
    ∀ (p : g.Shot (-N/100)) (h : g.Room w),
      ‖direction a‖ ≤ Real.exp (8*A) ∧ p.Physical h (direction a) (Real.exp (-(2*c*N)))}

theorem allowed_convex (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N c : ℝ) (n : ℕ) (w : Input) :
    Convex ℝ (Allowed W φ m B J R N c n w) := by
  intro u hu v hv a b ha hb he
  intro L A g hA hl hs ht hc hw p h
  obtain ⟨hu₁,hu₂⟩ := hu g hA hl hs ht hc hw p h
  obtain ⟨hv₁,hv₂⟩ := hv g hA hl hs ht hc hw p h
  have hh : a • direction u + b • direction v = direction (a • u + b • v) := by
    ext <;> simp [direction,he]
  rw [← hh]
  refine ⟨?_,p.physical_convex h hw _ hu₂ hv₂ ha hb he⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu₁ ha)
    (mul_le_mul_of_nonneg_left hv₁ hb)).trans_eq (by rw [← add_mul,he,one_mul])

end Gauge
end Critical.Shield.Method.Vary
