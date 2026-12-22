import PaperAlignment.FixedCompact
import PaperAlignment.FixedConvex
import PaperAlignment.FixedCell
import PaperAlignment.SpeedRestriction

/-! Convex restrictions on the velocity that control the entire prescribed band. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (DirectionTest)



namespace Gauge
open Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def ReferenceAllowed (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (n : ℕ)
    (w : Input) : Set State :=
  {a | N < (n:ℝ)+1 → ∀ {L A X : ℝ} (g : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → A < -w.1 →
    -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w → (∀ᶠ u in 𝓝 w, g.Room u) →
    ∀ (p : g.Shot (-N/100)) (h : g.Room w), g.Large X N →
      (ν₀).real (h.safe (g.grid.firstFace (-N/100)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) →
      ‖direction a‖ ≤ Real.exp (8*A) ∧ ∀ x₀ ∈ Band w (β/1024), ∀ hx₀ : Allows β w x₀,
        p.AtReference h hx₀ (direction a) (Real.exp (-(2*(1/24000)*N)))}

theorem reference_convex (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (n : ℕ) (w : Input) :
    Convex ℝ (ReferenceAllowed W φ m B J R N n w) := by
  intro u hu v hv a b ha hb he
  intro hstrip L A X g hA hl hs ht hc hw p h gL hsafe
  obtain ⟨hu₁,hu₂⟩ := hu hstrip g hA hl hs ht hc hw p h gL hsafe
  obtain ⟨hv₁,hv₂⟩ := hv hstrip g hA hl hs ht hc hw p h gL hsafe
  have hh : a • direction u + b • direction v = direction (a • u + b • v) := by
    ext <;> simp [direction,he]
  rw [← hh]
  refine ⟨?_,fun x₀ hx hx₀ => p.ref_convex h gL hx₀ hw (band_slice q.beta hx) hl hu₁ hv₁
    ha hb he (hu₂ x₀ hx hx₀) (hv₂ x₀ hx hx₀)⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu₁ ha)
    (mul_le_mul_of_nonneg_left hv₁ hb)).trans_eq (by rw [← add_mul,he,one_mul])

def guardReference (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ)
    (D : DirectionTest) : DirectionTest where
  allowed N n w := D.allowed N n w ∩ ReferenceAllowed W φ m B J R N n w
  convex N n w := (D.convex N n w).inter (reference_convex W φ m B J R N n w)

variable {D₀ : DirectionTest} {v : State}
theorem ref_off (hx : ¬ActiveCenter W φ m B J R N n w) (h : D₀.Near N n w v) :
    (guardReference W φ m B J R D₀).Near N n w v := by
  by_cases hn : N < (n:ℝ)+1
  · have hh : ¬NearSite W φ m B J R N n w := fun hu => hx ⟨hn,hu⟩
    filter_upwards [h,not_frequently.mp hh] with u hu ht
    refine ⟨hu,?_⟩
    intro _ L _ _ _ _ _ _ _ hs
    exact (ht ⟨L,hs⟩).elim
  exact h.mono fun _ hu => ⟨hu,fun ha => (hn ha).elim⟩

end Gauge
end Critical.Shield.Method.Vary
