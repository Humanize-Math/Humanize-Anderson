import Critical.AnnulusFrozenPropagation
import Critical.TransitFrozenStrong

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenObstacleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance annulusFrozenObstacleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenObstacleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}



def bareSpot (π : ℕ → H →L[ℝ] RealTorusL2) (j : ℕ) (d : H) (x : UnitTorus) :=
  ((h.channels j (Fin.last j)).lift (π j d)).val x

variable (π : ℕ → H →L[ℝ] RealTorusL2)

theorem muted_seed :
    ∀ᵐ z ∂ν₀, h.Dry z → ∀ (d : H) (x : UnitTorus) (R : ℝ),
      (∀ y, dist y x ≤ R → h.bareSpot π 0 d y = 0) →
      Muted (h.frozenNoise π 0 z d) x R := by
  have hp := (h.frozen_observed π (Nat.zero_le _)).and (h.accurate 0)
  filter_upwards [hp] with z hz
  intro hs d x R hu
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape 0) (h.measured_tape 0) hp
    (h.tape 0 z) (h.combined π 0 d)
  have l := h.frozen_leg (Nat.zero_le _) hz.1 (fun n => (ha n).1) ht ch
  have hl : h.Leg 0 z θ a (h.frozenNoise π 0 z d) := by
    refine ⟨l.ne,l.small,?_,?_⟩
    · simpa only [h.frozen_zero] using l.price
    · simpa only [h.frozen_zero] using l.slope
  have hd := h.initial_range hl hs (h.raw_initial_chord hz.2 (fun n => (ha n).2) ch)
  let V := -(h.rawMap (h.combined π 0 d 0))
  rw [hd]
  intro f hf
  have hb : torusMultiplication V (f:UnitTorusL2) = 0 := by
    apply Lp.ext
    filter_upwards [hf,torusMultiplication_coe V (f:UnitTorusL2),Lp.coeFn_zero ℂ 2
      (volume : Measure UnitTorus)] with y hy he hz
    rw [he,hz]
    by_cases hr : dist y x ≤ R
    · have h₀ : V y = 0 := by
        change -(w.2.1.2.1 • (h.bareSpot π 0 d y:ℂ)) = 0
        rw [hu y hr,Complex.ofReal_zero,smul_zero,neg_zero]
      rw [h₀,zero_mul]
      rfl
    · rw [hy hr,mul_zero]
      rfl
  change ⟪torusMultiplication V (f:UnitTorusL2),(f:UnitTorusL2)⟫_ℂ = 0
  rw [hb,inner_zero_left]

theorem muted_step (hj : j < s.grid.k) (hn : 1 ≤ (⌊A⌋₊:ℝ)) :
    ∀ᵐ z ∂ν₀, h.FrozenClean j z → ∀ (d : H) (x : UnitTorus) (R : ℝ),
      Muted (h.frozenNoise π j z d) x
        (R + m.reach ⌊A⌋₊ (Real.sqrt (s.grid.t (j+1)))) →
      (∀ y, dist y x ≤ R + Real.sqrt (s.grid.t (j+1)) → h.bareSpot π (j+1) d y = 0) →
      Muted (h.frozenNoise π (j+1) z d) x R := by
  have hp : ∀ᵐ z ∂ν₀, h.FrozenObserved π hj.le z ∧
      h.FrozenObserved π (show j+1 ≤ s.grid.k from hj) z ∧ h.Accurate (j+1) z :=
    (h.frozen_observed π hj.le).and ((h.frozen_observed π (show j+1 ≤ s.grid.k from hj)).and (h.accurate (j+1)))
  filter_upwards [hp] with z hz
  intro hs d x R hu hv
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape (j+1)) (h.measured_tape (j+1)) hp
    (h.tape (j+1) z) (h.combined π (j+1) d)
  have h₁ := h.frozen_leg hj.le hz.1 (fun n => (ha n).1) ht (h.previous ch)
  have h₂ := h.frozen_leg (show j+1 ≤ s.grid.k from hj) hz.2.1 (fun n => (ha n).2.1) ht ch
  have ht := FrozenLeg.auxiliary_shift hz.2.2 (fun n => (ha n).2.2) ch
  refine h₁.muted_next hj h₂ hn hs hu ?_ ht
  intro y hy
  change ((⌊A⌋₊:ℝ)⁻¹ * (Real.sqrt (s.grid.t (j+1)))^2) • h.bareSpot π (j+1) d y = 0
  rw [hv y hy,smul_zero]

end Room
end Gauge
end Critical.Shield.Method.Vary
