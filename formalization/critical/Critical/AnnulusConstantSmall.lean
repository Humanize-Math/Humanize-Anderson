import Critical.AnnulusConstantCap
import Critical.AnnulusHeatEvent
import Critical.TransitPointSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantSmallBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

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

namespace Shot

variable (p : s.Shot y) (h : s.Room w)
local instance annularConstantSmallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularConstantSmallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel
open Tangent.Cylindrical.Local
open Shot (constantDirection)
open scoped ScoreNoise






local notation "a₀" => h.contact p.bound p.arc
local notation "j₀" => s.grid.firstFace y

theorem scalar_cap (ha : A ≤ -w.1) (hr : 0 ≤ R) (hn : 2560*R ≤ N)
    (hq : w.2.1.2.1^2 * N ≤ 64) (hN : 0 < N)
    (ht : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hy : y ≤ -A/100) :
    (a₀).base*|∫ z, Alarm.Kernel.constant (a₀).field z ∂ν₀| ≤ 1/4 := by
  have he := ht j₀ p.bound y p.arc hy
  rw [h.measured_height p.bound p.arc ha,abs_mul,abs_of_pos (a₀).positive] at he
  have hv : (s.rolling (-w.1) w.2.1).i.variance = w.2.1.2.1^2 := by
    rw [← s.fixed_rolling ha]
    exact congrArg (·^2) (values h.pos _ h.inside).2.1
  have hb : (a₀).base ≤ (a₀).S := by
    rw [Contact.base_eq]
    linarith only [Real.add_one_le_exp (-(a₀).S)]
  rw [hv] at he
  refine (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (he.trans ?_)
  apply le_of_mul_le_mul_right _ hN
  linarith only [mul_le_mul_of_nonneg_left hq hr,hn]

include p in
theorem discounted_shot (hu : β ≤ 1/100000000) (hl : N ≤ A) (hh : A ≤ 2*N)
    (hy : y ≤ -A/100) : s.Shot (-N/100) := by
  have hn : 0 < N := by linarith only [s.pos,hh]
  have h₁ : s.grid.logPoint 0 ≤ -N/100 :=
    (s.grid.logPoint_mono (Nat.zero_le (j₀))).trans (p.arc.1.trans (hy.trans (by linarith only [hl])))
  have h₂ : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he : -N/100 ≤ s.grid.logPoint s.grid.k := by
    rw [h₂]
    linarith only [mul_le_mul_of_nonneg_right hu s.pos.le,hh,hn]
  exact ⟨(s.grid.first_spec h₁ he).1,(s.grid.first_spec h₁ he).2⟩

theorem calibration_safe (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N →
      ∀ {n : ℕ} {A y : ℝ} {w : Input} {s : Gauge W φ m B A},
        ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
        (∀ᶠ u in 𝓝 w, s.Room u) → A ≤ 2*N → y ≤ -A/100 →
        ∀ (_ : s.Shot y) (h : s.Room w),
          (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) := by
  filter_upwards [center_safe W φ m J R hu hc] with N hf
  intro hv n A y w s ha he hA hw hh hy p h
  have hl := (le_max_left N (n:ℝ)).trans hA.ge
  have r := p.discounted_shot hu hl hh hy
  have hi := s.grid.first_le (hy.trans ((show -A/100 ≤ -N/100 by
    linarith only [hl]).trans r.arc.2))
  exact (measureReal_mono (Set.compl_subset_compl.mpr (later_safe h hi))).trans
    (hf hv ha he hA hw r h)

end Shot
end Gauge
end Critical.Shield.Method.Vary
