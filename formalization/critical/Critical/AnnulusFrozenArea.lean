import Critical.AnnulusBallList
import Critical.AnnulusFrozenDiscount
import Critical.TransitFrozenOptions

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenAreaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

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
namespace Room
open Shot Shot.Backheat Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {i l n f o a b : ℕ} {u σ H η : ℝ} {μ : Measure (ℕ → Ω)}
  {h : s.Room w} {E : Set (ℕ → Ω)} {T : (ℕ → Ω) → Op}
local notation "touching" => fun x => h.frozen_touch l x \ E
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)

def frozenEntry (s : Gauge W φ m B A) (i : ℕ) (σ : ℝ) (T : (ℕ → Ω) → Op)
    (u : PT) (z : ℕ → Ω) :=
  (σ * (s.grid.t (i+1))^3) *
    ‖physicalHeatSmoothedKernel (Shot.warm_pos (s.grid.pos (i+1))) (T z) u‖

theorem frozenEntry_meas (ht : StronglyMeasurable T) (y : PT) :
    Measurable (frozenEntry s i σ T y) := by
  have hc : Continuous (fun t : Op => physicalHeatSmoothedKernel
        (Shot.warm_pos (s.grid.pos (i+1))) t y) := by
    unfold physicalHeatSmoothedKernel
    fun_prop
  exact measurable_const.mul (hc.comp_stronglyMeasurable ht).norm.measurable

def frozenAhead (s : Gauge W φ m B A) (i l a b : ℕ) (u H σ : ℝ)
    (μ : Measure (ℕ → Ω)) (E : Set (ℕ → Ω)) (T : (ℕ → Ω) → Op) :=
  ∀ y, ∃ F, Measurable F ∧ PiecesAt s l a b u H F ∧ ∀ᵐ z ∂μ,
    z ∉ E → frozenEntry s i σ T y z ≤ F z

theorem frozen_entry_paid (hm : μ ≤ ν₀) (hs : 0 ≤ σ) (hh : 0 ≤ H)
    (hd : h.FrozenDiscount l a b u) (ht : StronglyMeasurable T)
    (hp : frozenAhead s i l a b u H σ μ E T) (he : MeasurableSet E)
    (x : UnitTorus) (y : PT) :
    Bound (μ.restrict ((touching) x)) 128 (frozenEntry s i σ T y) ((A^(32+b))⁻¹*H) := by
  obtain ⟨F,hF,h₁,h₂⟩ := hp y
  have hs₀ := (hd hh hF h₁ x).mono_measure (Measure.restrict_le_self (s:=(touching) x) |>.trans hm)
  have he₀ := (h.frozen_touch_section l x).diff he
  refine hs₀.major (frozenEntry_meas ht y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae h₂,ae_restrict_mem he₀] with z hz hz'
  have hn : 0 ≤ frozenEntry s i σ T y z :=
    mul_nonneg (mul_nonneg hs (pow_nonneg (s.grid.pos _).le _)) (norm_nonneg _)
  rw [indicator_of_mem hz'.1,Real.norm_of_nonneg hn]
  exact (hz hz'.2).trans (le_abs_self _)

theorem frozen_area_moment [IsFiniteMeasure μ] (hs : 0 < σ) (ht₀ : StronglyMeasurable T)
    (hR : t₀ ≤ A^o*s.grid.t (i+1)) (x : UnitTorus)
    (hc : ∀ y, Bound μ 128 (frozenEntry s i σ T y) H) :
    Bound μ 128 (fun z => σ*Board.area s l i (T z) x) (A^(12+o*3)*H) := by
  have ht := s.grid.pos (i+1)
  have hr := s.grid.pos (l+1)
  have hn := s.pos
  have hH := (hc (0,0)).pos
  let R := 24*(A^2*Real.sqrt (s.grid.t (l+1)))
  have hb : 0 < R := by unfold R; positivity
  have hw := (window_rms (by decide : (64:ℕ) ≠ 0) (Shot.warm_pos ht) ht₀ x hb hH
    (show 0 ≤ σ*(s.grid.t (i+1))^3 by positivity) hc).scale ((t₀)/(s.grid.t (i+1))^3)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (t₀)/(s.grid.t (i+1))^3),←mul_assoc] at hw
  have he (y : ℝ) : ((t₀)/(s.grid.t (i+1))^3) • (σ*(s.grid.t (i+1))^3*y) =
      σ*((t₀)*y) := by
    rw [smul_eq_mul]
    field_simp
    ring
  simp only [he] at hw
  exact hw.mono (mul_le_mul_of_nonneg_right (Board.price_ratio ht hr s.large hR) hH)

end Room
end Gauge
end Critical.Shield.Method.Vary
