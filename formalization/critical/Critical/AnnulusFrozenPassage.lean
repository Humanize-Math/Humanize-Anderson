import Critical.AnnulusFrozenArea

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenPassageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem frozen_passage [IsFiniteMeasure μ] (hm : μ ≤ ν₀)
    (hs : 0 < σ) (hh : 0 ≤ H) (hd : h.FrozenDiscount l a b u)
    (ht : StronglyMeasurable T) (hp : frozenAhead s i l a b u H σ μ E T)
    (he : MeasurableSet E) (hR : t₀ ≤ A^o*s.grid.t (i+1)) :
    Guard μ (touching) (fun z x => σ*Board.area s l i (T z) x)
      (A^(12+o*3)*((A^(32+b))⁻¹*H)) := by
  have he₀ : MeasurableSet {z : (ℕ → Ω) × UnitTorus | z.1 ∈ (touching) z.2} :=
    (h.frozen_touch_measurable l).diff (he.preimage measurable_fst)
  refine Guard.paid he₀ ?_ ?_ ?_ ?_
  · exact measurable_const.mul (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (window_measured (Shot.warm_pos (s.grid.pos (i+1))) ht
        (24*(A^2*Real.sqrt (s.grid.t (l+1)))))))
  · exact fun _ _ => mul_nonneg hs.le (mul_nonneg (s.grid.pos _).le (Real.sqrt_nonneg _))
  · intro z
    have hc : Continuous (fun x => σ*Board.area s l i (T z) x) :=
      continuous_const.mul (continuous_const.mul
        (Real.continuous_sqrt.comp (window_cont (Shot.warm_pos (s.grid.pos (i+1)))
          (T z) (24*(A^2*Real.sqrt (s.grid.t (l+1)))))))
    obtain ⟨D,hD⟩ := isCompact_univ.bddAbove_image hc.continuousOn
    exact ⟨D,fun x => hD ⟨x,mem_univ _,rfl⟩⟩
  intro x
  exact (frozen_area_moment hs ht hR x (frozen_entry_paid hm hs.le hh hd ht hp he x)).indicator
    ((h.frozen_touch_section l x).diff he)

def frozenHistory (s : Gauge W φ m B A) (l a b : ℕ) (u H : ℝ)
    (μ : Measure (ℕ → Ω)) (E : Set (ℕ → Ω)) (G : (ℕ → Ω) → UnitTorus → ℝ) :=
  ∃ F, Board.Visible s l a b u H F ∧ ∀ᵐ z ∂μ, z ∉ E → ∀ x, G z x ≤ F z x

theorem frozen_history (hm : μ ≤ ν₀) (hh : 0 ≤ H) (hd : h.FrozenDiscount l a b u)
    {G : (ℕ → Ω) → UnitTorus → ℝ} (hp : frozenHistory s l a b u H μ E G) :
    Guard μ (touching) G ((A^(32+b))⁻¹*H) := by
  obtain ⟨F,⟨hF,h₁,h₂,h₃⟩,h₄⟩ := hp
  have he : Guard μ (h.frozen_touch l) F ((A^(32+b))⁻¹*H) := by
    refine Guard.paid (h.frozen_touch_measurable l) hF h₁ h₂ ?_
    intro x
    have hm' : Measurable (fun z => F z x) := hF.comp (measurable_id.prodMk measurable_const)
    exact (hd hh hm' (h₃ x) x).mono_measure hm
  obtain ⟨Y,hY,hy,hb,hc,hm'⟩ := he
  refine ⟨Y,hY,hy,hb,hc,?_⟩
  filter_upwards [h₄,hm'] with z hz hz'
  exact fun x hx => (hz hx.2 x).trans (hz' x hx.1)

end Room
end Gauge
end Critical.Shield.Method.Vary
