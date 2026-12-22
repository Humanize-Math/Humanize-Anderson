import PaperAlignment.CommonTape

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster

local notation "Quad" => (UnitTorus × UnitTorus) × (UnitTorus × UnitTorus)
variable {L c w : ℝ} {K₀ : Tape j → Pair → ℂ}

def covariance (μ : Measure Ξ) (F : Ξ → Pair → ℂ) (p : Quad) :=
  (∫ z, conj (F z p.1)*F z p.2 ∂μ) -
    (∫ z, conj (F z p.1) ∂μ)*(∫ z, F z p.2 ∂μ)

def inputs (K : Tape j → Pair → ℂ) (p : Quad) : Fin 2 → Tape j → ℂ :=
  ![fun z => conj (K z p.1),fun z => K z p.2]

def start (p : Quad) : Fin 2 → UnitTorus := ![p.1.1,p.2.1]
def stop (p : Quad) : Fin 2 → UnitTorus := ![p.1.2,p.2.2]

theorem ScaledKernel.pair (h : ScaledKernel K₀ w A C c) (p : Quad) :
    Slots (inputs K₀ p) (start p) (stop p) w (A*w) C c := by
  constructor
  · intro i
    fin_cases i
    · exact Complex.continuous_conj.measurable.comp (h.meas _)
    · exact h.meas _
  · intro i z
    have he : ‖inputs K₀ p i z‖ = ‖K₀ z (start p i,stop p i)‖ := by
      fin_cases i
      · exact Complex.norm_conj _
      · rfl
    rw [he]
    exact h.size _ _ _
  · intro R hr i z u hx
    have he : ‖inputs K₀ p i z - inputs K₀ p i u‖ =
        ‖K₀ z (start p i,stop p i) - K₀ u (start p i,stop p i)‖ := by
      have hh (a b : ℂ) : ‖conj a - conj b‖ = ‖a-b‖ := by rw [← map_sub,Complex.norm_conj]
      fin_cases i
      · exact hh _ _
      · rfl
    rw [he]
    exact h.localize hr hx _

def diameter (p : Quad) :=
  max (dist p.1.1 p.1.2) (max (dist p.1.1 p.2.1) (dist p.1.1 p.2.2))

def Falls (μ : Measure Ξ) (F : Ξ → Pair → ℂ) (w C c : ℝ) :=
  ∀ p : Quad, ‖covariance μ F p‖ ≤ C*Real.exp (-(c*(diameter p/w)))

theorem ScaledKernel.falls {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {T : Ξ → Tape j} (h : ScaledKernel K₀ w A C c) (hw : 0 < w)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < A) (ht : Measurable T)
    (hs : SpatialSplit μ T (A*w)) :
    Falls μ (K₀ ∘ T) w (Slots.prefactor (Fin 2) A c*C^2) (c/Slots.span (Fin 2)) := by
  intro p
  have he : covariance μ (K₀ ∘ T) p =
      uvOrderedCumulant μ (fun i z => inputs K₀ p i (T z)) := by
    rw [uvOrderedCumulant_two]
    rfl
  have hd : ∃ (i : Fin 2) (b : Bool),
      diameter p = dist (start p 0) (if b then start p i else stop p i) := by
    unfold diameter
    rcases le_total (max (dist p.1.1 p.2.1) (dist p.1.1 p.2.2)) (dist p.1.1 p.1.2) with h|h
    · exact ⟨0,false,max_eq_left h⟩
    rw [max_eq_right h]
    rcases le_total (dist p.1.1 p.2.2) (dist p.1.1 p.2.1) with g|g
    · exact ⟨1,true,max_eq_left g⟩
    exact ⟨1,false,max_eq_right g⟩
  obtain ⟨i,b,hd⟩ := hd
  rw [he,hd]
  simpa only [Fintype.card_fin] using (h.pair p).every hw hc hC ha hs ht 0 i true b

end Comparison
end Critical.Shield.Reset
