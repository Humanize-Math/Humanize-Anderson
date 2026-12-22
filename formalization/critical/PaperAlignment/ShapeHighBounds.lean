import PaperAlignment.ShapeHighPeel

/-! The cap in the scan is a fixed real number, independent of the
profile. It can be embedded into the older pointwise comparison by
enlarging the auxiliary mass constant. Only a lower bound for the
latter comparison height is used. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighBounds : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {β B L J κ : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set Alarm.Mass.Force Point.High

open TwoLoop.Return.FinitePart

def SegmentPositiveFrom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J κ : ℝ)
    (rates : Contact.Rates) (e : TailRange) (H : ℝ) : Prop :=
  ∀ K > 0, H ≤ K → ∀ η > 0, ∀ᶠ N in atTop, ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W (segment φ ψ t ht) q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := κ * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x → Above a P j x K η e

namespace Look

structure FixedCap (b : Look Ω m) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B J κ : ℝ) (rates : Contact.Rates)
    (e : TailRange) (K : ℝ) : Prop where
  record : AdmissibleRecord W φ q m L B J b.a
  level : b.j ≤ b.a.r.k
  arc : b.x ∈ b.a.r.arc b.j
  cap : let g := coupling b.a.i.strength b.a.i.ε
        nearCap b.a P (κ * g^2) g b.j b.x
  safe : priorSafe b.a P b.j
  past : Past b.a P b.j rates e K
  first : FirstAt b.a P b.j b.x
  window : b.z ∈ Icc (roughThreshold e.f b.N 4) e.z
  near : b.distance ≤ K*(1+|Real.log b.z|)

theorem FixedCap.valid {b : Look Ω m} {K : ℝ} (h : b.FixedCap W φ L B J κ rates e K) :
    b.Valid W φ L B (max J (max κ 1)) rates e K := by
  let D := max J (max κ 1)
  have hj : J ≤ D := le_max_left _ _
  have hk : κ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hd : 0 ≤ D := zero_le_one.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hr : κ ≤ rates.height φ β D := by
    have hu : 0 ≤ (φ.exists_initialNoiseTest_scale.choose^2+D)/β :=
      div_nonneg (add_nonneg (sq_nonneg _) hd) q.setup.beta.le
    exact hk.trans (((le_add_of_nonneg_right hu).trans
      (le_add_of_nonneg_right zero_le_one)).trans (le_max_left _ _))
  refine ⟨?_,h.level,h.arc,?_,h.safe,h.past,h.first,h.window,h.near⟩
  · obtain ⟨N,p,r,d,hf,hp,hδ,hm,hx,hG,ha⟩ := h.record
    exact ⟨N,p,r,d,hf,hp,hδ,hm.trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) (sq_nonneg _)),hx,hG,ha⟩
  · let g := coupling b.a.i.strength b.a.i.ε
    have hs := mul_le_mul_of_nonneg_right hr (sq_nonneg g)
    obtain ⟨h₁,h₂,h₃⟩ := h.cap
    exact ⟨fun i hi x hx => (h₁ i hi x hx).trans_le hs,
      fun y hy hlt => (h₂ y hy hlt).trans_le hs,h₃.trans (add_le_add hs le_rfl)⟩

end Look
end PointCut
end Critical.Shield.Method
end
