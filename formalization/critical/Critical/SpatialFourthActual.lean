import Critical.SpatialFourthSource
import Critical.SpatialRecord
import Critical.SpatialScarcity
import Critical.SpatialRange

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthActualFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthActualProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J : ℝ}

def Fourth.Regular (S : Sample Z) (y : Z) (w ξ A β M : ℝ) : Prop :=
  ∀ {u} (top : Top S y u w ξ A) {L : ℝ}, ‖u‖ ≤ L → w^2*‖S.A y ⟨u,top.dom⟩‖ ≤ L →
    Fourth.Cost u (Real.exp (β*M/500)*L^2)

theorem record_micro (h : Method.AdmissibleRecord W₀ φ q m L B J a) :
    Real.exp (-3*a.i.length) ≤ a.τ := by
  obtain ⟨N,p,r,h,_,_,_,_,_,_,rfl⟩ := h
  exact terminal_micro h.hb h.hl (h.bottom.trans h.low) (i := p.i) rfl

theorem ScarceAt.fourth (h : ScarceAt W₀ φ m L B J K) (hξ : 0 ≤ ξ) (hA : 0 ≤ A) :
    ∀ᶠ M : ℝ in atTop, ∀ {a : Course (Space Ω) m} {j : ℕ} {t : ℝ},
      a.i.length = M → Method.AdmissibleRecord W₀ φ q m L B J a → Face a t j →
      Method.priorSafe a P j → Method.nearCap a P (K*a.i.variance)
        (coupling a.i.strength a.i.ε) j t →
      ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
        ∀ z ∉ E, Fourth.Regular (a.pre j) z (Real.exp t) ξ A β M := by
  obtain ⟨γ,hγ,hh⟩ := h
  obtain ⟨o,ho⟩ := optics_at (Space Ω) q.beta hγ
  obtain ⟨p⟩ := threshold o q ξ
  obtain ⟨H,hs⟩ := hh _ _ _ _ (div_pos o.hk (by norm_num : (0:ℝ) < 6))
    o.hγ ho p.positive p.unit p.large
  filter_upwards [hs,modest o q ξ H,fourth_small o q ξ H hA q.setup.bound,face_large q.beta]
    with M hrare hm hc ht
  intro a j t hM ha hf hp hn
  subst M
  obtain ⟨G,hG,h⟩ := record_channel ha hf ht
  obtain ⟨E,hE,hp',he⟩ := h.fourth_uniform p rfl (record_micro ha) hm hξ hA
    (hrare rfl ha hf hp hn) hc
  exact ⟨E,hE,hp',fun z hz => he z hz (bare_of_origin ha.origin z)⟩

end Critical.Shield.Spatial
