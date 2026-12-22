import Critical.MeanClosed
import Critical.AlarmPriorSmooth
import Critical.JointPointPrefix

/-! The two original integral tests are consequences of local
estimates for the nonlinear error. A separate mixed derivative
is needed for the marked probe. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanResidualFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}


def Residual (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (r : Contact.Rates) : Prop :=
  PrefixSmooth W φ q m L B J r ∧
    ∃ V D d : ℝ, 0 ≤ V ∧ 0 ≤ D ∧ 0 < d ∧ ∀ c > 0, ∃ e : TailRange,
      e.z ≤ 1 ∧ e.c ≤ c ∧ PointCut.Profiles W φ m L B J r e V D ∧
        PointCut.LocalStep W φ m L B J r e d

theorem residual_scans (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L J : ℝ)
    (b : Family m) (hb : 0 < B) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, Residual W φ m L B J (rateAt l) →
      Scans W φ m L B J (rateAt l) := by
  filter_upwards [peel W φ m L J b.profiles b.moving hb] with l hl
  rintro ⟨hs,V,D,d,hv,hD,hd,h⟩
  obtain ⟨c,hc,he⟩ := PointCut.estimates W φ m L B J (rateAt l) b.moving hT hv hD hd
  obtain ⟨e,hu,hc',h₁,h₂⟩ := h c hc
  have hp := he e hu hc' h₁ h₂
  have ht := hl e hu hp
  refine ⟨?_,e,hu,covariance W φ m L J _ b.profiles b.moving hb hu,hp⟩
  intro v hv ha t step
  obtain ⟨r⟩ := AdmissibleRecord.reference hv (fun n => (ha n).1)
  exact (hs v hv ha t step).anchors b.profiles b.moving hv r (ht.retained_anchors hb b hv ha step)
    (fun n => (ha n).1.origin)

end MeanPath
end Critical.Shield.Method
