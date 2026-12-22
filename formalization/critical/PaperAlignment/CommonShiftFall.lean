import PaperAlignment.CommonShiftTape

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftFallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open ProbabilityTheory

def RevisedFall (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (C c M : ℝ) : Prop :=
  ∀ (s : Gauge W φ m B M) {J : ℝ} {x : Trajectory.Body} {i : ℕ} {t : ℝ}
    {y : Contact (Space Ω) β},
    Trajectory.Body.Safe β J M x → Face (s.sample x) t i → Solution (s.sample x) i t y → ∀ d₀ : Reference y,
    Falls (supply P) (paperHeatEntry d₀.changed hσ hu) (Real.exp t) C c

theorem revised_fall (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hprof : m.Profiles) (hσ : 0 < σ) (hu : σ ≤ 1) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ M in atTop, RevisedFall W φ m B hσ hu C c M := by
  obtain ⟨A,C,c,hA,hC,hc,h⟩ := shifted_locality W φ q m (L := 2) (B := B) hσ hu hprof
  refine ⟨Slots.prefactor (Fin 2) A c*C^2,c/Slots.span (Fin 2),
    mul_nonneg (Slots.prefactor_nonneg _ _ _) (sq_nonneg _),div_pos hc (Slots.span_pos _),?_⟩
  filter_upwards [h] with M hm
  intro s J x i t y hx hf hy d₀
  let p := record s.pos x
  let r := s.mesh x
  let u := r.onArc hf.bound hf.inside
  let j := u.k-1
  let T := m.data W φ p.i r j
  have hp := Trajectory.Body.principal s.pos x hx s.large
  let v := m.tapeContact W φ q p r (s.start x) (s.fits_at x) hp s.step u j
  let d₁ := match_anchor d₀ v (show y.a = v.a from hy.symbol)
  have he : paperHeatEntry d₀.changed hσ hu = revised d₁ hσ hu ∘ T := by
    funext w p'
    refine match_revised hσ hu (v := v) d₀ hy.symbol ?_ ?_ p'
    · change y.s = -t
      exact neg_eq_iff_eq_neg.mp hy.time
    rw [hy.phase]
    exact (data_potential W φ q m p r (s.start x) (s.fits_at x) hp s.step u w
      (p.i.y*Real.sqrt p.G.det/p.i.length - 1)).symm
  obtain ⟨hd,hk⟩ := hm p r (s.start x) (s.fits_at x) hp s.step u
  have hw : Real.sqrt (time u.s) = Real.exp t := by
    change Real.sqrt (Real.exp (- -t)^2) = Real.exp t
    rw [neg_neg,Real.sqrt_sq (Real.exp_pos _).le]
  rw [he,← hw]
  exact data_falls W φ m p.i r (prior_index W φ q p r (s.start x) u)
    (hk d₁) (Real.sqrt_pos.mpr (time_pos _)) hc hC.le (zero_lt_one.trans_le hA) hd

end Comparison
end Critical.Shield.Reset
