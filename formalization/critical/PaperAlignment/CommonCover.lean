import PaperAlignment.CommonSpatial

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

open ProbabilityTheory

theorem match_reading {v : Contact Ξ β} (hy : y.a = v.a) (ht : y.s = v.s)
    {ω : Space Ω} {z : Ξ} (he : y.b.A ω = v.b.A z) (p : Pair) :
    paperHeatEntry y hσ hu ω p = reconstructed v hσ hu z p := by
  have hh : y.G ω = v.G z := by
    have hj := y.inverse ω
    rw [Contact.T,he,hy,ht] at hj
    exact hj.unique (v.inverse z)
  have he' : y.S = v.S := by rw [Contact.S,Contact.S,ht]
  have hl (x : UnitTorus) : MatrixSmoothing.leg y.a hσ hu y.positive x =
      MatrixSmoothing.leg v.a hσ hu v.positive x := by
    have h' (s v' : ℝ) (hs : 0 < s) (hv : 0 < v') (he : s = v') :
        MatrixSmoothing.leg y.a hσ hu hs x = MatrixSmoothing.leg v.a hσ hu hv x := by
      subst v';rw [hy]
    exact h' _ _ _ _ he'
  rw [← reconstructed_eq,reconstructed,reconstructed,hl,hl,hh,hy,ht,he']

def ActualFall (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (C c M : ℝ) : Prop :=
  ∀ (s : Gauge W φ m B M) {J : ℝ} {x : Trajectory.Body} {i : ℕ} {t : ℝ}
    {y : Contact (Space Ω) β},
    Trajectory.Body.Safe β J M x → Face (s.sample x) t i → Solution (s.sample x) i t y →
    Falls (supply P) (paperHeatEntry y hσ hu) (Real.exp t) C c

theorem actual_fall (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hprof : m.Profiles) (hσ : 0 < σ) (hu : σ ≤ 1) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ M in atTop, ActualFall W φ m B hσ hu C c M := by
  obtain ⟨A,C,c,hA,hC,hc,h⟩ := tape_locality W φ q m (L := 2) (B := B) hσ hu hprof
  refine ⟨Slots.prefactor (Fin 2) A c*C^2,c/Slots.span (Fin 2),
    mul_nonneg (Slots.prefactor_nonneg _ _ _) (sq_nonneg _),div_pos hc (Slots.span_pos _),?_⟩
  filter_upwards [h] with M hm
  intro s J x i t y hx hf hy
  let p := record s.pos x
  let r := s.mesh x
  let u := r.onArc hf.bound hf.inside
  let j := u.k-1
  let T := m.data W φ p.i r j
  have hp := Trajectory.Body.principal s.pos x hx s.large
  let v := m.tapeContact W φ q p r (s.start x) (s.fits_at x) hp s.step u j
  have he : paperHeatEntry y hσ hu = reconstructed v hσ hu ∘ T := by
    funext w p'
    refine match_reading hσ hu (v := v) hy.symbol ?_ ?_ p'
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
    hk (Real.sqrt_pos.mpr (time_pos _)) hc hC.le (zero_lt_one.trans_le hA) hd

end Comparison
end Critical.Shield.Reset
