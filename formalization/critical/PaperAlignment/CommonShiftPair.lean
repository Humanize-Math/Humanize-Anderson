import PaperAlignment.CommonShiftFall
import PaperAlignment.CommonShiftScaled

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {d θ : ℝ}

theorem revised_near {v : Contact Ξ β} (p p' : Reference v)
    (hs : v.S ≤ 1) (hd : 0 ≤ d) (hh : ∀ i j, |p.G i j-p'.G i j| ≤ d) (z : Ξ) (u : Pair) :
    ‖revised p hσ hu z u-revised p' hσ hu z u‖ ≤ (512*(heatConstant σ/β)^2)*d := by
  let f := fun _ : Bool => z
  have he := (duplicate p f).entry_near (duplicate p' f) hσ hu hs hd hh (tip true) u
  rw [revised_copy,revised_copy] at he
  exact he

def FallDelta (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1) (C c M θ : ℝ) : Prop :=
  ∀ (s : Gauge W φ m B M) {J : ℝ} {x : Trajectory.Body} {i : ℕ} {t : ℝ}
    {y : Contact (Space Ω) β},
    Trajectory.Body.Safe β J M x → Face (s.sample x) t i → Solution (s.sample x) i t y →
    y.S ≤ 1 → ∀ p p' : Reference y, ∀ {d : ℝ}, 0 ≤ d → (∀ i j, |p.G i j-p'.G i j| ≤ d) →
    Falls (supply P) (fun z u => paperHeatEntry p.changed hσ hu z u -
      paperHeatEntry p'.changed hσ hu z u) (Real.exp t) (C*(d^θ)^2) c

theorem delta_fall (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hprof : m.Profiles) (hσ : 0 < σ) (hu : σ ≤ 1) (hθ : 0 ≤ θ) (ht : θ < 1) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ M in atTop, FallDelta W φ m B hσ hu C c M θ := by
  obtain ⟨A,C,c,hA,hC,hc,h⟩ := shifted_locality W φ q m (L := 2) (B := B) hσ hu hprof
  let D := 512*(heatConstant σ/β)^2
  let E := (2*D)^θ*(2*C)^(1-θ)
  let a := c*(1-θ)
  have he : 0 < a := mul_pos hc (sub_pos.mpr ht)
  refine ⟨Slots.prefactor (Fin 2) A a*E^2,a/Slots.span (Fin 2),
    mul_nonneg (Slots.prefactor_nonneg _ _ _) (sq_nonneg _),div_pos he (Slots.span_pos _),?_⟩
  filter_upwards [h] with M hm
  intro s J x i t y hx hf hy hs d₀ d₂ d hd' hh
  let p := record s.pos x
  let r := s.mesh x
  let u := r.onArc hf.bound hf.inside
  let j := u.k-1
  let T := m.data W φ p.i r j
  have hp := Trajectory.Body.principal s.pos x hx s.large
  let v := m.tapeContact W φ q p r (s.start x) (s.fits_at x) hp s.step u j
  let f (z : Reference y) := match_anchor z v (show y.a = v.a from hy.symbol)
  have hy' (z : Reference y) : paperHeatEntry z.changed hσ hu = revised (f z) hσ hu ∘ T := by
    funext w p'
    refine match_revised hσ hu (v := v) z hy.symbol ?_ ?_ p'
    · change y.s = -t
      exact neg_eq_iff_eq_neg.mp hy.time
    rw [hy.phase]
    exact (data_potential W φ q m p r (s.start x) (s.fits_at x) hp s.step u w
      (p.i.y*Real.sqrt p.G.det/p.i.length - 1)).symm
  obtain ⟨hd,hk⟩ := hm p r (s.start x) (s.fits_at x) hp s.step u
  have hw : Real.sqrt (time u.s) = Real.exp t := by
    change Real.sqrt (Real.exp (- -t)^2) = Real.exp t
    rw [neg_neg,Real.sqrt_sq (Real.exp_pos _).le]
  have hs' : v.S ≤ 1 := by
    have hu' : v.s = y.s := (neg_eq_iff_eq_neg.mp hy.time).symm
    rw [Contact.S,hu']
    exact hs
  have hk' := (hk (f d₀)).delta (hk (f d₂)) hθ ht.le hC.le (show 0 ≤ D by unfold D; positivity)
    hd' (revised_near hσ hu (f d₀) (f d₂) hs' hd' hh)
  have hl := data_falls W φ m p.i r (prior_index W φ q p r (s.start x) u)
    hk' (Real.sqrt_pos.mpr (time_pos _)) he (by positivity) (zero_lt_one.trans_le hA) hd
  rw [hy' d₀,hy' d₂,←hw, mul_assoc (Slots.prefactor _ _ _) (E^2),← mul_pow]
  exact hl

end Comparison
end Critical.Shield.Reset
