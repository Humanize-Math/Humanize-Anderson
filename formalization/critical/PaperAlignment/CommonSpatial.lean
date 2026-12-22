import PaperAlignment.CommonCovariance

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

theorem data_falls (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (i : Cutoff)
    {τ : ℝ} (r : Mesh q.setup N τ) (hj : j < r.k)
    (h : ScaledKernel K₀ w A C c) (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < A)
    (hp : m.padding φ i r j ≤ A*w) :
    Falls (supply P) (K₀ ∘ m.data W φ i r j) w (Slots.prefactor (Fin 2) A c*C^2)
      (c/Slots.span (Fin 2)) := by
  let T := m.restoredTape W φ i r j
  let U := m.data W φ i r j
  have ht := m.restoredTape_meas W φ i r j
  have hs : SpatialSplit (Seed.product P : Measure (ℕ → Ω)) T (A*w) := by
    intro I _ l x R hr hle
    exact m.spatial_split W φ i r j hj l x hr (hp.trans hle)
  have he : IdentDistrib T U (Seed.product P : Measure (ℕ → Ω)) (supply P) :=
    ⟨ht.aemeasurable,(m.data_measurable W φ i r j).aemeasurable,m.restore_law W φ i r j⟩
  have eq (p : Quad) : covariance (Seed.product P : Measure (ℕ → Ω)) (K₀ ∘ T) p =
      covariance (supply P) (K₀ ∘ U) p := by
    have hl := Complex.continuous_conj.measurable.comp (h.meas p.1)
    have hr := h.meas p.2
    exact congrArg₂ (· - ·) (he.comp (hl.mul hr)).integral_eq
      (congrArg₂ (· * ·) (he.comp hl).integral_eq (he.comp hr).integral_eq)
  intro p
  rw [← eq p]
  exact h.falls hw hc hC ha ht hs p

theorem data_potential (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup)
    (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r) (z : Space Ω) (x : ℝ) :
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let j := u.k-1
    let v := m.tapeContact W φ q p r h ht hp hd u j
    v.b.A (m.data W φ p.i r j z) = (a.pre u.k).A z := by
  let d := p.kinetic
  let e := Readout.reference p
  let hn := h.good.2.1.1
  change (m.startAt p.i r B p.c d e hn (u.k-1) u.k).A
    (m.data W φ p.i r (u.k-1) z) = (m.live W φ p.i r B p.c d e hn u.k).start.A z
  cases u.k with
  | zero => rfl
  | succ k => exact m.same_sample W φ p.i r B p.c d e hn k z (fun _ => true)

end Comparison
end Critical.Shield.Reset
