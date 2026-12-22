import PaperAlignment.WaveMixedTape
import PaperAlignment.WaveBareCancel
import PaperAlignment.SingleRecord

/-! Spatial cumulant bound after both constant directions have been
cancelled. The two measurements use the same noise tape. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveMixedFallsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 750000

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

variable {H c : ℝ}


open Stay.Source.EndpointKernel Cluster
variable {L w : ℝ}

theorem ScaledKernel.pair_difference {F G : Tape j → Pair → ℂ}
    (h : ScaledKernel F w A C c) (h' : ScaledKernel G w A C c) :
    ScaledKernel (fun z u => F z u-G z u) w A (C+C) c := by
  refine ⟨fun p => (h.meas p).sub (h'.meas p),?_,?_⟩
  · intro z x v
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.size z x v) (h'.size z x v))
  intro R hr z t x hx v
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.localize hr hx v) (h'.localize hr hx v))

theorem cancel_record_fall (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hprof : m.Profiles) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r),
    let y := recordContact W φ m p r h ht hp hd u
    ∀ p : Reference y, ∀ hs : 0 < y.S/16,
      Falls (supply P) (cancelKernel p hs) (Real.exp (-u.s)) C c := by
  obtain ⟨A,C,c,hA,hC,hc,H⟩ := mixed_locality W φ q m (L:=L) (B:=B) hprof
  refine ⟨Slots.prefactor (Fin 2) A c*(C+C)^2,c/Slots.span (Fin 2),
    mul_nonneg (Slots.prefactor_nonneg _ _ _) (sq_nonneg _),div_pos hc (Slots.span_pos _),?_⟩
  filter_upwards [H] with N hm
  intro p r h hfits hp hstep u y d hs
  let j := u.k-1
  let T := m.data W φ p.i r j
  let v := m.tapeContact W φ q p r h hfits hp hstep u j
  let f (z : Reference y) := match_anchor z v rfl
  have hy' (z : Reference y) : mixedRead z = mixedRead (f z) ∘ T := by
    funext w a
    have hh : z.R w = (f z).R (T w) := by
      have hh := z.inverse w
      have he : y.b.A w = v.b.A (T w) :=
        (data_potential W φ q m p r h hfits hp hstep u w 0).symm
      rw [Reference.operator,he] at hh
      exact hh.unique ((f z).inverse (T w))
    rw [mixedRead,hh]
    rfl
  let hg := matrixCube_of_upper p.symm p.cube
  let d₀ : Reference y := ⟨p.G,hg,p.G,hg,rfl,fun i l => by
    rw [sub_self,abs_zero]; exact div_nonneg q.beta.le (by norm_num)⟩
  refine Bare.cancel_falls d d₀ rfl hs ?_
  obtain ⟨hd,hk⟩ := hm p r h hfits hp hstep u
  have hw : Real.sqrt (time u.s) = Real.exp (-u.s) :=
    Real.sqrt_sq (Real.exp_pos _).le
  have hk' := (hk (f d)).pair_difference (hk (f d₀))
  have hl := data_falls W φ m p.i r (prior_index W φ q p r h u)
    hk' (Real.sqrt_pos.mpr (time_pos _)) hc (by positivity) (zero_lt_one.trans_le hA) hd
  rw [hy' d,hy' d₀,←hw]
  exact hl

end Comparison
end Critical.Shield.Reset
