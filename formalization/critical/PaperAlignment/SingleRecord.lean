import PaperAlignment.CommonPowerCombined

/-! Part II, §19. Spatial locality of a change of measurement on the
recorded mesh, including its last post-insertion face. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance singleRecordFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 740000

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

def recordContact (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r) : Contact (Space Ω) β where
  s := u.s
  b := (m.live W φ p.i r B p.c p.kinetic (Readout.reference p) h.good.2.1.1 u.k).start
  a := Readout.reference p
  principal := by
    let l := m.rule W r (Readout.reference p) ⌊p.i.length⌋₊
    let b := original W φ p.i B p.c p.kinetic
    exact (congrArg Modes.Kinetic.D (l.principal r h.good.2.1.1 b u.k)).trans
      (matrixKinetic_eq_heat (matrixCube_of_upper p.symm p.cube))
  pos := q.beta
  gap z f := by
    have hg := (m.tapeContact W φ q p r h ht hp hd u (u.k-1)).gap
      (m.data W φ p.i r (u.k-1) z) f
    have he := data_potential W φ q m p r h ht hp hd u z 0
    dsimp only at he
    rw [he] at hg
    exact hg

theorem record_fall (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hprof : m.Profiles) (hσ : 0 < σ) (hu : σ ≤ 1) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r),
    let y := recordContact W φ m p r h ht hp hd u
    y.S ≤ 1 → ∀ p p' : Reference y, ∀ {d : ℝ}, 0 ≤ d → (∀ i j, |p.G i j-p'.G i j| ≤ d) →
    Falls (supply P) (fun z v => paperHeatEntry p.changed hσ hu z v -
      paperHeatEntry p'.changed hσ hu z v) (Real.exp (-u.s)) C c := by
  obtain ⟨A,C,c,hA,hC,hc,H⟩ := shifted_locality W φ q m (L := L) (B := B) hσ hu hprof
  let θ := (0:ℝ)
  have ht : θ < 1 := zero_lt_one
  let D := 512*(heatConstant σ/β)^2
  let E := (2*D)^θ*(2*C)^(1-θ)
  let a := c*(1-θ)
  have he : 0 < a := mul_pos hc (sub_pos.mpr ht)
  refine ⟨Slots.prefactor (Fin 2) A a*E^2,a/Slots.span (Fin 2),
    mul_nonneg (Slots.prefactor_nonneg _ _ _) (sq_nonneg _),div_pos he (Slots.span_pos _),?_⟩
  filter_upwards [H] with N hm
  intro p r h hfits hp hstep u y hs d₀ d₂ d hd' hh
  let j := u.k-1
  let T := m.data W φ p.i r j
  let v := m.tapeContact W φ q p r h hfits hp hstep u j
  let f (z : Reference y) := match_anchor z v rfl
  have hy' (z : Reference y) : paperHeatEntry z.changed hσ hu = revised (f z) hσ hu ∘ T := by
    funext w p'
    refine match_revised hσ hu (v := v) z rfl rfl ?_ p'
    exact (data_potential W φ q m p r h hfits hp hstep u w 0).symm
  obtain ⟨hd,hk⟩ := hm p r h hfits hp hstep u
  have hw : Real.sqrt (time u.s) = Real.exp (-u.s) :=
    Real.sqrt_sq (Real.exp_pos _).le
  have hk' := (hk (f d₀)).delta (hk (f d₂)) (le_refl 0) ht.le hC.le (show 0 ≤ D by unfold D; positivity)
    hd' (revised_near hσ hu (f d₀) (f d₂) hs hd' hh)
  have hl := data_falls W φ m p.i r (prior_index W φ q p r h u)
    hk' (Real.sqrt_pos.mpr (time_pos _)) he (by positivity) (zero_lt_one.trans_le hA) hd
  rw [hy' d₀,hy' d₂,←hw]
  rw [Real.rpow_zero d,mul_one] at hl
  exact hl

end Comparison
end Critical.Shield.Reset
