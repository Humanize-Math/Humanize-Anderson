import PaperAlignment.PowerPeakSlots

noncomputable section
namespace Critical.Shield.Spatial.PulsePeak
variable [HeatRatio]
open Critical.Shield.Method.Vary.Gauge.Shot (ratioSource)
open Critical.Shield.Method.Vary.Gauge.Board.Green (ratioCold source_freeRatio marked_pairRatio)
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

def Hot (y : Contact Z β) (z : Z) (x : UnitTorus) (s D d : ℝ) :=
  ∃ e : UnitTorus × UnitTorus, dist e.1 x < D*s ∧ dist e.2 x < D*s ∧
    d < s^6*‖physicalHeatSmoothedKernel (ratioCold y) (y.field z) e‖

def flash (v : Visit (law P : Measure (Space Ω)) scope) (s D d : ℝ) :=
  {z | ∃ y : Contact (Space Ω) β, Frozen v.p v.j s y ∧ Hot y z v.site.z s D d}


def falsePeaks (v : ℕ → Visit (law P : Measure (Space Ω)) scope) (ρ : ℕ → ℝ)
    (D d : ℝ) (n : ℕ) := flash (v n) (ρ n) (D+2) d

def Counterexample (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B D d : ℝ) :=
  ∃ (v : ℕ → Visit (law P : Measure (Space Ω)) (CourseRange Wn φ m L B))
    (z : ℕ → Space Ω) (r : Series v z) (ρ : ℕ → ℝ),
    Sparse Wn v z ∧ Matrices v ∧ Tendsto (fun n => (v n).j) atTop atTop ∧
    FlatLimit r ∧ ∀ n, 0 < ρ n ∧ ρ n ≤ (v n).radius ∧ (v n).radius ≤ 2*ρ n ∧
      z n ∈ falsePeaks v ρ D d n

variable {X X' : ℕ → UnitTorus} {Y : ℕ → Contact (Space Ω) β} {ρ : ℕ → ℝ}
theorem high_slots (hg : Matrices v) (hD : 0 < D)
    (hh : ∀ n, 0 < ρ n ∧ ρ n ≤ (v n).radius ∧ (v n).radius ≤ 2*ρ n ∧
      z n ∈ falsePeaks v ρ D d n) :
    ∃ (l : ℕ → ℕ) (τ : ℝ) (Y : ℕ → Contact (Space Ω) β) (X X' : ℕ → UnitTorus),
      StrictMono l ∧ MovingSlots (v ∘ l) (ρ ∘ l) Y τ ∧
      NearSite (v ∘ l) X ∧ NearSite (v ∘ l) X' ∧
      ∀ n, d < (Y n).S^3*‖physicalHeatSmoothedKernel (ratioCold (Y n)) ((Y n).field (z (l n))) (X n,X' n)‖ := by
  have ha n : ∃ y : Contact (Space Ω) β, Frozen (v n).p (v n).j (ρ n) y ∧
      Hot y (z n) (v n).site.z (ρ n) (D+2) d :=
    (hh n).2.2.2
  choose Y hy hp using ha
  unfold Hot at hp
  choose X hx hx' hd using hp
  have h₀ n := mul_le_mul_of_nonneg_left (hh n).2.1 (by positivity : 0 ≤ D+2)
  obtain ⟨i,hi,hu⟩ := near_site (v := v) (X := fun n => (X n).1)
    (fun n => (hx n).le.trans (h₀ n))
  obtain ⟨j,hj,hv⟩ := near_site (v := v ∘ i) (X := fun n => (X (i n)).2)
    (fun n => (hx' (i n)).le.trans (h₀ (i n)))
  let f := i ∘ j
  have hf : StrictMono f := hi.comp hj
  obtain ⟨l,τ,hl,hm⟩ := moving_slots (ρ := ρ ∘ f) (Y := Y ∘ f) (hg.sub hf)
    (fun n => hy (f n)) (fun n => (hh (f n)).1) (fun n => (hh (f n)).2.1)
    (fun n => (hh (f n)).2.2.1)
  refine ⟨f ∘ l,τ,Y ∘ f ∘ l,fun n => (X (f (l n))).1,fun n => (X (f (l n))).2,
    hf.comp hl,hm,hu.sub (hj.comp hl),hv.sub hl,?_⟩
  intro n
  refine (hd (f (l n))).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simp only [Function.comp_apply,(hy _).time,← pow_mul]
  exact le_rfl

end Critical.Shield.Spatial.PulsePeak
end
