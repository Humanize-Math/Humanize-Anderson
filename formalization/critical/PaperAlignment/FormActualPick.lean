import PaperAlignment.FormActualCells

/-! The selected original sample lies in the prescribed event. Both the
sample and the operator bounds use the specified observation time. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSupportPickFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}

variable [ζ₀ : PrefixWidth]



variable {v : ℕ → Visit (supply P) (CourseRange W φ m L B)} {X : ℕ → Set (Space Ω)}
  {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)} {zero : Bool}


open Critical.Form.Units
variable {b : ThermalChoice W φ v H p X} {a : b.Spatial} {z : ℕ → ℕ → Ω}

open ArcRead
variable {ι : ℕ → ℕ} {s : Ratio}


open Removal

variable {x : ℕ → ℝ} {F : ℕ → ℕ → Set (ℕ → Ω)}


def SparseArc (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B H : ℝ) (f : ℕ → Frame Ω m) (x : ℕ → ℝ)
    (p : ℝ) (E : ℕ → Set (ℕ → Ω)) (F : ℕ → ℕ → Set (ℕ → Ω)) (zero : Bool) :=
  ∃ (Z : ℕ → Set (ℕ → Ω)) (D : ℝ), 0 ≤ D ∧ Reduction P E Z ∧
    (∀ j, ∀ᶠ n in atTop, ∀ z ∈ Z n, z ∉ F j n) ∧
    (∀ d : ℕ, ∀ M : ℝ, 1 ≤ M → ∀ᶠ n in atTop,
      ∀ z ∈ Z n, Covered W (f n) (x n) z D d M) ∧
    ArcSample W φ L B H f x p Z zero

omit ζ₀ in
theorem PaperPrefixAt.safe_all (hp : PaperPrefixAt W φ m L B T rates)
    (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (ha : ∀ᶠ n in atTop, (f n).admitted W φ L B J rates) :
    ∀ᶠ n in atTop, (f n).a.Origin W φ (L+1) B ∧ priorSafe (f n).a P ((f n).j+1) := by
  obtain ⟨_,_,h⟩ := hp (show (0:ℝ) < 1/16 by norm_num) le_rfl J 1 le_rfl
  filter_upwards [ha,hl.eventually h] with n hn hm
  exact ⟨hn.1.origin,((hm (f n).a rfl hn.1 ((f n).j+1) (f n).inside).1 hn.2).1⟩

def include_masks (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L B D : ℝ) (f : ℕ → Frame Ω m) (F : ℕ → ℕ → Set (ℕ → Ω)) :
    ℕ → ℕ → Set (ℕ → Ω)
  | 0 => fun n => overflow W φ L B (f n) D
  | i+1 => F i

theorem Avoids.support (hx : Along f x) (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (h : ∀ᶠ n in atTop, (f n).a.Origin W φ (L+1) B ∧ priorSafe (f n).a P ((f n).j+1))
    {D : ℝ} (hd : 0 ≤ D)
    (hv : Avoids W φ L B H f x p E (include_masks W φ L B D f F) zero) :
    SparseArc W φ L B H f x p E F zero := by
  obtain ⟨Z,hZ,hz,hh⟩ := hv
  refine ⟨Z,D,hd,hZ,fun j => hz (j+1),?_,hh⟩
  intro d M hM
  filter_upwards [h,hz 0,hl.eventually (eventually_gt_atTop (2*M*Real.exp (d:ℝ)+1))]
    with n hn h₀ ht z hzn
  exact Removal.cover hn.1 hn.2 (hx n) (h₀ z hzn) d hM ht

theorem ArcFrames.sparse (hs : ArcFrames W φ m L B H rates)
    (hp : PaperPrefixAt W φ m L B T rates) (hm : m.Profiles)
    (hx : Along f x) (hl : Tendsto (fun n => (f n).a.i.length) atTop atTop)
    (ha : ∀ᶠ n in atTop, (f n).admitted W φ L B J rates)
    (ht : Tendsto (fun n => (f n).a.i.ε/Real.exp (x n)) atTop (𝓝 0))
    (h₀ : 0 ≤ p) (hH : p < H) (hE : SourcePrice P f p E) (hF : Cheap P f p F) :
    SparseArc W φ L B H f x p E F false ∧
      ∀ (A : ℕ → Set (ℕ → Ω)) (κ γ : ℕ → ℝ),
        Tendsto κ atTop (𝓝 0) → Tendsto γ atTop (𝓝 0) →
        (∀ᶠ n in atTop, BallInput W (A n) (κ n * Real.exp (x n)) ∧ E n ⊆ A n ∧
          Real.exp (-γ n*(f n).a.i.length)*(Seed.product P : Measure (ℕ → Ω)).real (A n) ≤
            (Seed.product P : Measure (ℕ → Ω)).real (E n)) →
        SparseArc W φ L B H f x p E F true := by
  have h := hp.safe_all hl ha
  obtain ⟨D,hd,hu⟩ := sparse_cost hm hl h p
  have hc : Cheap P f p (include_masks W φ L B D f F) := by
    rintro (_|j)
    · exact hu
    · exact hF j
  obtain ⟨h₁,h₂⟩ := hs.eliminate hx hl ha ht h₀ hH hE hc
  exact ⟨h₁.support hx hl h hd,fun A κ γ hk hg hw => (h₂ A κ γ hk hg hw).support hx hl h hd⟩

end Critical.Shield.Alarm.Selection
