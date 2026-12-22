import Critical.MeanCourse
import Critical.MeanGrowth

/-! The two faces of a switch are different elements of the
prefix. No continuity of the projected norm at a switch is needed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanEnvelopeFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {R C D M Ψ : ℝ}
local notation "n₀" => a.i.length
local notation "t₀" => a.r.logPoint 0


def Before (a : Course (Space Ω) m) (j : ℕ) (x : ℝ) (i : ℕ) (y : ℝ) : Prop :=
  i ≤ j ∧ y ∈ a.r.arc i ∧ y ≤ x

theorem Before.refl (hx : x ∈ a.r.arc j) : Before a j x j x := ⟨le_rfl,hx,le_rfl⟩

theorem Before.trans {l : ℕ} {t : ℝ} (h : Before a j x i y) (h' : Before a i y l t) :
    Before a j x l t := ⟨h'.1.trans h.1,h'.2.1,h'.2.2.trans h.2.2⟩

theorem Before.lower (h : Before a j x i y) : t₀ ≤ y :=
  (a.r.logPoint_mono (Nat.zero_le i)).trans h.2.1.1

def scores (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x R : ℝ) :=
  {z : ℝ | ∃ i y, Before a j x i y ∧
    z = value a P i y / growth a.i.length R (a.r.logPoint 0) y}

theorem mem_scores (P : ProbabilityMeasure Ω) (R : ℝ) (h : Before a j x i y) :
    value a P i y / growth n₀ R t₀ y ∈ scores a P j x R := ⟨i,y,h,rfl⟩

theorem value_nonneg (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :
    0 ≤ value a P j x := Mean.price_nonneg ..

def envelope (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x R : ℝ) :=
  sSup (scores a P j x R)

theorem covered (hr : 0 < R)
    (h : ∀ i y, Before a j x i y → SmoothBound a P i y C)
    (hi : Before a j x i y) : value a P i y ≤ envelope a P j x R * growth n₀ R t₀ y := by
  have hb : BddAbove (scores a P j x R) := by
    refine ⟨tiny n₀^249,?_⟩
    rintro z ⟨l,s,hs,rfl⟩
    exact (div_le_self (value_nonneg ..) (growth_one a.i.length_pos hr hs.lower)).trans
      (h l s hs).1
  exact (div_le_iff₀ (growth_pos ..)).mp (le_csSup hb (mem_scores P R hi))

theorem envelope_nonneg (hr : 0 < R) (hx : x ∈ a.r.arc j)
    (h : ∀ i y, Before a j x i y → SmoothBound a P i y C) :
    0 ≤ envelope a P j x R :=
  nonneg_of_mul_nonneg_left ((value_nonneg ..).trans (covered hr h (.refl hx))) (growth_pos ..)

theorem squeeze (hx : x ∈ a.r.arc j) {v : ℝ}
    (h : ∀ i y, Before a j x i y →
      value a P i y / growth n₀ R t₀ y ≤ v + envelope a P j x R / 2) :
    envelope a P j x R ≤ 2*v := by
  have he : envelope a P j x R ≤ v + envelope a P j x R / 2 := by
    apply csSup_le ⟨_,mem_scores P R (.refl hx)⟩
    rintro z ⟨i,y,hy,rfl⟩
    exact h i y hy
  linarith

end MeanPath
end Critical.Shield.Method
