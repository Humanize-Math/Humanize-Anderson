import Critical.MeanBaseline
import Critical.PairStepLocal

/-! Translate the scalar cap on the physical supply into a
uniform bound on the constant part of the mean along a prefix. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance meanPointFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def value (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :=
  Mean.price (supply P) (courseField a j x) x

def level (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :=
  Mean.baseline (supply P) (courseField a j x) x

def weight (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :=
  Mean.pairCost (supply P) (courseField a j x) x

def total (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ) (x : ℝ) :=
  radiusTime x * ∫ z, ‖tensor (I := Fin 1) (supply P) (courseField a j x) x z‖

theorem facts (h : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hj : j < a.r.k) (hp : priorSafe a P j) (hx : x ∈ a.r.arc j) :
    level a P j x = |heightAt a P j x| ∧ total a P j x ≤ level a P j x + value a P j x := by
  let S : Course (Space Ω) m → Prop := fun _ => True
  let b : Visit (law P : Measure (Space Ω)) S :=
    ⟨a,trivial,j,hj,(a.r.tiles j).label 0,fun i hi => (hp i hi).safe⟩
  have ht := full_arc (b := b) le_rfl hx
  have hv := (full b).mean_regular h.origin hmv le_rfl ht
  have he : courseField a j x = (full b).field j x := track_field (full b) h.origin le_rfl ht
  simp only [level,heightAt,total,value,he]
  exact ⟨Mean.baseline_eq (supply P) hv.input,Mean.unweighted hv.input hv.field⟩

theorem earlier (h : nearCap a P A g j x) (hi : i ≤ j) (hy : y ∈ a.r.arc i)
    (he : y ≤ x) : nearCap a P A g i y := by
  refine ⟨fun l hl => h.1 l (hl.trans_le hi),?_,?_⟩
  · intro t ht hty
    rcases hi.eq_or_lt with rfl|hi
    · exact h.2.1 t ht (hty.trans_le he)
    · exact h.1 i hi t ht
  · rcases hi.eq_or_lt with rfl|hi
    · rcases he.eq_or_lt with rfl|he
      · exact h.2.2
      · exact (h.2.1 y hy he).le.trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact (h.1 i hi y hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))

def capConstant (A : ℝ) := (|A|+1)*(2*Real.pi)^2

theorem cap_pos (A : ℝ) : 0 < capConstant A := by unfold capConstant; positivity

theorem cap_bound (h : AdmissibleRecord W φ q m L B J a) (hmv : MovingProbes m)
    (hj : j < a.r.k) (hp : priorSafe a P j) (hx : x ∈ a.r.arc j)
    (hc : nearCap a P (A*(coupling a.i.strength a.i.ε)^2) (coupling a.i.strength a.i.ε) j x) :
    level a P j x ≤ capConstant A/a.i.length := by
  let g := coupling a.i.strength a.i.ε
  have hg : 0 < g := div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)
  rw [(facts h hmv hj hp hx).1]
  refine hc.2.2.trans ?_
  rw [← add_one_mul]
  refine (mul_le_mul (add_le_add (le_abs_self A) le_rfl)
    (pow_le_pow_left₀ hg.le (corridor_tiny h.corridor) 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,← pow_mul,show 256 * 2 = 512 from rfl,tiny_512 a.i.length_pos,← mul_assoc,
    ← div_eq_mul_inv]
  rfl

end MeanPath
end Critical.Shield.Method
