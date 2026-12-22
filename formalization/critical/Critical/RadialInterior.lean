import Critical.RadialReading

/-! Any mass which survives the scalar truncation reaches the actual
terminal face, and all its earlier faces have a strict margin. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialSmallCourseFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)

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



variable {R : ℝ}

def terminalValue (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) :=
  heightAt a P a.r.k (a.r.logPoint a.r.k) / a.i.variance

structure Interior (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R u : ℝ) : Prop where
  trusted : priorSafe a P a.r.k
  actual : u = terminalValue a P
  bound : ∀ i ≤ a.r.k, ∀ t ∈ a.r.arc i, |heightAt a P i t| < 5*R*a.i.variance

theorem clip_small (hR : 0 < R) (h : |Cap.clip R y| ≤ R) : Cap.clip R y = y := by
  unfold Cap.clip at *
  rcases le_total y (-2*R) with hl | hl
  · rw [min_eq_right (hl.trans (by linarith)),max_eq_left hl] at h
    linarith only [hR,(abs_le.mp h).1]
  rcases le_total y (2*R) with hu | hu
  · rw [min_eq_right hu,max_eq_right hl]
  rw [min_eq_left hu,max_eq_right (by linarith)] at h
  linarith only [hR,(abs_le.mp h).2]

theorem retained (ha : AdmissibleRecord W φ q m L B J a) (hR : 0 < R) (hA : 4*R ≤ A)
    (hr : RadialBound a P R A) (hf : |reading a P R A| ≤ R) :
    Interior a P R (reading a P R A) := by
  obtain ⟨j,x,hs⟩ := stop_exists ha (A*a.i.variance)
  have he := hs.reading_eq (R := R)
  rw [he] at hf
  rw [clip_small hR hf] at he hf
  have hv := a.i.variance_pos
  have hj : j = a.r.k := hs.bound.eq_or_lt.resolve_right fun hl => by
    have hh := hs.exit hl
    have hu := (div_le_iff₀ hv).mp (by rwa [abs_div,abs_of_pos hv] at hf :
      |heightAt a P j x|/a.i.variance ≤ R)
    exact (not_lt.mpr (hh.trans hu)) (mul_lt_mul_of_pos_right (by linarith) hv)
  subst j
  have hx := hs.inside
  rw [a.r.last_arc,mem_singleton_iff] at hx
  subst x
  obtain ⟨hp,hh⟩ := hr _ _ hs
  refine ⟨hp,he,?_⟩
  intro i hi y hy
  have hy' : y ≤ a.r.logPoint a.r.k := by
    rcases hi.eq_or_lt with rfl|hl
    · rw [a.r.last_arc,mem_singleton_iff] at hy
      exact hy.le
    exact hy.2.trans (a.r.logPoint_mono hl)
  obtain ⟨r⟩ := hh _ hi _ hy hy'
  have hu := r.run.interior (hf.trans (show R ≤ 4*R by linarith))
    (by linarith only [hR,r.cost])
  rwa [abs_div,abs_of_pos hv,div_lt_iff₀ hv] at hu

end MeanPath
end Critical.Shield.Method
