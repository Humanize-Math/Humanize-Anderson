import Critical.AlarmHalfRead

/-! A strict bound on every arc, including the last insertion, lets us
change the clipping threshold while preserving the terminal measurement. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance levelScreenFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


structure BelowLevel (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R : ℝ) : Prop where
  bound : ∀ i ≤ a.r.k, ∀ t ∈ a.r.arc i, |heightAt a P i t| < 4*R*a.i.variance
  final : |terminalValue a P| ≤ R

theorem BelowLevel.read {S : ℝ} (h : BelowLevel a P R) (hS : R ≤ S) (hA : 4*R ≤ A) :
    |reading a P S A| ≤ R := by
  have hh (i : ℕ) (hi : i ≤ a.r.k) (t : ℝ) (ht : t ∈ a.r.arc i) :
      |heightAt a P i t| < A*a.i.variance :=
    (h.bound i hi t ht).trans_le (mul_le_mul_of_nonneg_right hA a.i.variance_pos.le)
  have hs : Stop a P (A*a.i.variance) a.r.k (a.r.logPoint a.r.k) :=
    ⟨le_rfl,a.r.arc_left _,fun i hi => hh i hi.le,fun t ht _ => hh _ le_rfl _ ht,
      fun h => (lt_irrefl _ h).elim⟩
  rw [hs.reading_eq]
  change |Cap.clip S (terminalValue a P)| ≤ R
  have h₀ := (abs_nonneg _).trans h.final
  rw [Cap.clip,min_eq_right (by linarith only [(abs_le.mp h.final).2,hS,h₀]),
    max_eq_right (by linarith only [(abs_le.mp h.final).1,hS,h₀])]
  exact h.final

theorem BelowLevel.small (h : BelowLevel a P R) : Half.Small P R a :=
  h.read le_rfl le_rfl

theorem below_level (h : Half.Small P R a) (hr : 0 < R)
    (hc : ∀ i ≤ a.r.k, ContinuousOn (heightAt a P i) (a.r.arc i)) :
    BelowLevel a P R := by
  refine ⟨h.below hr hc,?_⟩
  rw [← h.actual hr hc]
  exact h

theorem below_level_of_read (ha : AdmissibleRecord W φ q m L B J a) (hR : 0 < R)
    (hA : 4*(2*R) ≤ A) (hr : RadialBound a P (2*R) A)
    (hf : |reading a P (2*R) A| ≤ (3/2)*R) : BelowLevel a P ((3/2)*R) := by
  obtain ⟨j,x,hs⟩ := stop_exists ha (A*a.i.variance)
  have he := hs.reading_eq (R := 2*R)
  rw [he] at hf
  rw [clip_small (by linarith only [hR]) (hf.trans (show (3/2)*R ≤ 2*R by linarith))] at hf
  have hv := a.i.variance_pos
  have hj : j = a.r.k := hs.bound.eq_or_lt.resolve_right fun hl => by
    have hh := hs.exit hl
    have hu := (div_le_iff₀ hv).mp (by rwa [abs_div,abs_of_pos hv] at hf :
      |heightAt a P j x|/a.i.variance ≤ (3/2)*R)
    exact (not_lt.mpr (hh.trans hu)) (mul_lt_mul_of_pos_right (by linarith) hv)
  subst j
  have hx := hs.inside
  rw [a.r.last_arc,mem_singleton_iff] at hx
  subst x
  obtain ⟨_,hh⟩ := hr _ _ hs
  refine ⟨?_,hf⟩
  intro i hi y hy
  have hy' : y ≤ a.r.logPoint a.r.k := by
    rcases hi.eq_or_lt with rfl|hl
    · rw [a.r.last_arc,mem_singleton_iff] at hy
      exact hy.le
    exact hy.2.trans (a.r.logPoint_mono hl)
  obtain ⟨r⟩ := hh _ hi _ hy hy'
  have hu := r.run.interior (hf.trans (show (3/2)*R ≤ 4*R by linarith))
    (by linarith only [hR,r.cost])
  rw [abs_div,abs_of_pos hv,div_lt_iff₀ hv] at hu
  exact hu.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hR]) hv.le)

end MeanPath
end Critical.Shield.Method
