import Critical.RadialSweep

/-! A scalar shooting value on a single course, independent of the
choice of mass subinterval in which that course occurs. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialReadingFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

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



variable {R : ℝ}

theorem Stop.unique (h : Stop a P A j x) (g : Stop a P A i y) : j = i ∧ x = y := by
  have he : j = i := by
    rcases lt_trichotomy j i with hl|he|hl
    · exact (not_lt.mpr (h.exit (hl.trans_le g.bound)) (g.past _ hl x h.inside)).elim
    · exact he
    · exact (not_lt.mpr (g.exit (hl.trans_le h.bound)) (h.past _ hl y g.inside)).elim
  subst i
  refine ⟨rfl,?_⟩
  rcases h.bound.eq_or_lt with he|hl
  · subst j
    have hh := h.inside
    have hg := g.inside
    rw [a.r.last_arc,mem_singleton_iff] at hh hg
    exact hh.trans hg.symm
  rcases lt_trichotomy x y with ht|he|ht
  · exact (not_lt.mpr (h.exit hl) (g.before x h.inside ht)).elim
  · exact he
  · exact (not_lt.mpr (g.exit hl) (h.before y g.inside ht)).elim

def needle (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (A : ℝ) : ℕ × ℝ := by
  classical
  exact if h : ∃ t : ℕ × ℝ, Stop a P (A*a.i.variance) t.1 t.2 then h.choose else (0,0)

theorem needle_spec (hr : AdmissibleRecord W φ q m L B J a) (A : ℝ) :
    Stop a P (A*a.i.variance) (needle a P A).1 (needle a P A).2 := by
  obtain ⟨j,x,h⟩ := stop_exists hr (A*a.i.variance)
  have he : ∃ t : ℕ × ℝ, Stop a P (A*a.i.variance) t.1 t.2 := ⟨(j,x),h⟩
  rw [needle,dif_pos he]
  exact he.choose_spec

def reading (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (R A : ℝ) :=
  Cap.clip R (heightAt a P (needle a P A).1 (needle a P A).2 / a.i.variance)

theorem Stop.reading_eq (h : Stop a P (A*a.i.variance) j x) :
    reading a P R A = Cap.clip R (heightAt a P j x / a.i.variance) := by
  have he : ∃ t : ℕ × ℝ, Stop a P (A*a.i.variance) t.1 t.2 := ⟨(j,x),h⟩
  have ht := h.unique he.choose_spec
  rw [reading,needle,dif_pos he,← ht.1,← ht.2]

theorem final_radius (a : Course (Space Ω) m) :
    a.r.logPoint a.r.k = -β*a.N := by
  rw [Mesh.logPoint,min_self,a.r.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
  ring

end MeanPath
end Critical.Shield.Method
