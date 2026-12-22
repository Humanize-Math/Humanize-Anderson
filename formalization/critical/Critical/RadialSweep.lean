import Critical.RadialExit
import Critical.CapFacesContinuity

/-! A family of physical courses on a common schedule yields a cap
sweep. The retained interval can start at any common earlier face. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialSweepFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



structure Series (m : Method q.setup) (P : ProbabilityMeasure Ω) (D : Set ℝ) where
  course : ℝ → Course (Space Ω) m
  mesh : Cap.Faces
  size : ∀ z ∈ D, (course z).r.k = mesh.k
  clocks : ∀ z ∈ D, (course z).r.logPoint = mesh.r
  variance : ContinuousOn (fun z => (course z).i.variance) D
  joint : ∀ i ≤ mesh.k, ContinuousOn
    (fun z : ℝ × ℝ => heightAt (course z.1) P i z.2) (D ×ˢ mesh.arc i)

namespace Series
variable {D : Set ℝ} (p : Series m P D) {R w : ℝ} {F : ℝ → ℝ}

def height (z : ℝ) := heightAt (p.course z) P

theorem arc {z : ℝ} (hz : z ∈ D) (i : ℕ) : (p.course z).r.arc i = p.mesh.arc i := by
  rw [Mesh.arc,p.clocks z hz]
  rfl

structure Endpoints (A w : ℝ) where
  step : ℝ → ℕ
  value : ℝ → ℝ
  start : w ∈ p.mesh.all
  earlier : ∀ z ∈ D, w ≤ value z + step z
  stops : ∀ z ∈ D, Stop (p.course z) P (A*(p.course z).i.variance) (step z) (value z)

variable {p} (s : p.Endpoints A w)

theorem Endpoints.at_face {z : ℝ} (hz : z ∈ D) :
    s.step z ≤ p.mesh.k ∧ s.value z ∈ p.mesh.arc (s.step z) := by
  rw [← p.size z hz,← p.arc hz]
  exact ⟨(s.stops z hz).bound,(s.stops z hz).inside⟩

def Endpoints.output (R : ℝ) (z : ℝ) :=
  Cap.clip R (p.height z (s.step z) (s.value z)/(p.course z).i.variance)

def Endpoints.sweep (hA : 4*R ≤ A)
    (h : ∀ z ∈ D, RadialBound (p.course z) P R A)
    (hf : ∀ z ∈ D, F z = s.output R z) : Cap.Sweep R F D where
  I := p.mesh.all ∩ Ici w
  compact := p.mesh.compact.inter_right isClosed_Ici
  first := w
  last := p.mesh.last
  start := ⟨⟨s.start,mem_Ici.mpr le_rfl⟩,fun _ hz => hz.2⟩
  finish := ⟨⟨p.mesh.finish.1,p.mesh.finish.2 s.start⟩,fun _ hz => p.mesh.finish.2 hz.1⟩
  time := p.mesh.time
  stop z := s.value z + s.step z
  stops z hz := ⟨p.mesh.mem (s.at_face hz).1 (s.at_face hz).2,s.earlier z hz⟩
  q z := (p.course z).i.variance
  positive z _ := (p.course z).i.variance_pos
  variance := p.variance
  a := p.mesh.read p.height
  visible := (p.mesh.read_cont (F := p.height) p.joint).mono (fun _ hz => ⟨hz.1,hz.2.1.1⟩)
  exit z hz ht := by
    obtain ⟨hi,hu⟩ := s.at_face hz
    rw [p.mesh.read_eq z _ hi hu]
    refine (mul_le_mul_of_nonneg_right hA (p.course z).i.variance_pos.le).trans
      ((s.stops z hz).exit ?_)
    rw [p.size z hz]
    refine hi.lt_of_ne ?_
    intro he
    rw [he] at hu ht
    exact (not_lt.mpr (add_le_add_right hu.1 _)) ht
  output z hz := by
    obtain ⟨hi,hu⟩ := s.at_face hz
    rw [p.mesh.read_eq z _ hi hu]
    exact hf z hz
  radial z hz t ht ht' := by
    obtain ⟨hi,hu⟩ := s.at_face hz
    have hh := p.mesh.mono ht.1 (p.mesh.mem hi hu) ht'
    rw [p.mesh.index_eq hi hu,p.mesh.time_eq hi hu] at hh
    rw [p.mesh.read_eq z _ hi hu,p.mesh.time_eq hi hu]
    apply (h z hz _ _ (s.stops z hz)).2 (p.mesh.index t) hh.1 (p.mesh.time t) _ hh.2
    rw [p.arc hz]
    exact (p.mesh.at_index ht.1).2

end Series
end MeanPath
end Critical.Shield.Method
