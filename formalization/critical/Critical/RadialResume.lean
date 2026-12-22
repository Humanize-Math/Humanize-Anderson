import Critical.RadialTransfer
import Critical.CapCover

/-! Construction of the actual next sweep on a surviving interval,
including both copies of a scheduled observation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialResumeFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



namespace Series
variable {R : ℝ} {D : Set ℝ} (p : Series m P D)
  {F G : ℝ → ℝ}

theorem resume (hR : 0 < R) (hA : 6*R ≤ A)
    (hy : p.mesh.r 0 ≤ y) (hlen : 10 ≤ p.mesh.r p.mesh.k - y)
    (hF : ∀ z ∈ D, |F z| ≤ R)
    (hG : ∀ z ∈ D, G z = reading (p.course z) P R A)
    (had : ∀ z ∈ D, AdmissibleRecord W φ q m L B J (p.course z))
    (hrad : ∀ z ∈ D, RadialBound (p.course z) P R A)
    (hc : ∀ z ∈ D, Nonempty (Transfer (p.course z) P R A (F z) y)) :
    ∃ r : Cap.Sweep R G D, 10 ≤ r.time r.last - r.time r.first ∧
      ∀ z ∈ D, Nonempty (Cap.Hold R (F z) (r.a (z,r.first)) (r.q z)) := by
  obtain ⟨i,hi,hu⟩ := p.mesh.cover hy (show y ≤ p.mesh.r p.mesh.k by linarith)
  let j (z : ℝ) := (needle (p.course z) P A).1
  let x (z : ℝ) := (needle (p.course z) P A).2
  have hs : ∀ z ∈ D, Stop (p.course z) P (A*(p.course z).i.variance) (j z) (x z) :=
    fun z hz => needle_spec (had z hz) A
  have safe (z) (hz : z ∈ D) := (hrad z hz _ _ (hs z hz)).1
  have before (z) (hz : z ∈ D) : i ≤ j z ∧ y ≤ x z := by
    have hh := hs z hz
    have ht := hh.inside
    rw [p.arc hz] at ht
    rcases hh.bound.eq_or_lt with he|hl
    · rw [p.size z hz] at he
      rw [he] at ht ⊢
      rw [p.mesh.last_value ht]
      exact ⟨hi,by linarith⟩
    have hlt := (hc z hz).some.reach hR hA (hF z hz) hh (safe z hz) hl
    exact ⟨p.mesh.order_of_lt hu ht hlt,hlt.le⟩
  let t : p.Endpoints A (y+i) := ⟨j,x,p.mesh.mem hi hu,fun z hz =>
    add_le_add (before z hz).2 (Nat.cast_le.mpr (before z hz).1),hs⟩
  refine ⟨t.sweep (by linarith only [hR,hA]) hrad hG,?_,?_⟩
  · change 10 ≤ p.mesh.time p.mesh.last - p.mesh.time (y+i)
    rwa [p.mesh.time_last,p.mesh.time_eq hi hu]
  intro z hz
  change Nonempty (Cap.Hold R (F z) (p.mesh.read p.height (z,y+i)) (p.course z).i.variance)
  rw [p.mesh.read_eq z _ hi hu]
  exact ⟨(hc z hz).some.hold_at (hs z hz) (safe z hz) (before z hz).1
    (by rw [p.arc hz]; exact hu) (before z hz).2⟩

end Series
end MeanPath
end Critical.Shield.Method
