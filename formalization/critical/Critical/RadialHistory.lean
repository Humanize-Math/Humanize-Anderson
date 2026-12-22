import Critical.RadialPassage
import Critical.CapReady

/-! The interval construction now starts at the microscopic value and
uses the observed means on every subsequent strip. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialHistoryFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Vary
open MeanPath Shooting
variable {b : MassBox φ} {i : Cutoff} {n k : ℕ} {A : ℝ}
  {t : Launch W i b}
  {c : ℕ → ℝ → Course (Space Ω) m}
  {D : Set ℝ}


theorem Passages.history (h : Passages t c L B J A k)
    (hi : 1 ≤ i.length) (hk : k < i.last) (hA : 6*b.B ≤ A)
    (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k) (hr : Control W φ m L B J b.B A k) :
    Nonempty ((t.plan c A k).History b (Seed.copy W 0) i) := by
  refine ⟨⟨rfl,rfl,t.sweep,t.variance,t.entrance,?_⟩⟩
  intro n hn I hI
  have ho := hI.band.ordered
  have hx := h.arrived hi hk hA hr ho hI.sub (Nat.le_of_lt hn) hI.earlier
  have hv := h n hn I ho hx
  obtain ⟨p,hp⟩ := hv.regular
  obtain ⟨h₁,h₂⟩ := hv.radii hi hk hn hb ht hp (nonempty_Icc.mpr ho)
  refine p.resume (W := W) (φ := φ) (L := L) (B := B) (J := J) b.pos.1 hA h₁ h₂ hI.band.safe ?_ ?_ ?_ ?_
  · intro z hz
    rw [hp z hz]
    rfl
  · intro z hz
    rw [hp z hz]
    exact hv.valid z hz
  · intro z hz
    rw [hp z hz]
    exact hv.radial hi hk hn hr z hz
  · intro z hz
    rw [hp z hz]
    exact hv.motion z hz

theorem Passages.base (h : Passages t c L B J A k)
    (hi : 1 ≤ i.length) (hk : k < i.last) (hA : 6*b.B ≤ A)
    (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k) (hr : Control W φ m L B J b.B A k)
    (hs : 100*b.B ≤ b.value (Seed.copy W 0) i (b.ends i).1 ∧
          100*b.B ≤ -b.value (Seed.copy W 0) i (b.ends i).2) :
    let p := t.plan c A k
    p.Ready ∧ ∀ l < p.k, Interior (c l p.base) P b.B (p.F (l+1) p.base) := by
  let p := t.plan c A k
  obtain ⟨H⟩ := h.history hi hk hA hb ht hr
  have hc := p.conditions b (Seed.copy W 0) i H.motion hs
  have had := hc.strips.admissible p.k le_rfl
  have hh := h.arrived hi hk hA hr had.band.ordered had.sub le_rfl had.earlier
  exact ⟨H.ready hs,fun l hl => hh.past l hl _ (hc.inside p.k le_rfl)⟩

end Vary
end Critical.Shield.Method
